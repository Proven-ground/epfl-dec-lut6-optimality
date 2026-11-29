"""Verify the supplement and evaluate every archived decoder input."""
from argparse import ArgumentParser
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent


def verify_files(archive):
    records = json.loads(archive.read("manifest.json"))["files"]
    names = archive.namelist()
    expected = set(records) | {"manifest.json"}
    if len(names) != len(set(names)) or set(names) != expected:
        raise ValueError("archive inventory mismatch")
    for name, digest in records.items():
        p = Path(name)
        if p.is_absolute() or ".." in p.parts or "\\" in name:
            raise ValueError("invalid archive member")
        if sha256(archive.read(name)).hexdigest() != digest:
            raise ValueError("changed member: " + name)


def classify(lines):
    ports = {}
    nodes = []
    for line in lines:
        if not line:
            continue
        if line[0] in ("#", ".model", ".end"):
            continue
        if line[0] in (".inputs", ".outputs"):
            if line[0] in ports:
                raise ValueError("duplicate BLIF port list")
            ports[line[0]] = line[1:]
        elif line[0] == ".names":
            nodes.append((line[1:-1], line[-1], []))
        elif nodes and len(line) == 2 and line[1] == "1" and set(line[0]) <= set("01-"):
            nodes[-1][-1].append(line[0])
        else:
            raise ValueError("unrecognized BLIF row")
    return ports, nodes


def decoder(raw, n, size):
    ports, nodes = classify([line.split() for line in raw.decode("ascii").splitlines()])
    rows = 1 << n
    if ports != {".inputs": [f"i{i}" for i in range(n)],
                 ".outputs": [f"m{i}" for i in range(rows)]} or len(nodes) != size:
        raise ValueError("wrong network size or port inventory")
    all_values = (1 << rows) - 1
    values = {f"i{i}": sum(1 << x for x in range(rows) if x & (1 << i)) for i in range(n)}
    depth = dict.fromkeys(values, 0)
    for sources, signal, cubes in nodes:
        if not 2 <= len(sources) <= n - 2 or len(set(sources)) != len(sources) or signal in values:
            raise ValueError("invalid LUT")
        value = 0
        for cube in cubes:
            if len(cube) != len(sources):
                raise ValueError("invalid LUT cube")
            product = all_values
            for wire, bit in zip(sources, cube):
                if bit != "-":
                    product &= values[wire] if bit == "1" else all_values ^ values[wire]
            value |= product
        depth[signal] = 1 + max(depth[s] for s in sources)
        values[signal] = value
    if max(depth.values()) != 2 or any(values[f"m{q}"] != 1 << q for q in range(rows)):
        raise ValueError("incorrect decoder behavior or depth")


def signed_witness(data):
    columns = data["columns"]
    triples = data["faces_by_syndrome"]
    word = data["word"]
    if len(columns) != 10 or len(triples) != 32:
        raise ValueError("incomplete signed witness")
    def color(x):
        return (word >> (x & 31) & 1) ^ (x >> 5)
    for u, choice in enumerate(triples):
        if len(set(choice)) != 3 or not all(0 <= j < 10 for j in choice):
            raise ValueError("invalid witness triple")
        for length in (1, 2, 3):
            for subset in combinations(choice, length):
                v = u
                for j in subset:
                    v ^= columns[j]
                if color(u) == color(v):
                    raise ValueError("bad signed face comparison")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--proofs", action="store_true")
    parser.add_argument("--cake-lpr", type=Path)
    args = parser.parse_args()
    index = json.loads((ROOT / "manifest.json").read_bytes())["files"]
    for name, expected in index.items():
        path = ROOT / name
        if not path.resolve().is_relative_to(ROOT) or sha256(path.read_bytes()).hexdigest() != expected:
            raise ValueError("changed outer-archive member: " + name)
    formats = {"lut-7.zip": ("dec9-k7-514.blif", 9, 514),
               "lut-8.zip": ("dec10-k8-1026.blif", 10, 1026),
               "lut-9.zip": ("dec11-k9-2050.blif", 11, 2050),
               "lut-10.zip": ("dec12-k10-4097.blif", 12, 4097)}
    with TemporaryDirectory(dir=ROOT, prefix=".replay-") as temp:
        for name in (*formats, "facet-constraints.zip", "lean-sources.zip"):
            with ZipFile(ROOT / name) as package:
                verify_files(package)
                if name in formats:
                    file, n, size = formats[name]
                    decoder(package.read(file), n, size)
                    print(f"{size} LUTs at depth two, {1 << n} input patterns", flush=True)
                if name == "lut-10.zip":
                    signed_witness(json.loads(package.read("tail-witness.json")))
                if (args.proofs or args.cake_lpr) and name in ("lut-7.zip", "lut-8.zip"):
                    target = Path(temp) / name.removesuffix(".zip")
                    package.extractall(target)
                    if args.proofs:
                        cmd = ([sys.executable, "-B", "-c",
                                "import verify_bound; print(verify_bound.proof_cases()['distinct']); verify_bound.checked_certificate('normalized')"]
                               if name == "lut-7.zip" else
                               [sys.executable, "-B", "verify.py", "--proofs", "certificates"])
                        subprocess.run(cmd, cwd=target, check=True)
                    if args.cake_lpr:
                        files = sorted(target.rglob("*.cnf"))
                        expected = 33 if name == "lut-8.zip" else 1
                        if len(files) != expected:
                            raise ValueError("wrong CakeLPR case inventory")
                        for cnf in files:
                            result = subprocess.run([str(args.cake_lpr.resolve()), str(cnf),
                                                     str(cnf.with_suffix(".lrat"))],
                                                    check=True, capture_output=True, text=True)
                            if result.stdout.splitlines() != ["s VERIFIED UNSAT"]:
                                raise ValueError("CakeLPR refused " + str(cnf))
                        print(f"CakeLPR accepted all {expected} proofs in {name}", flush=True)


if __name__ == "__main__":
    main()
