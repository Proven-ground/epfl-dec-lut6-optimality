# Wider-decoder evidence

This supplement contains five evidence bundles and a content-addressed Lean source snapshot.
The LUT-9 bundle gives the checked 2,050-LUT upper bound and scoped evidence. The minimum remains 2,049 or 2,050.
The facet bundle records necessary conditional constraints for use in that open problem.

Extract this ZIP. From the extracted directory, run python -B verify.py for the archive and circuit checks.
Add --proofs to replay the LUT-7 and LUT-8 proof obligations in Python. Add --cake-lpr /path/to/cake_lpr to replay the same CNF and LRAT files in CakeLPR. The programs require Python 3.10 or later.

For the combinatorial Lean proof, extract lean-sources.zip and run lake build DecoderOptimality.Combinatorial using the pinned toolchain and Mathlib dependency.
The original SAT-certificate Lean route has separate data in the earlier 258-LUT release.
