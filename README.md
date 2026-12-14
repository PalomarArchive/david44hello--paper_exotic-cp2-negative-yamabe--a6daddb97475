# A sharp finite test for unsigned polynomial comparisons

Can independently chosen real tables certify that a single rational polynomial solves a countable system of signed equations? For the scalar system in Theorem 6.3 with a nonzero seed and a relation closed under common shifts, Lean proves a sharp bound. It suffices to test **every selection of at most d rows** for degree bound d ≥ 1, even when comparisons ask only for equality of squares. A row prescribes a zero or compares two values. Each test also includes the seed and the high differences up to its last index.

The bound is optimal. At d−1 rows, even equality on positive adjacent pairs can pass every test while the global system fails. The number of possible selections and the length of the tables can be unbounded.

[Paper](https://doi.org/10.5281/zenodo.25156376) · [Statement](lean/RegistryChallenge.lean) · [Proof](lean/RegistrySolution.lean) · [Guide](lean/WHAT_TO_READ.md) · [How to verify](lean/README.md)

The single comparison extends Steps 1 and 2 of Theorem 6.3. Geometric realization, nondiffeomorphism and Yamabe estimates remain outside this comparison. The supporting library contains separate deductions with explicit assumptions.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
