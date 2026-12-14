# A sharp finite test for unsigned polynomial comparisons

See [the paper](https://doi.org/10.5281/zenodo.25156376), Theorem 6.3, Steps 1 and 2.

The [single comparison](RegistryChallenge.lean) proves an optimal d-row test for rational polynomial solutions of degree at most d with a nonzero seed and comparisons closed under common shifts. Each finite selection of zero and comparison rows gets its own real table with the seed and the required differences. The number of tests and their lengths can be unbounded.

The [guide](WHAT_TO_READ.md) explains the parity argument and both sharpness examples. This is an arithmetic extension. The 12 separate supporting declarations include conditional deductions involving gauge theory and smooth topology. The comparison itself makes no geometric, nondiffeomorphism or Yamabe claim.

## How to verify

Install Lean through elan, Git, Bash, Python 3 and GNU coreutils. From this directory run

```bash
./scripts/check.sh
```

The first run downloads pinned dependencies. The independent statement module has one deliberate comparison placeholder. The solution and supporting library have none. The command checks the axiom dependencies of 13 declarations and ends with

```text
PASS Build, source scan and mapped declaration audit.
```

Run `lake comparator` here to compare the solution with the statement.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
