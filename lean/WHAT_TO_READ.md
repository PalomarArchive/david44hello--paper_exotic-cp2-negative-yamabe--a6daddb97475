# Why d rows suffice

The [statement](RegistryChallenge.lean) treats a positive degree bound d, a nonzero rational c, a set E of positive integer indices and a relation R on the natural numbers. Adding the same nonnegative integer to the two entries of any pair in R must preserve membership.

A selection takes a finite set S of indices from E and a finite set T of increasing pairs from R. Each selection has its own real table v. Require v(j) = 0 on S and v(i)² = v(j)² for pairs (i,j) in T. The budget counts |S| + |T|. Every test also fixes v(0) = 0 and v(1) = c and sets the forward differences at zero of orders d+1 through M equal to zero. Here M is the largest index used, including 1. Lean represents v by a function on the natural numbers and looks only at entries through M. There is no uniform bound on M or on the number of selections.

Passing every test with budget d is equivalent to both of the following.

1. There is no increasing pair in R, and E is finite, omits one and has fewer than d elements.
2. For any prescribed choice of signs, one rational polynomial of degree at most d realizes both seed values, all the zeros in E and all the corresponding signed comparisons.

The theorem allows nonincreasing pairs in R. They impose no comparison rows.

## The finite obstruction

In the [proof](RegistrySolution.lean), `interpolate_prefix` uses Mathlib's Lagrange interpolation on 0 through d. If M is smaller, only the tested prefix matters. Above d, the binomial difference equation of order r has coefficient one on v(r). This forces agreement with the interpolant all the way through M.

Suppose R contains (m,m+h) with h positive. By shifting this pair, select the d edges joining the d+1 indices

```text
hm, h(m+1), …, h(m+d).
```

The shift for edge i is h(m+i)−m, which is nonnegative. Hence the interpolating real polynomial P takes values of one common magnitude on this block. Write A = P(hm). Each value is A or −A.

The key is to read the block backwards. The polynomial

```text
Q(t) = P(h(m+d−t)) − A
```

has degree at most d. For t from zero through d, its values are integer multiples of 2A. In `propagate`, Mathlib's forward-difference formula and Newton's evaluation formula express Q at any nonnegative integer using integer binomial weights on these values. The differences of orders above d vanish. Thus Q(m+d) = −A is an integer multiple of 2A. This forces A = 0, since no odd integer is zero. Now P has d+1 distinct roots, contradicting P(1) = c. The lemmas `parity`, `block_impossible` and `no_pairs` carry out this argument.

## The optimal polynomial and the two lower bounds

Any d distinct positive zeros would give d+1 roots with zero itself. The seed excludes one. With no increasing pairs, the rational polynomial

```text
P(x) = c x ∏ over j in E of (x−j)/(1−j)
```

therefore fits all rows. Its degree 1 + |E| is minimal by the same root count. Its positive integer roots are exactly E, so E is also the intersection of the positive zero sets of all admissible polynomials. Conversely, restriction of any signed solution to each finite test gives the required real values.

For the first sharpness example take E empty and R the pairs (i,i+1) starting at i ≥ 1. Given at most d−1 selected left endpoints U, start v at zero and prescribe

```text
v(x+1) − v(x) = c ∏ over j in U of (1−x/j).
```

The right side is c at zero, vanishes at each selected left endpoint and has degree at most d−1. Thus every selected pair agrees even before squaring. The full d-row test fails by the finite obstruction. For the second example take d distinct forced zeros at indices at least two and no comparisons. Each smaller selection admits its own normalized product. All d zeros together are impossible. Both arguments include d = 1.

## Connection with the paper

[Theorem 6.3](https://doi.org/10.5281/zenodo.25156376) has d = 5L + 3. Its finite real realizations of (E1)–(E4) imply the tests by retaining just the selected zero and comparison rows and the required differences. Squaring discards the comparison signs. The sharp budget and the two examples extend the scalar argument. The paper supplies the gauge-theoretic construction and the interpretation of E and R. The theorem does not identify the sharpness examples with manifolds or prove that the geometric exceptional set is empty.

The [supporting library](ExoticCP2/Paper/Statements.lean) has 12 results outside the comparison. See the [claim map](CLAIM_MAP.tsv) and [inputs](ExoticCP2/Core/Interfaces.lean).

- The charge bound in c05 uses the specified lower bounds. Uniqueness at m = 1 requires equality of the distinguished charge with its upper bound. The rational extension in c06 uses finite real consistency and does not need shift closure in its first clause.
- The energy deduction in c07 uses the supplied integrated identities and moment inequality. The surgery induction in c10 uses both surgery inequalities and positive thresholds.
- The conclusions in c11 take the gauge and smooth-family input structures for k from 1 to 3 and odd n. Positive scalar curvature is for m = 0. The negative bound requires positive m outside the exceptional set. The jump and the supplied Seiberg–Witten predicates also require n = 1. The witnesses in c12 establish consistency of the abstract inputs.

The [audit](PrintAxioms.lean) checks dependencies against propositional extensionality, classical choice and quotient soundness. See [How to verify](README.md). For extended comparison run `lake comparator --paranoid`. For separate replay of the library and solution run `bash scripts/kernel_replay.sh` with ripgrep, GNU time and the checkers installed. This uses the default and paranoid Lean checkers, Lean4Lean, NanoDa, con-leche and con-ron. The independent statement module is excluded.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
