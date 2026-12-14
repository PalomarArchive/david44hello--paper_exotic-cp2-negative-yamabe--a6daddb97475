-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Core Forward-Difference Operator & Simultaneous Linear Constraint System (`ExoticCP2.Core.PolynomialSystem`)

Defines the iterated forward-difference operator `fwdDiff`, the countable `ℚ`-linear constraint
system `(E1)–(E4)` from Theorem 6.3, admissible witness polynomials, and the canonical exceptional
set `Z_{k, n}`.
-/

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

/-- Iterated forward difference `(Δ^r v)(m)` on sequences `v : ℕ → ℚ`. -/
def fwdDiff (v : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, m => v m
  | r + 1, m => fwdDiff v r (m + 1) - fwdDiff v r m

/-- The countable `ℚ`-linear system `(E1)–(E4)` of Theorem 6.3 for a sequence `v : ℕ → ℚ`:
- `(E1)` `v 0 = 0 ∧ v 1 = v1`
- `(E2)` `∀ m ∈ Eset, v m = 0`
- `(E3)` `∀ m m', m < m' → diffeoRel m m' → v m = (signs m m' : ℚ) * v m'`
- `(E4)` `∀ r ≥ 5 * L + 4, fwdDiff v r 0 = 0`. -/
def SatisfiesLinearSystem (v1 : ℚ) (L : ℕ) (Eset : Set ℕ)
    (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ) (v : ℕ → ℚ) : Prop :=
  (v 0 = 0 ∧ v 1 = v1) ∧
  (∀ m ∈ Eset, v m = 0) ∧
  (∀ m m' : ℕ, m < m' → diffeoRel m m' → v m = (signs m m' : ℚ) * v m') ∧
  (∀ r : ℕ, 5 * L + 4 ≤ r → fwdDiff v r 0 = 0)

/-- A rational polynomial `P ∈ ℚ[X]` is admissible for `(E1)–(E4)` if its values `m ↦ P.eval (m : ℚ)`
satisfy `(E1)–(E4)`. -/
def IsAdmissiblePoly (v1 : ℚ) (L : ℕ) (Eset : Set ℕ)
    (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ) (P : Polynomial ℚ) : Prop :=
  SatisfiesLinearSystem v1 L Eset diffeoRel signs (fun m => P.eval (m : ℚ))

/-- Canonical exceptional set `Z_{k, n} = {m ≥ 1 | ∀ admissible P, P(m) = 0}` (Theorem 6.3(3)). -/
def canonicalExceptionalSet (v1 : ℚ) (L : ℕ) (Eset : Set ℕ)
    (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ) : Set ℕ :=
  { m : ℕ | 1 ≤ m ∧ ∀ P : Polynomial ℚ,
      IsAdmissiblePoly v1 L Eset diffeoRel signs P → P.eval (m : ℚ) = 0 }

/-- Algebraic signed word-composition model (abstracting the sign algebra of Lemma 3.2):
a word multiplication with right identity `unitWord` and a multiplicative `{±1}`-valued sign
on `(Word, Charge)` pairs. Both unit-preservation and shift-invariance of comparison signs
are derived from `mul_unit`, `sign_pm_one`, and `sign_mul` in `c02`. -/
structure OrientationAlgebra where
  Word : Type
  mulWord : Word → Word → Word
  unitWord : Word
  mul_unit : ∀ w, mulWord w unitWord = w
  sign : Word → Charge → ℤ
  sign_pm_one : ∀ w q, sign w q = 1 ∨ sign w q = -1
  sign_mul : ∀ w₁ w₂ q₁ q₂, sign (mulWord w₁ w₂) (q₁ + q₂) = sign w₁ q₁ * sign w₂ q₂

end ExoticCP2
