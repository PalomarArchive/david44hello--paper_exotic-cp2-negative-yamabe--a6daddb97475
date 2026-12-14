/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # A sharp finite test for unsigned polynomial comparisons

This extends the scalar argument in Steps 1 and 2 of Theorem 6.3.
The paper supplies the geometry behind the finite diagrams. The comparison
does not construct gauge solutions or establish a statement about smooth
manifolds or Yamabe invariants.
-/

@[expose] public section
noncomputable section

namespace UnsignedDiagram

open Polynomial Finset

/-- Last entry needed for a finite selection of zero rows and increasing pairs. -/
def lastIndex (S : Finset ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  max 1 (max (S.sup id) (T.sup Prod.snd))

/-- Binomial difference of order r at the origin. -/
def difference (v : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1 : ℝ) ^ (r-j) * r.choose j * v j

/-- Each selection of at most b rows gets its own table. Only entries up to
`lastIndex S T` are used. The seed and difference equations are always imposed. -/
def Tests (d b : ℕ) (c : ℚ) (E : Set ℕ) (R : ℕ → ℕ → Prop) (check : ℝ → ℝ → Prop) : Prop :=
  ∀ (S : Finset ℕ) (T : Finset (ℕ × ℕ)),
    S.card + T.card ≤ b → (∀ j ∈ S, j ∈ E) → (∀ p ∈ T, p.1 < p.2 ∧ R p.1 p.2) →
    ∃ v : ℕ → ℝ, v 0 = 0 ∧ v 1 = c ∧ (∀ j ∈ S, v j = 0) ∧
      (∀ p ∈ T, check (v p.1) (v p.2)) ∧
      ∀ r, d < r → r ≤ lastIndex S T → difference v r = 0

def sameSquare (u v : ℝ) : Prop := u ^ 2 = v ^ 2

/-- A simultaneous signed solution with rational coefficients. -/
def Fits (d : ℕ) (c : ℚ) (E : Set ℕ) (R : ℕ → ℕ → Prop) (σ : ℕ → ℕ → ℤ)
    (P : ℚ[X]) : Prop :=
  P.natDegree ≤ d ∧ P.eval 0 = 0 ∧ P.eval 1 = c ∧
    (∀ j ∈ E, P.eval (j : ℚ) = 0) ∧
    ∀ i j, i < j → R i j → P.eval (i : ℚ) = (σ i j : ℚ) * P.eval (j : ℚ)

/-- The normalized product with the mandatory root at zero. -/
def normalized (c : ℚ) (S : Finset ℕ) : ℚ[X] :=
  C c * X * ∏ j ∈ S, C ((1 - (j : ℚ))⁻¹) * (X - C (j : ℚ))

def adjacent (i j : ℕ) : Prop := 1 ≤ i ∧ j = i + 1

/-- Sharp row threshold for the scalar diagram of Theorem 6.3 (d = 5L + 3 there).
For positive d, nonzero rational seed, positive zero indices and a shift-closed
relation, d unsigned rows per test characterize global rational solvability for
every prescribed sign assignment. The normalized product attains minimum degree
and has exactly the forced positive roots. The bound fails at d−1 even for
positive adjacent comparisons alone, and also for d zero rows above one. -/
theorem sharp_unsigned_diagram_threshold (d : ℕ) (hd : 1 ≤ d) (c : ℚ) (hc : c ≠ 0) :
    (∀ (E : Set ℕ) (R : ℕ → ℕ → Prop), (∀ j ∈ E, 1 ≤ j) →
      (∀ i j r, R i j → R (i+r) (j+r)) →
      (Tests d d c E R sameSquare ↔
        (∀ i j, i < j → ¬ R i j) ∧ E.Finite ∧ 1 ∉ E ∧ E.ncard < d) ∧
      (∀ σ : ℕ → ℕ → ℤ, (∀ i j, σ i j = 1 ∨ σ i j = -1) →
        (Tests d d c E R sameSquare ↔ ∃ P, Fits d c E R σ P) ∧
        (Tests d d c E R sameSquare →
          ∃ S : Finset ℕ, (S : Set ℕ) = E ∧ Fits d c E R σ (normalized c S) ∧
            (normalized c S).natDegree = S.card + 1 ∧
            (∀ P, Fits d c E R σ P → S.card + 1 ≤ P.natDegree) ∧
            (∀ j : ℕ, 1 ≤ j → ((normalized c S).eval (j : ℚ) = 0 ↔ j ∈ E)) ∧
            {j : ℕ | 1 ≤ j ∧ ∀ P, Fits d c E R σ P → P.eval (j : ℚ) = 0} = E))) ∧
    (Tests d (d-1) c ∅ adjacent Eq ∧ ¬ Tests d d c ∅ adjacent sameSquare) ∧
    (∀ S : Finset ℕ, S.card = d → (∀ j ∈ S, 2 ≤ j) →
      Tests d (d-1) c S (fun _ _ => False) sameSquare ∧
      ¬ Tests d d c S (fun _ _ => False) sameSquare) := by
  sorry

end UnsignedDiagram
