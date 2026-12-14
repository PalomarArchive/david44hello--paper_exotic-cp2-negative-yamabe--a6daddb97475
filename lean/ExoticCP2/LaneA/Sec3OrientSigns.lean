-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
public import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem units_int_eq_one_of_odd_pow {u : ℤˣ} {n : ℕ} (hn : Odd n) (hu : u ^ n = 1) :
    u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rfl
  · exfalso
    have hval : (((-1 : ℤˣ) ^ n : ℤˣ) : ℤ) = (1 : ℤ) := by
      rw [hu]; rfl
    rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Odd.neg_one_pow hn] at hval
    omega

/-- **C02 (Section 3, Lemmas 3.1 & 3.2 — Odd-Order Sign Triviality, Symplectic Multipliers, and Algebraic Word Sign Composition):**
1. Any homomorphism from an odd-order finite group to `ℤˣ` (i.e. `{±1}`) is trivial (odd-order
   `H_1` annihilates the `H^3` sign obstruction while preserving sign).
2. The four symplectic `π_3`-to-`π_4` multipliers `(12, 12, 12, 32)` all vanish in `ZMod 2`.
3. In the algebraic `OrientationAlgebra` model (abstracting the sign rules of Lemma 3.2 without
   formalizing geometric determinant-line transport), `sign unitWord 0 = 1`, `unitWord` preserves
   sign at charge `0`, and the comparison sign `sign w₁ q₁ * sign w₂ q₂` is in `{±1}` and
   invariant under simultaneous charge shifts `q ↦ q + a` (all derived from `mul_unit`,
   `sign_pm_one`, and `sign_mul`). -/
theorem c02_orientation_signs_and_word_composition :
    (∀ {A : Type} [Group A] [Fintype A],
      Odd (Fintype.card A) → ∀ φ : A →* ℤˣ, ∀ x : A, φ x = 1) ∧
    (((12 : ZMod 2) = 0) ∧ ((32 : ZMod 2) = 0)) ∧
    (∀ (O : OrientationAlgebra) (w₁ w₂ : O.Word) (q₁ q₂ a : Charge),
      O.sign O.unitWord 0 = 1 ∧
      (O.sign w₁ q₁ * O.sign w₂ q₂ = 1 ∨ O.sign w₁ q₁ * O.sign w₂ q₂ = -1) ∧
      O.sign (O.mulWord w₁ O.unitWord) q₁ = O.sign w₁ q₁ ∧
      O.sign w₁ (q₁ + a) * O.sign w₂ (q₂ + a) = O.sign w₁ q₁ * O.sign w₂ q₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ hodd φ x
    have hx : x ^ Fintype.card A = 1 := pow_card_eq_one
    have hpow : (φ x) ^ Fintype.card A = 1 := by
      rw [← map_pow, hx, map_one]
    exact units_int_eq_one_of_odd_pow hodd hpow
  · decide
  · intro O w₁ w₂ q₁ q₂ a
    have h00 : (0 : Charge) + 0 = 0 := by ext <;> simp
    have hunit0 : O.sign O.unitWord 0 = 1 := by
      have hmul := O.sign_mul O.unitWord O.unitWord 0 0
      rw [O.mul_unit, h00] at hmul
      rcases O.sign_pm_one O.unitWord 0 with h | h
      · exact h
      · rw [h] at hmul; omega
    have hshift : ∀ w q, O.sign w (q + a) = O.sign w q * O.sign O.unitWord a := by
      intro w q
      have hmul := O.sign_mul w O.unitWord q a
      rw [O.mul_unit] at hmul
      exact hmul
    have hsq : O.sign O.unitWord a * O.sign O.unitWord a = 1 := by
      rcases O.sign_pm_one O.unitWord a with h | h <;> rw [h] <;> norm_num
    refine ⟨hunit0, ?_, ?_, ?_⟩
    · rcases O.sign_pm_one w₁ q₁ with h1 | h1 <;>
      rcases O.sign_pm_one w₂ q₂ with h2 | h2 <;>
        simp [h1, h2]
    · rw [O.mul_unit]
    · rw [hshift w₁ q₁, hshift w₂ q₂]
      calc (O.sign w₁ q₁ * O.sign O.unitWord a) * (O.sign w₂ q₂ * O.sign O.unitWord a)
          = (O.sign w₁ q₁ * O.sign w₂ q₂) * (O.sign O.unitWord a * O.sign O.unitWord a) := by ring
        _ = O.sign w₁ q₁ * O.sign w₂ q₂ := by rw [hsq, mul_one]

end ExoticCP2
