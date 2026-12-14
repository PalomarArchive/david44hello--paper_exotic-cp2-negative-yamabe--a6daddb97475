-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem sum_twisted_eq (q : Charge) :
    ∑ i : Fin 3, q.twistedCoord i = q.qA + q.qB + q.qC := by
  simp [Fin.sum_univ_three, Charge.twistedCoord, add_assoc]

/-- **C03 (Section 4, Lemma 4.1 & Theorem 4.2 — Complete Marked Stabilizer Index Elimination):**
1. For `1 ≤ k ≤ 3`, any `k`-admissible charge `q` with `q_D ≥ 0`, `q_i ≥ k/4` for `i ∈ J`,
   `ℓ` final marks of weight `≥ 1` each, and augmented sum `a(q, w) < 0` satisfies
   `a(q, w) ≤ -k/4` and `u := ∑_{i ∉ J} q_i ≤ -ℓ - k/4 - |J| * k/4`.
2. Fixed-symbol ceiling monotonicity (`k/8 - u/2 > 0`):
   - For `J ≠ ∅` (`r ≤ 4`): `fixedSymbolCeiling k ℓ r u ≤ 1 - 2 ℓ - 5k/2 < 0` (at most `-3/2`).
   - For `J = ∅` (`r ≤ 8`): raw `fixedSymbolCeiling k ℓ r u ≤ 1`, and subtracting the
     `9`-dimensional `K_{ABC} = SU(2)^3` orbit slice gives `fixedSymbolCeiling k ℓ r u - 9 ≤ -8 < 0`. -/
theorem c03_marked_stabilizer_index_elimination :
    (∀ (k ℓ : ℕ) (q : Charge) (w : Fin ℓ → Charge) (J : Finset (Fin 3)),
      1 ≤ k → k ≤ 3 →
      IsAdmissibleCharge k q →
      0 ≤ q.qD →
      (∀ i ∈ J, (k : ℚ) / 4 ≤ q.twistedCoord i) →
      (∀ j : Fin ℓ, (w j).IsNonnegIntegral ∧ 1 ≤ (w j).coordSum) →
      q.coordSum + ∑ j : Fin ℓ, (w j).coordSum < 0 →
      q.coordSum + ∑ j : Fin ℓ, (w j).coordSum ≤ -(k : ℚ) / 4 ∧
      q.unreducedSum J ≤ -(ℓ : ℚ) - (k : ℚ) / 4 - (J.card : ℚ) * ((k : ℚ) / 4)) ∧
    (∀ (k ℓ : ℕ) (r u : ℚ) (J : Finset (Fin 3)),
      1 ≤ k → k ≤ 3 →
      u ≤ -(ℓ : ℚ) - (k : ℚ) / 4 - (J.card : ℚ) * ((k : ℚ) / 4) →
      0 < (k : ℚ) / 8 - u / 2 ∧
      (J.Nonempty → r ≤ 4 →
        fixedSymbolCeiling k ℓ r u ≤ 1 - 2 * (ℓ : ℚ) - 5 * (k : ℚ) / 2 ∧
        fixedSymbolCeiling k ℓ r u ≤ -(3 : ℚ) / 2) ∧
      (J = ∅ → r ≤ 8 →
        fixedSymbolCeiling k ℓ r u ≤ 1 ∧
        fixedSymbolCeiling k ℓ r u - 9 ≤ -8)) := by
  constructor
  · intro k ℓ q w J hk1 hk3 ⟨nA, nB, nC, nD, hA, hB, hC, hD⟩ hqD hJ hw ha_neg
    have hw_int : ∀ j : Fin ℓ, ∃ m : ℤ, (w j).coordSum = (m : ℚ) := by
      intro j
      obtain ⟨⟨a, b, c, d, hj⟩, _⟩ := hw j
      refine ⟨(a : ℤ) + b + c + d, ?_⟩
      rw [hj]; unfold Charge.coordSum; push_cast; ring
    choose mw hmw using hw_int
    let M : ℤ := nA + nB + nC + nD + ∑ j : Fin ℓ, mw j
    have ha_eq : q.coordSum + ∑ j : Fin ℓ, (w j).coordSum = 3 * (k : ℚ) / 4 + (M : ℚ) := by
      simp_rw [hmw]
      unfold Charge.coordSum
      rw [hA, hB, hC, hD]
      dsimp only [M]
      push_cast
      ring
    have hM_le : M ≤ -(k : ℤ) := by
      have h4 : 3 * (k : ℚ) + 4 * (M : ℚ) < 0 := by linarith
      have h4Z : 3 * (k : ℤ) + 4 * M < 0 := by exact_mod_cast h4
      omega
    have ha_le : q.coordSum + ∑ j : Fin ℓ, (w j).coordSum ≤ -(k : ℚ) / 4 := by
      rw [ha_eq]
      have hMQ : (M : ℚ) ≤ -(k : ℚ) := by exact_mod_cast hM_le
      linarith
    have hw_sum : (ℓ : ℚ) ≤ ∑ j : Fin ℓ, (w j).coordSum := by
      calc (ℓ : ℚ) = ∑ _j : Fin ℓ, (1 : ℚ) := by simp
        _ ≤ ∑ j : Fin ℓ, (w j).coordSum := Finset.sum_le_sum fun j _ => (hw j).2
    have hJ_sum : (J.card : ℚ) * ((k : ℚ) / 4) ≤ ∑ i ∈ J, q.twistedCoord i := by
      calc (J.card : ℚ) * ((k : ℚ) / 4)
          = ∑ _i ∈ J, ((k : ℚ) / 4) := by simp
        _ ≤ ∑ i ∈ J, q.twistedCoord i := Finset.sum_le_sum fun i hi => hJ i hi
    have hsplit : q.unreducedSum J + ∑ i ∈ J, q.twistedCoord i = q.qA + q.qB + q.qC := by
      unfold Charge.unreducedSum
      rw [Finset.sum_sdiff (Finset.subset_univ J), sum_twisted_eq]
    have hu_le : q.unreducedSum J ≤ -(ℓ : ℚ) - (k : ℚ) / 4 - (J.card : ℚ) * ((k : ℚ) / 4) := by
      unfold Charge.coordSum at ha_le hw_sum
      linarith [ha_le, hw_sum, hJ_sum, hsplit, hqD]
    exact ⟨ha_le, hu_le⟩
  · intro k ℓ r u J hk1 hk3 hu
    have hk1Q : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk1
    have hℓ0 : (0 : ℚ) ≤ (ℓ : ℚ) := by exact_mod_cast Nat.zero_le ℓ
    have hJ0 : (0 : ℚ) ≤ (J.card : ℚ) := by exact_mod_cast Nat.zero_le J.card
    have hcoef : 0 < (k : ℚ) / 8 - u / 2 := by
      have hJk : (0 : ℚ) ≤ (J.card : ℚ) * ((k : ℚ) / 4) := mul_nonneg hJ0 (by linarith)
      linarith
    refine ⟨hcoef, ?_, ?_⟩
    · intro hJne hr4
      have hJ1 : (1 : ℚ) ≤ (J.card : ℚ) := by
        exact_mod_cast Finset.one_le_card.mpr hJne
      have hu2 : u ≤ -(ℓ : ℚ) - (k : ℚ) / 2 := by nlinarith
      have hceil : fixedSymbolCeiling k ℓ r u ≤ 6 * u + (k : ℚ) / 2 + 4 * (ℓ : ℚ) + 1 := by
        unfold fixedSymbolCeiling
        have hr_step : r * ((k : ℚ) / 8 - u / 2) ≤ 4 * ((k : ℚ) / 8 - u / 2) :=
          mul_le_mul_of_nonneg_right hr4 (le_of_lt hcoef)
        linarith
      refine ⟨by linarith, by linarith⟩
    · intro hJempty hr8
      subst hJempty
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero] at hu
      have hceil : fixedSymbolCeiling k ℓ r u ≤ 4 * u + (k : ℚ) + 4 * (ℓ : ℚ) + 1 := by
        unfold fixedSymbolCeiling
        have hr_step : r * ((k : ℚ) / 8 - u / 2) ≤ 8 * ((k : ℚ) / 8 - u / 2) :=
          mul_le_mul_of_nonneg_right hr8 (le_of_lt hcoef)
        linarith
      refine ⟨by linarith, by linarith⟩

end ExoticCP2
