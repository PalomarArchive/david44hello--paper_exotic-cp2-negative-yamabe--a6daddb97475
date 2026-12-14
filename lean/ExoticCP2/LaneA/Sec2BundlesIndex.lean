-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.ModEq

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem odd_sq_repr (a : ℤ) (ha : Odd a) :
    ∃ t : ℤ, 0 ≤ t ∧ a ^ 2 = 4 * t + 1 := by
  obtain ⟨m, rfl⟩ := ha
  refine ⟨m ^ 2 + m, ?_, by ring⟩
  have h : m * (m + 1) = m ^ 2 + m := by ring
  rw [← h]
  rcases le_or_gt 0 m with hm | hm
  · positivity
  · have hm1 : m + 1 ≤ 0 := by omega
    nlinarith

/-- **C01 (Section 2, Lemmas 2.1 & 2.2 — Triple-Twist Bundles, Charge Lattices, and Fredholm Index):**
1. Mod-diagonal `ℤ/2` lifting obstruction vanishes iff `w_A = w_B = w_C = w_T`.
2. Ineffective central gauge sign subgroup has exact cardinality `8`.
3. Every characteristic vector in `⟨-1⟩^{⊕ k}` satisfies `v · v ≡ -k (mod 4)` and `v · v ≤ -k`,
   so `-(v · v)/4 ∈ k/4 + ℤ` and `≥ k/4`.
4. Exact Fredholm index values (Lemma 2.2): `I_k(β_k) = 0`, `I_k(t_k) = 12`, `d_k(t_k) = 0`,
   additivity under connected sum, evenness on every admissible charge, and negative-coordinate
   regime `t_k.qA < 0 ∧ t_k.qB < 0 ∧ t_k.qC < 0 ∧ t_k.coordSum < 0 ↔ k ≤ 3`. -/
theorem c01_triple_twist_bundles_and_index :
    (∀ wA wB wC wT : ZMod 2,
      khatLiftObstruction wA wB wC wT = (0, 0, 0) ↔ wA = wT ∧ wB = wT ∧ wC = wT) ∧
    (ineffectiveCentralSigns.card = 8) ∧
    (∀ (k : ℕ) (v : Fin k → ℤ),
      IsCharacteristicVec k v →
      negDefSelfInt k v ≡ -(k : ℤ) [ZMOD 4] ∧
      negDefSelfInt k v ≤ -(k : ℤ) ∧
      (∃ m : ℤ, -(negDefSelfInt k v : ℚ) / 4 = (k : ℚ) / 4 + m) ∧
      (k : ℚ) / 4 ≤ -(negDefSelfInt k v : ℚ) / 4) ∧
    (∀ k : ℕ,
      framedIndex k (betaK k) = 0 ∧
      framedIndex k (tK k) = 12 ∧
      unframedIndex k (tK k) = 0 ∧
      ((tK k).qA < 0 ∧ (tK k).qB < 0 ∧ (tK k).qC < 0 ∧ (tK k).coordSum < 0 ↔ k ≤ 3)) ∧
    (∀ (k₁ k₂ : ℕ) (q₁ q₂ : Charge),
      framedIndex (k₁ + k₂) (q₁ + q₂) = framedIndex k₁ q₁ + framedIndex k₂ q₂) ∧
    (∀ (k : ℕ) (q : Charge),
      IsAdmissibleCharge k q → ∃ z : ℤ, framedIndex k q = 2 * (z : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro k v hv
    have hex : ∀ i : Fin k, ∃ t : ℤ, 0 ≤ t ∧ (v i) ^ 2 = 4 * t + 1 :=
      fun i => odd_sq_repr (v i) (hv i)
    choose t ht0 hteq using hex
    have hsum : ∑ i : Fin k, (v i) ^ 2 = 4 * (∑ i : Fin k, t i) + (k : ℤ) := by
      simp_rw [hteq, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hS0 : 0 ≤ ∑ i : Fin k, t i := Finset.sum_nonneg fun i _ => ht0 i
    have hneg : negDefSelfInt k v = -(k : ℤ) - 4 * (∑ i : Fin k, t i) := by
      unfold negDefSelfInt; rw [hsum]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.modEq_iff_dvd, hneg]
      refine ⟨∑ i : Fin k, t i, by ring⟩
    · linarith
    · refine ⟨∑ i : Fin k, t i, ?_⟩
      rw [hneg]; push_cast; ring
    · rw [hneg]; push_cast
      have hS0Q : (0 : ℚ) ≤ ∑ i : Fin k, (t i : ℚ) := by
        simpa [Int.cast_sum] using (show (0 : ℚ) ≤ ((∑ i : Fin k, t i : ℤ) : ℚ) by exact_mod_cast hS0)
      linarith
  · intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold framedIndex betaK; ring
    · unfold framedIndex tK betaK qStar; simp only [Charge.add_qA, Charge.add_qB, Charge.add_qC, Charge.add_qD]; ring
    · unfold unframedIndex framedIndex tK betaK qStar; simp only [Charge.add_qA, Charge.add_qB, Charge.add_qC, Charge.add_qD]; ring
    · unfold tK betaK qStar Charge.coordSum
      simp only [Charge.add_qA, Charge.add_qB, Charge.add_qC, Charge.add_qD]
      constructor
      · rintro ⟨hA, _, _, _⟩
        have hlt : (k : ℚ) < 4 := by linarith
        have hltN : k < 4 := by exact_mod_cast hlt
        omega
      · intro hk
        have hkQ : (k : ℚ) ≤ 3 := by exact_mod_cast hk
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro k₁ k₂ q₁ q₂
    unfold framedIndex
    simp only [Charge.add_qA, Charge.add_qB, Charge.add_qC, Charge.add_qD, Nat.cast_add]
    ring
  · intro k q ⟨nA, nB, nC, nD, hA, hB, hC, hD⟩
    refine ⟨-2 * (nA + nB + nC) - 12 * nD, ?_⟩
    unfold framedIndex
    rw [hA, hB, hC, hD]
    push_cast
    ring

end ExoticCP2
