-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem nonnegIntegral_ne_zero_coordSum_ge_one (q : Charge)
    (hq : q.IsNonnegIntegral) (hne : q ≠ 0) : (1 : ℚ) ≤ q.coordSum := by
  obtain ⟨a, b, c, d, rfl⟩ := hq
  have hneN : ¬ (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) := by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    apply hne
    ext <;> simp
  have h1 : 1 ≤ a + b + c + d := by omega
  dsimp only [Charge.coordSum]
  exact_mod_cast h1

private theorem fwdDiff_eq_binom_sum (v : ℕ → ℚ) :
    ∀ (r m : ℕ),
      fwdDiff v r m =
        ∑ j ∈ Finset.range (r + 1),
          ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + j) := by
  intro r
  induction r with
  | zero =>
    intro m
    simp [fwdDiff]
  | succ r ih =>
    intro m
    rw [fwdDiff, ih (m + 1), ih m]
    have hsplit1 :
        ∑ j ∈ Finset.range (r + 1), ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + 1 + j) =
        ∑ j ∈ Finset.range r, ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + (j + 1)) +
          v (m + (r + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
        show ∀ j, m + 1 + j = m + (j + 1) by intro j; omega]
    have hsplit2 :
        ∑ j ∈ Finset.range (r + 1), ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + j) =
        ((-1 : ℚ) ^ r) * v m +
          ∑ j ∈ Finset.range r,
            ((-1 : ℚ) ^ (r - (j + 1))) * (Nat.choose r (j + 1) : ℚ) * v (m + (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero, add_comm]
    have hrhs :
        ∑ j ∈ Finset.range (r + 2),
          ((-1 : ℚ) ^ (r + 1 - j)) * (Nat.choose (r + 1) j : ℚ) * v (m + j) =
        ((-1 : ℚ) ^ (r + 1)) * v m +
          (∑ j ∈ Finset.range r,
            ((-1 : ℚ) ^ (r - j)) * (Nat.choose (r + 1) (j + 1) : ℚ) * v (m + (j + 1))) +
          v (m + (r + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul,
        Nat.sub_zero, Nat.choose_zero_right, mul_one, add_zero, Nat.add_sub_add_right]
      ring
    rw [hsplit1, hsplit2, hrhs]
    have hcomb :
        (∑ j ∈ Finset.range r, ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + (j + 1))) -
        (∑ j ∈ Finset.range r, ((-1 : ℚ) ^ (r - (j + 1))) * (Nat.choose r (j + 1) : ℚ) * v (m + (j + 1))) =
        ∑ j ∈ Finset.range r, ((-1 : ℚ) ^ (r - j)) * (Nat.choose (r + 1) (j + 1) : ℚ) * v (m + (j + 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjr : j < r := Finset.mem_range.mp hj
      have hsub : r - j = (r - (j + 1)) + 1 := by omega
      rw [Nat.choose_succ_succ, Nat.cast_add, hsub, pow_succ]
      ring
    rw [pow_succ]
    linarith

private theorem newton_inversion (m : ℕ) :
    ∀ v : ℕ → ℚ, v m = ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * fwdDiff v j 0 := by
  induction m with
  | zero =>
    intro v
    simp [fwdDiff]
  | succ m ih =>
    intro v
    have hshift : ∀ j : ℕ, fwdDiff (fun n => v (n + 1)) j 0 = fwdDiff v j 1 := by
      intro j
      have hgen : ∀ k : ℕ, fwdDiff (fun n => v (n + 1)) j k = fwdDiff v j (k + 1) := by
        induction j with
        | zero => intro k; rfl
        | succ j ihj => intro k; simp only [fwdDiff, ihj]
      exact hgen 0
    have hstep : ∀ j : ℕ, fwdDiff v j 1 = fwdDiff v (j + 1) 0 + fwdDiff v j 0 := by
      intro j
      simp only [fwdDiff]
      ring
    have h1 := ih (fun n => v (n + 1))
    simp_rw [hshift, hstep, mul_add, Finset.sum_add_distrib] at h1
    rw [h1]
    have hA :
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * fwdDiff v (j + 1) 0 =
        ∑ j ∈ Finset.range m, (Nat.choose m j : ℚ) * fwdDiff v (j + 1) 0 + fwdDiff v (m + 1) 0 := by
      rw [Finset.sum_range_succ]; simp
    have hB :
        ∑ j ∈ Finset.range (m + 1), (Nat.choose m j : ℚ) * fwdDiff v j 0 =
        fwdDiff v 0 0 + ∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℚ) * fwdDiff v (j + 1) 0 := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hR :
        ∑ j ∈ Finset.range (m + 2), (Nat.choose (m + 1) j : ℚ) * fwdDiff v j 0 =
        fwdDiff v 0 0 +
          (∑ j ∈ Finset.range m, (Nat.choose (m + 1) (j + 1) : ℚ) * fwdDiff v (j + 1) 0) +
          fwdDiff v (m + 1) 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.choose_zero_right]
      ring
    rw [hA, hB, hR]
    have hmid :
        (∑ j ∈ Finset.range m, (Nat.choose m j : ℚ) * fwdDiff v (j + 1) 0) +
        (∑ j ∈ Finset.range m, (Nat.choose m (j + 1) : ℚ) * fwdDiff v (j + 1) 0) =
        ∑ j ∈ Finset.range m, (Nat.choose (m + 1) (j + 1) : ℚ) * fwdDiff v (j + 1) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

private noncomputable def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | j + 1 => Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹) * (binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ)))

private theorem binomPoly_natDegree_le (j : ℕ) : (binomPoly j).natDegree ≤ j := by
  induction j with
  | zero => simp [binomPoly]
  | succ j ih =>
    unfold binomPoly
    have h1 : (Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹) *
        (binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ)))).natDegree ≤
        (binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ))).natDegree := by
      have := Polynomial.natDegree_mul_le (p := Polynomial.C (((j + 1 : ℕ) : ℚ)⁻¹))
        (q := binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ)))
      simpa [Polynomial.natDegree_C] using this
    have h2 : (binomPoly j * (Polynomial.X - Polynomial.C (j : ℚ))).natDegree ≤
        (binomPoly j).natDegree + (Polynomial.X - Polynomial.C (j : ℚ)).natDegree :=
      Polynomial.natDegree_mul_le
    have h3 : (Polynomial.X - Polynomial.C (j : ℚ)).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (j : ℚ)
    omega

private theorem binomPoly_eval_nat (j m : ℕ) :
    (binomPoly j).eval (m : ℚ) = (Nat.choose m j : ℚ) := by
  induction j with
  | zero => simp [binomPoly]
  | succ j ih =>
    simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, ih]
    have hrec : (Nat.choose m (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
        (Nat.choose m j : ℚ) * ((m : ℚ) - (j : ℚ)) := by
      rcases le_or_gt (j + 1) m with hjm | hjm
      · have hN := Nat.choose_succ_right_eq m j
        have hQ : (Nat.choose m (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) =
            (Nat.choose m j : ℚ) * ((m - j : ℕ) : ℚ) := by
          exact_mod_cast hN
        rw [hQ, Nat.cast_sub (by omega)]
      · have h1 : Nat.choose m (j + 1) = 0 := Nat.choose_eq_zero_of_lt hjm
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjm) with rfl | hlt
        · simp
        · have h2 : Nat.choose m j = 0 := Nat.choose_eq_zero_of_lt hlt
          simp [h1, h2]
    have hne : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [← hrec]
    field_simp [hne]

/-- **C05 (Section 6.1, Propositions 6.1 & 6.2 — `m = 1` Charge Uniqueness, High Finite-Difference Vanishing, and Newton Recovery):**
1. At `m = 1`, any charge decomposition `q_E + ∑_{j=1}^k q_j + q_B + q_cyl = t_k` with
   `q_j ≥ β_1`, `q_B ≥ 0`, `q_cyl ≥ 0` forces `q_E ≤ q_*`, and equality `q_E = q_*` forces
   `∀ j, q_j = β_1`, `q_B = 0`, and `q_cyl = 0`.
2. High finite-difference charge obstruction (`Prop. 6.2`): for `1 ≤ k ≤ 3`, `L : ℕ`, and any
   decomposition `q_0 + ∑_{i=1}^r q_i = t_k` with `q_0` `k`-admissible, each `q_i` integral,
   every coordinate sum `≥ -L`, and a protected sphere index set `K : Finset (Fin r)` with
   `K.card ≤ 4` (so `≤ 5` components total including the base `q_0`) outside which every `q_i`
   is nonnegative integral and nonzero (`coordSum ≥ 1`), one must have `r ≤ 5 * L + 3`
   (so no decomposition exists for `r ≥ 5 * L + 4`).
3. Closed-form binomial expansion of `fwdDiff v r m` and exact Newton polynomial recovery:
   if `∀ r ≥ D + 1, fwdDiff v r 0 = 0`, then there exists `P : Polynomial ℚ` of degree `≤ D`
   such that `∀ m : ℕ, P.eval (m : ℚ) = v m`. -/
theorem c05_connected_sum_m1_uniqueness_and_high_differences :
    (∀ (k : ℕ) (qE qB qCyl : Charge) (qCP : Fin k → Charge),
      (∀ j : Fin k, betaK 1 ≤ qCP j) →
      0 ≤ qB → 0 ≤ qCyl →
      qE + (⟨∑ j, (qCP j).qA, ∑ j, (qCP j).qB, ∑ j, (qCP j).qC, ∑ j, (qCP j).qD⟩ : Charge) +
        qB + qCyl = tK k →
      qE ≤ qStar ∧
      (qE = qStar → (∀ j : Fin k, qCP j = betaK 1) ∧ qB = 0 ∧ qCyl = 0)) ∧
    (∀ (k L r : ℕ) (q0 : Charge) (qs : Fin r → Charge),
      1 ≤ k → k ≤ 3 →
      IsAdmissibleCharge k q0 →
      (∀ i : Fin r, (qs i).IsIntegral) →
      q0 + (⟨∑ i, (qs i).qA, ∑ i, (qs i).qB, ∑ i, (qs i).qC, ∑ i, (qs i).qD⟩ : Charge) = tK k →
      -(L : ℚ) ≤ q0.coordSum →
      (∀ i : Fin r, -(L : ℚ) ≤ (qs i).coordSum) →
      (∃ K : Finset (Fin r), K.card ≤ 4 ∧
        ∀ i : Fin r, i ∉ K → (qs i).IsNonnegIntegral ∧ qs i ≠ 0) →
      r ≤ 5 * L + 3) ∧
    (∀ (v : ℕ → ℚ) (r m : ℕ),
      fwdDiff v r m =
        ∑ j ∈ Finset.range (r + 1),
          ((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) * v (m + j)) ∧
    (∀ (D : ℕ) (v : ℕ → ℚ),
      (∀ r : ℕ, D + 1 ≤ r → fwdDiff v r 0 = 0) →
      ∃ P : Polynomial ℚ, P.natDegree ≤ D ∧ ∀ m : ℕ, P.eval (m : ℚ) = v m) := by
  refine ⟨?_, ?_, fwdDiff_eq_binom_sum, ?_⟩
  · intro k qE qB qCyl qCP hCP hB hCyl hsum
    have hA_eq : qE.qA + ∑ j, (qCP j).qA + qB.qA + qCyl.qA = (k : ℚ) / 4 - 1 := by
      have := congrArg Charge.qA hsum; simpa [tK, betaK, qStar, sub_eq_add_neg] using this
    have hB_eq : qE.qB + ∑ j, (qCP j).qB + qB.qB + qCyl.qB = (k : ℚ) / 4 - 1 := by
      have := congrArg Charge.qB hsum; simpa [tK, betaK, qStar, sub_eq_add_neg] using this
    have hC_eq : qE.qC + ∑ j, (qCP j).qC + qB.qC + qCyl.qC = (k : ℚ) / 4 - 1 := by
      have := congrArg Charge.qC hsum; simpa [tK, betaK, qStar, sub_eq_add_neg] using this
    have hD_eq : qE.qD + ∑ j, (qCP j).qD + qB.qD + qCyl.qD = 0 := by
      have := congrArg Charge.qD hsum; simpa [tK, betaK, qStar] using this
    have hsumA : (k : ℚ) / 4 ≤ ∑ j : Fin k, (qCP j).qA := by
      calc (k : ℚ) / 4 = ∑ _j : Fin k, ((1 : ℚ) / 4) := by simp [div_eq_mul_inv]
        _ ≤ ∑ j : Fin k, (qCP j).qA := Finset.sum_le_sum fun j _ => by simpa [betaK] using (hCP j).1
    have hsumB : (k : ℚ) / 4 ≤ ∑ j : Fin k, (qCP j).qB := by
      calc (k : ℚ) / 4 = ∑ _j : Fin k, ((1 : ℚ) / 4) := by simp [div_eq_mul_inv]
        _ ≤ ∑ j : Fin k, (qCP j).qB := Finset.sum_le_sum fun j _ => by simpa [betaK] using (hCP j).2.1
    have hsumC : (k : ℚ) / 4 ≤ ∑ j : Fin k, (qCP j).qC := by
      calc (k : ℚ) / 4 = ∑ _j : Fin k, ((1 : ℚ) / 4) := by simp [div_eq_mul_inv]
        _ ≤ ∑ j : Fin k, (qCP j).qC := Finset.sum_le_sum fun j _ => by simpa [betaK] using (hCP j).2.2.1
    have hsumD : (0 : ℚ) ≤ ∑ j : Fin k, (qCP j).qD :=
      Finset.sum_nonneg fun j _ => by simpa [betaK] using (hCP j).2.2.2
    obtain ⟨hBA, hBB, hBC, hBD⟩ := hB
    obtain ⟨hCA, hCB, hCC, hCD⟩ := hCyl
    simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD] at hBA hBB hBC hBD hCA hCB hCC hCD
    have hle : qE ≤ qStar :=
      ⟨by simpa [qStar] using (by linarith : qE.qA ≤ -1),
       by simpa [qStar] using (by linarith : qE.qB ≤ -1),
       by simpa [qStar] using (by linarith : qE.qC ≤ -1),
       by simpa [qStar] using (by linarith : qE.qD ≤ 0)⟩
    refine ⟨hle, ?_⟩
    intro hEq
    subst hEq
    simp only [qStar] at hA_eq hB_eq hC_eq hD_eq
    have hB_eq0 : qB = 0 := by
      ext <;> (simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD]; linarith)
    have hCyl_eq0 : qCyl = 0 := by
      ext <;> (simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD]; linarith)
    have hCP_eq : ∀ j : Fin k, qCP j = betaK 1 := by
      have hA0 : ∑ j : Fin k, ((qCP j).qA - 1 / 4) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hB0 : ∑ j : Fin k, ((qCP j).qB - 1 / 4) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hC0 : ∑ j : Fin k, ((qCP j).qC - 1 / 4) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
      have hD0 : ∑ j : Fin k, (qCP j).qD = 0 := by
        linarith
      have hA_each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        have := (hCP j).1; simp only [betaK, Nat.cast_one] at this; linarith)).mp hA0
      have hB_each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        have := (hCP j).2.1; simp only [betaK, Nat.cast_one] at this; linarith)).mp hB0
      have hC_each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        have := (hCP j).2.2.1; simp only [betaK, Nat.cast_one] at this; linarith)).mp hC0
      have hD_each := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by
        have := (hCP j).2.2.2; simp only [betaK] at this; linarith)).mp hD0
      intro j
      ext
      · have := hA_each j (Finset.mem_univ j); simp only [betaK, Nat.cast_one]; linarith
      · have := hB_each j (Finset.mem_univ j); simp only [betaK, Nat.cast_one]; linarith
      · have := hC_each j (Finset.mem_univ j); simp only [betaK, Nat.cast_one]; linarith
      · exact hD_each j (Finset.mem_univ j)
    exact ⟨hCP_eq, hB_eq0, hCyl_eq0⟩
  · intro k L r q0 qs hk1 hk3 _ _ hsum hq0 hqs ⟨K, hKcard, hKout⟩
    have hcoord : q0.coordSum + ∑ i : Fin r, (qs i).coordSum = 3 * (k : ℚ) / 4 - 3 := by
      have hA := congrArg Charge.qA hsum
      have hB := congrArg Charge.qB hsum
      have hC := congrArg Charge.qC hsum
      have hD := congrArg Charge.qD hsum
      simp only [Charge.add_qA, Charge.add_qB, Charge.add_qC, Charge.add_qD, tK, betaK, qStar] at hA hB hC hD
      unfold Charge.coordSum
      simp only [Finset.sum_add_distrib]
      linarith
    have hsplit : (∑ i : Fin r, (qs i).coordSum) =
        (∑ i ∈ K, (qs i).coordSum) + (∑ i ∈ Finset.univ \ K, (qs i).coordSum) := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ K)]
    have hK_lb : -(K.card : ℚ) * (L : ℚ) ≤ ∑ i ∈ K, (qs i).coordSum := by
      calc -(K.card : ℚ) * (L : ℚ) = ∑ _i ∈ K, (-(L : ℚ)) := by simp
        _ ≤ ∑ i ∈ K, (qs i).coordSum := Finset.sum_le_sum fun i _ => hqs i
    have hU_lb : ((Finset.univ \ K).card : ℚ) ≤ ∑ i ∈ Finset.univ \ K, (qs i).coordSum := by
      calc ((Finset.univ \ K).card : ℚ) = ∑ _i ∈ Finset.univ \ K, (1 : ℚ) := by simp
        _ ≤ ∑ i ∈ Finset.univ \ K, (qs i).coordSum := Finset.sum_le_sum fun i hi => by
          have hni : i ∉ K := (Finset.mem_sdiff.mp hi).2
          exact nonnegIntegral_ne_zero_coordSum_ge_one (qs i) (hKout i hni).1 (hKout i hni).2
    have hUcard : (Finset.univ \ K).card + K.card = r := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ K), Finset.card_univ, Fintype.card_fin]
    have hK4Q : (K.card : ℚ) ≤ 4 := by exact_mod_cast hKcard
    have hLQ : (0 : ℚ) ≤ (L : ℚ) := by exact_mod_cast Nat.zero_le L
    have hk3Q : (k : ℚ) ≤ 3 := by exact_mod_cast hk3
    have hUcardQ : ((Finset.univ \ K).card : ℚ) + (K.card : ℚ) = (r : ℚ) := by exact_mod_cast hUcard
    have hrQ : 4 * (r : ℚ) ≤ 20 * (L : ℚ) + 13 := by nlinarith
    have hrN : 4 * r ≤ 20 * L + 13 := by exact_mod_cast hrQ
    omega
  · intro D v hv
    let P : Polynomial ℚ := ∑ j ∈ Finset.range (D + 1), Polynomial.C (fwdDiff v j 0) * binomPoly j
    refine ⟨P, ?_, ?_⟩
    · have hsum_deg : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
          (∀ j ∈ s, (f j).natDegree ≤ D) → (∑ j ∈ s, f j).natDegree ≤ D := by
        intro s f hf
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs =>
          rw [Finset.sum_cons]
          exact le_trans (Polynomial.natDegree_add_le _ _)
            (max_le (hf a (Finset.mem_cons_self a s))
              (ihs fun j hj => hf j (Finset.mem_cons_of_mem hj)))
      refine hsum_deg _ _ fun j hj => ?_
      have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hcm : (Polynomial.C (fwdDiff v j 0) * binomPoly j).natDegree ≤ (binomPoly j).natDegree := by
        have := Polynomial.natDegree_mul_le (p := Polynomial.C (fwdDiff v j 0)) (q := binomPoly j)
        simpa [Polynomial.natDegree_C] using this
      exact le_trans hcm (le_trans (binomPoly_natDegree_le j) hjD)
    · intro m
      rw [newton_inversion m v]
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat]
      rcases le_or_gt m D with hmD | hmD
      · have hsub : Finset.range (m + 1) ⊆ Finset.range (D + 1) :=
          Finset.range_mono (Nat.succ_le_succ hmD)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · intro j _ hjm
          have hgt : m < j := by
            rw [Finset.mem_range] at hjm; omega
          simp [Nat.choose_eq_zero_of_lt hgt]
      · have hsub : Finset.range (D + 1) ⊆ Finset.range (m + 1) :=
          Finset.range_mono (Nat.succ_le_succ (le_of_lt hmD))
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        · intro j _ hjD
          have hge : D + 1 ≤ j := by
            rw [Finset.mem_range] at hjD; omega
          simp [hv j hge]

end ExoticCP2
