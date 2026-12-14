-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
public import ExoticCP2.Core.Interfaces
public import Mathlib.Data.Set.Card
import ExoticCP2.LaneA.Sec6FiniteDiff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private inductive SysIdx (L : ℕ) (Eset : Set ℕ) (diffeoRel : ℕ → ℕ → Prop)
  | e0 : SysIdx L Eset diffeoRel
  | e1 : SysIdx L Eset diffeoRel
  | e2 (m : ℕ) (hm : m ∈ Eset) : SysIdx L Eset diffeoRel
  | e3 (m m' : ℕ) (hlt : m < m') (hd : diffeoRel m m') : SysIdx L Eset diffeoRel
  | e4 (r : ℕ) (hr : 5 * L + 4 ≤ r) : SysIdx L Eset diffeoRel

private noncomputable def sysLHS {L : ℕ} {Eset : Set ℕ} {diffeoRel : ℕ → ℕ → Prop}
    (signs : ℕ → ℕ → ℤ) : SysIdx L Eset diffeoRel → (ℕ →₀ ℚ)
  | .e0 => Finsupp.single 0 1
  | .e1 => Finsupp.single 1 1
  | .e2 m _ => Finsupp.single m 1
  | .e3 m m' _ _ => Finsupp.single m 1 - Finsupp.single m' (signs m m' : ℚ)
  | .e4 r _ => ∑ j ∈ Finset.range (r + 1),
      Finsupp.single j (((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ))

private def sysRHS {L : ℕ} {Eset : Set ℕ} {diffeoRel : ℕ → ℕ → Prop}
    (v1 : ℚ) : SysIdx L Eset diffeoRel → ℚ
  | .e0 => 0
  | .e1 => v1
  | .e2 _ _ => 0
  | .e3 _ _ _ _ => 0
  | .e4 _ _ => 0

private theorem rational_extension_seq (v1 : ℚ) (L : ℕ) (Eset : Set ℕ)
    (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ)
    (hfin : FiniteRealConsistent v1 L Eset diffeoRel signs) :
    ∃ v : ℕ → ℚ, SatisfiesLinearSystem v1 L Eset diffeoRel signs v := by
  classical
  let I := SysIdx L Eset diffeoRel
  let lhs : I → (ℕ →₀ ℚ) := sysLHS signs
  let rhs : I → ℚ := sysRHS v1
  let T : (I →₀ ℚ) →ₗ[ℚ] (ℕ →₀ ℚ) := Finsupp.linearCombination ℚ lhs
  let R : (I →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ rhs
  have hker : LinearMap.ker T ≤ LinearMap.ker R := by
    intro f hf
    rw [LinearMap.mem_ker] at hf ⊢
    -- Collect finitely many constraints occurring in f.support
    let S_E : Finset ℕ := f.support.biUnion fun i =>
      match i with
      | .e2 m _ => {m}
      | _ => ∅
    let S_D : Finset (ℕ × ℕ) := f.support.biUnion fun i =>
      match i with
      | .e3 m m' _ _ => {(m, m')}
      | _ => ∅
    let Rmax : ℕ := f.support.sup fun i =>
      match i with
      | .e4 r _ => r
      | _ => 0
    have hSE : ∀ m ∈ S_E, m ∈ Eset := by
      intro m hm
      rw [Finset.mem_biUnion] at hm
      obtain ⟨i, _, hi⟩ := hm
      cases i <;> simp_all
    have hSD : ∀ p ∈ S_D, p.1 < p.2 ∧ diffeoRel p.1 p.2 := by
      intro p hp
      rw [Finset.mem_biUnion] at hp
      obtain ⟨i, _, hi⟩ := hp
      cases i <;> simp_all
    obtain ⟨vR, hv0, hv1, hvE, hvD, hv4⟩ := hfin S_E S_D Rmax hSE hSD
    let evalR : (ℕ →₀ ℚ) → ℝ := fun w => w.sum fun n q => (q : ℝ) * vR n
    have hevalR_add : ∀ w₁ w₂, evalR (w₁ + w₂) = evalR w₁ + evalR w₂ := by
      intro w₁ w₂
      dsimp only [evalR]
      rw [Finsupp.sum_add_index']
      · intro _; simp
      · intro _ _ _; push_cast; ring
    have hevalR_sub : ∀ w₁ w₂, evalR (w₁ - w₂) = evalR w₁ - evalR w₂ := by
      intro w₁ w₂
      have h1 := hevalR_add (w₁ - w₂) w₂
      rw [sub_add_cancel] at h1
      linarith
    have hevalR_smul : ∀ (c : ℚ) (w : ℕ →₀ ℚ), evalR (c • w) = (c : ℝ) * evalR w := by
      intro c w
      dsimp only [evalR]
      rw [Finsupp.sum_smul_index' (by intro _; simp)]
      simp only [Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [smul_eq_mul, Rat.cast_mul]; ring
    have hevalR_single : ∀ (n : ℕ) (q : ℚ), evalR (Finsupp.single n q) = (q : ℝ) * vR n := by
      intro n q
      dsimp only [evalR]
      rw [Finsupp.sum_single_index (by simp)]
    have hevalR_finset_sum : ∀ {α : Type} (s : Finset α) (g : α → (ℕ →₀ ℚ)),
        evalR (∑ a ∈ s, g a) = ∑ a ∈ s, evalR (g a) := by
      intro α s g
      induction s using Finset.cons_induction with
      | empty => simp [evalR, Finsupp.sum_zero_index]
      | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, hevalR_add, ihs]
    have heval_i : ∀ i ∈ f.support, evalR (lhs i) = (rhs i : ℝ) := by
      intro i hi
      cases i with
      | e0 => simp [lhs, sysLHS, rhs, sysRHS, hevalR_single, hv0]
      | e1 => simp [lhs, sysLHS, rhs, sysRHS, hevalR_single, hv1]
      | e2 m hm =>
        have hmS : m ∈ S_E := Finset.mem_biUnion.mpr ⟨.e2 m hm, hi, Finset.mem_singleton_self m⟩
        simp [lhs, sysLHS, rhs, sysRHS, hevalR_single, hvE m hmS]
      | e3 m m' hlt hd =>
        have hpS : (m, m') ∈ S_D :=
          Finset.mem_biUnion.mpr ⟨.e3 m m' hlt hd, hi, Finset.mem_singleton_self (m, m')⟩
        simp only [lhs, sysLHS, rhs, sysRHS, hevalR_sub, hevalR_single, Rat.cast_one, one_mul,
          Rat.cast_intCast, Rat.cast_zero]
        linarith [hvD (m, m') hpS]
      | e4 r hr =>
        have hrM : r ≤ Rmax := Finset.le_sup (f := fun j : I => match j with | .e4 r _ => r | _ => 0) hi
        simp only [lhs, sysLHS, rhs, sysRHS, Rat.cast_zero]
        rw [hevalR_finset_sum]
        simp_rw [hevalR_single]
        have hcast : ∀ j : ℕ, ((((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ) : ℚ) : ℝ) * vR j =
            ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) * vR j := by
          intro j; push_cast; rfl
        simp_rw [hcast]
        exact hv4 r hr hrM
    have hsum0 : evalR (T f) = 0 := by rw [hf]; simp [evalR]
    have hsumR : evalR (T f) = ((R f : ℚ) : ℝ) := by
      simp only [T, R, Finsupp.linearCombination_apply, Finsupp.sum]
      rw [hevalR_finset_sum]
      simp only [Rat.cast_sum, Rat.cast_mul, smul_eq_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hevalR_smul, heval_i i hi]
    have hRreal : ((R f : ℚ) : ℝ) = 0 := by linarith
    exact Rat.cast_injective (α := ℝ) (by simpa using hRreal)
  -- Descend R to range T and extend to all of (ℕ →₀ ℚ) via a direct-sum complement
  let Rq : ((I →₀ ℚ) ⧸ LinearMap.ker T) →ₗ[ℚ] ℚ := Submodule.liftQ (LinearMap.ker T) R hker
  let Rran : LinearMap.range T →ₗ[ℚ] ℚ := Rq.comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨W, hW⟩ := exists_isCompl (LinearMap.range T)
  let proj : (ℕ →₀ ℚ) →ₗ[ℚ] LinearMap.range T := Submodule.projectionOnto (LinearMap.range T) W hW
  let lam : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := Rran.comp proj
  have hlam : ∀ i : I, lam (lhs i) = rhs i := by
    intro i
    have hmem : lhs i ∈ LinearMap.range T := ⟨Finsupp.single i 1, by simp [T]⟩
    have hproj : proj (lhs i) = ⟨lhs i, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨lhs i, hmem⟩
    have hT1 : T (Finsupp.single i 1) = lhs i := by simp [T]
    have hsymm : T.quotKerEquivRange.symm ⟨lhs i, hmem⟩ = Submodule.Quotient.mk (Finsupp.single i 1) := by
      apply T.quotKerEquivRange.injective
      rw [LinearEquiv.apply_symm_apply]
      ext
      simp [LinearMap.quotKerEquivRange_apply_mk, hT1]
    change Rq (T.quotKerEquivRange.symm (proj (lhs i))) = rhs i
    rw [hproj, hsymm]
    change R (Finsupp.single i 1) = rhs i
    simp [R]
  let v : ℕ → ℚ := fun m => lam (Finsupp.single m 1)
  have hlam_eval : ∀ w : ℕ →₀ ℚ, lam w = w.sum fun n q => q * v n := by
    intro w
    conv_lhs => rw [← Finsupp.sum_single w]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show Finsupp.single n (w n) = (w n) • Finsupp.single n 1 by simp, map_smul, smul_eq_mul]
  refine ⟨v, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := hlam .e0; simpa [lhs, sysLHS, rhs, sysRHS, v] using h
  · have h := hlam .e1; simpa [lhs, sysLHS, rhs, sysRHS, v] using h
  · intro m hm
    have h := hlam (.e2 m hm); simpa [lhs, sysLHS, rhs, sysRHS, v] using h
  · intro m m' hlt hd
    have h := hlam (.e3 m m' hlt hd)
    simp only [lhs, sysLHS, rhs, sysRHS, map_sub] at h
    have hsm : lam (Finsupp.single m' (signs m m' : ℚ)) = (signs m m' : ℚ) * v m' := by
      rw [show Finsupp.single m' (signs m m' : ℚ) = (signs m m' : ℚ) • Finsupp.single m' 1 by simp,
        map_smul, smul_eq_mul]
    rw [hsm] at h
    linarith
  · intro r hr
    rw [c05_connected_sum_m1_uniqueness_and_high_differences.2.2.1 v r 0]
    simp only [zero_add]
    have h := hlam (.e4 r hr)
    simp only [lhs, sysLHS, rhs, sysRHS, map_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show Finsupp.single j (((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ)) =
      (((-1 : ℚ) ^ (r - j)) * (Nat.choose r j : ℚ)) • Finsupp.single j 1 by simp,
      map_smul, smul_eq_mul]

private theorem poly_eval_eq_zero_of_nat_roots (Q : Polynomial ℚ) (a d : ℕ) (hd : 0 < d)
    (hroots : ∀ r : ℕ, Q.eval ((a + r * d : ℕ) : ℚ) = 0) : Q = 0 := by
  by_contra hne
  have hsub : Set.range (fun r : ℕ => ((a + r * d : ℕ) : ℚ)) ⊆ (Q.roots.toFinset : Set ℚ) := by
    rintro x ⟨r, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hroots r
  have hinj : Function.Injective (fun r : ℕ => ((a + r * d : ℕ) : ℚ)) := by
    intro r₁ r₂ h
    have hN : a + r₁ * d = a + r₂ * d := Nat.cast_injective h
    have hmul : r₁ * d = r₂ * d := by omega
    exact Nat.eq_of_mul_eq_mul_right hd hmul
  have hinf : (Set.range (fun r : ℕ => ((a + r * d : ℕ) : ℚ))).Infinite :=
    Set.infinite_range_of_injective hinj
  exact hinf ((Q.roots.toFinset.finite_toSet).subset hsub)

private theorem poly_fwdDiff_eq_eval (P : Polynomial ℚ) (m : ℕ) :
    fwdDiff (fun n => P.eval (n : ℚ)) 1 m =
      (P.comp (Polynomial.X + 1) - P).eval (m : ℚ) := by
  simp [fwdDiff, Polynomial.eval_comp]

private theorem poly_shift_sub_natDegree_lt (P : Polynomial ℚ) (hpos : 0 < P.natDegree) :
    (P.comp (Polynomial.X + 1) - P).natDegree < P.natDegree := by
  have hX1 : (Polynomial.X + (1 : Polynomial ℚ)) = Polynomial.X + Polynomial.C (1 : ℚ) := by simp
  have hdeg1 : (Polynomial.X + (1 : Polynomial ℚ)).natDegree = 1 := by
    rw [hX1, Polynomial.natDegree_X_add_C]
  have hlc1 : (Polynomial.X + (1 : Polynomial ℚ)).leadingCoeff = 1 := by
    rw [hX1, Polynomial.leadingCoeff_X_add_C]
  have hcomp_deg : (P.comp (Polynomial.X + 1)).natDegree = P.natDegree := by
    rw [Polynomial.natDegree_comp, hdeg1, mul_one]
  have hcomp_lc : (P.comp (Polynomial.X + 1)).leadingCoeff = P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_comp (by rw [hdeg1]; norm_num), hlc1, one_pow, mul_one]
  have hPne : P ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hpos; omega
  have hlt_deg : (P.comp (Polynomial.X + 1) - P).degree < (P.natDegree : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro k hk
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have h1 : (P.comp (Polynomial.X + 1)).coeff P.natDegree = (P.comp (Polynomial.X + 1)).leadingCoeff := by
        rw [← hcomp_deg]; rfl
      rw [h1, hcomp_lc, Polynomial.coeff_natDegree, sub_self]
    · have h1 : (P.comp (Polynomial.X + 1)).coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have h2 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hgt
      rw [h1, h2, sub_self]
  by_cases hsub0 : P.comp (Polynomial.X + 1) - P = 0
  · rw [hsub0, Polynomial.natDegree_zero]; exact hpos
  · exact (Polynomial.natDegree_lt_iff_degree_lt hsub0).mpr hlt_deg

private theorem poly_fwdDiff_vanish_of_natDegree_lt :
    ∀ (r : ℕ) (P : Polynomial ℚ), P.natDegree < r →
      ∀ m : ℕ, fwdDiff (fun n => P.eval (n : ℚ)) r m = 0 := by
  intro r
  induction r with
  | zero => intro P h; omega
  | succ r ih =>
    intro P hP m
    have hshift : ∀ k : ℕ, fwdDiff (fun n => P.eval (n : ℚ)) (r + 1) k =
        fwdDiff (fun n => (P.comp (Polynomial.X + 1) - P).eval (n : ℚ)) r k := by
      have hgen : ∀ (s : ℕ) (f : ℕ → ℚ) (k : ℕ),
          fwdDiff f (s + 1) k = fwdDiff (fun n => f (n + 1) - f n) s k := by
        intro s
        induction s with
        | zero => intro f k; rfl
        | succ s ihs =>
          intro f k
          rw [fwdDiff, ihs, ihs, ← fwdDiff]
      intro k
      rw [hgen r (fun n => P.eval (n : ℚ)) k]
      congr 1; funext n; simp [Polynomial.eval_comp]
    rw [hshift m]
    rcases eq_or_lt_of_le (Nat.zero_le P.natDegree) with h0 | hpos
    · have hconst : P.comp (Polynomial.X + 1) - P = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0.symm]
        simp
      rw [hconst]
      have hzero : ∀ s k, fwdDiff (fun _ => (0 : ℚ)) s k = 0 := by
        intro s; induction s with
        | zero => intro k; rfl
        | succ s ihs => intro k; simp [fwdDiff, ihs]
      simpa using hzero r m
    · have hlt : (P.comp (Polynomial.X + 1) - P).natDegree < r := by
        have := poly_shift_sub_natDegree_lt P hpos
        omega
      exact ih (P.comp (Polynomial.X + 1) - P) hlt m

/-- **C06 (Section 6.1, Theorem 6.3 Algebraic Core — Simultaneous Rational Extension, `P^2` Periodicity Contradiction, and Canonical Exceptional Set):**
1. **Simultaneous Rational Extension:** If `FiniteRealConsistent v1 L Eset diffeoRel signs` holds
   (every finite subsystem of `(E1)–(E4)` has a real solution), then there exists a rational
   polynomial `P : Polynomial ℚ` with `P.natDegree ≤ 5 * L + 3` satisfying `IsAdmissiblePoly`.
2. **Orientation-Sign Squaring & Periodicity Contradiction:** If `P : Polynomial ℚ` satisfies
   `P.eval 0 = 0`, `P.eval 1 ≠ 0`, and for some `m < m'` we have
   `∀ r : ℕ, (P.eval ((m + r : ℕ) : ℚ)) ^ 2 = (P.eval ((m' + r : ℕ) : ℚ)) ^ 2`, then `False`.
3. **Canonical Exceptional Set `Z_{k, n} = Eset`:** Whenever `v1 ≠ 0`, `∀ m ∈ Eset, 1 ≤ m`,
   `diffeoRel` is shift-invariant (`diffeoRel m m' → diffeoRel (m + r) (m' + r)`),
   `signs m m' ∈ {±1}`, and `FiniteRealConsistent v1 L Eset diffeoRel signs` holds:
   - `∀ m m', m < m' → ¬ diffeoRel m m'`,
   - `Eset` is finite with `1 ∉ Eset` and `Eset.ncard ≤ 5 * L + 2`,
   - `canonicalExceptionalSet v1 L Eset diffeoRel signs = Eset` (independent of `L` and of `P`). -/
theorem c06_rational_extension_periodicity_and_exceptional_set :
    (∀ (v1 : ℚ) (L : ℕ) (Eset : Set ℕ) (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ),
      FiniteRealConsistent v1 L Eset diffeoRel signs →
      ∃ P : Polynomial ℚ,
        P.natDegree ≤ 5 * L + 3 ∧
        IsAdmissiblePoly v1 L Eset diffeoRel signs P) ∧
    (∀ (P : Polynomial ℚ) (m m' : ℕ),
      P.eval 0 = 0 → P.eval 1 ≠ 0 → m < m' →
      (∀ r : ℕ, (P.eval ((m + r : ℕ) : ℚ)) ^ 2 = (P.eval ((m' + r : ℕ) : ℚ)) ^ 2) →
      False) ∧
    (∀ (v1 : ℚ) (L : ℕ) (Eset : Set ℕ) (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ),
      v1 ≠ 0 →
      (∀ m ∈ Eset, 1 ≤ m) →
      (∀ m m' r : ℕ, diffeoRel m m' → diffeoRel (m + r) (m' + r)) →
      (∀ m m' : ℕ, signs m m' = 1 ∨ signs m m' = -1) →
      FiniteRealConsistent v1 L Eset diffeoRel signs →
      (∀ m m' : ℕ, m < m' → ¬ diffeoRel m m') ∧
      Eset.Finite ∧
      1 ∉ Eset ∧
      Eset.ncard ≤ 5 * L + 2 ∧
      canonicalExceptionalSet v1 L Eset diffeoRel signs = Eset) := by
  have hpart1 : ∀ (v1 : ℚ) (L : ℕ) (Eset : Set ℕ) (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ),
      FiniteRealConsistent v1 L Eset diffeoRel signs →
      ∃ P : Polynomial ℚ,
        P.natDegree ≤ 5 * L + 3 ∧
        IsAdmissiblePoly v1 L Eset diffeoRel signs P := by
    intro v1 L Eset diffeoRel signs hfin
    obtain ⟨v, hv⟩ := rational_extension_seq v1 L Eset diffeoRel signs hfin
    obtain ⟨P, hdeg, heval⟩ :=
      c05_connected_sum_m1_uniqueness_and_high_differences.2.2.2 (5 * L + 3) v hv.2.2.2
    refine ⟨P, hdeg, ?_⟩
    unfold IsAdmissiblePoly
    have hfun : (fun m : ℕ => P.eval (m : ℚ)) = v := funext heval
    rw [hfun]
    exact hv
  have hpart2 : ∀ (P : Polynomial ℚ) (m m' : ℕ),
      P.eval 0 = 0 → P.eval 1 ≠ 0 → m < m' →
      (∀ r : ℕ, (P.eval ((m + r : ℕ) : ℚ)) ^ 2 = (P.eval ((m' + r : ℕ) : ℚ)) ^ 2) →
      False := by
    intro P m m' h0 h1 hlt hper
    let d : ℕ := m' - m
    have hd : 0 < d := by omega
    let Q : Polynomial ℚ := P ^ 2
    let R : Polynomial ℚ := Q.comp (Polynomial.X + Polynomial.C (d : ℚ)) - Q
    have hR0 : R = 0 := by
      refine poly_eval_eq_zero_of_nat_roots R m 1 (by decide) fun r => ?_
      simp only [R, Q, mul_one, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_pow]
      have hcast : ((m + r : ℕ) : ℚ) + (d : ℚ) = ((m' + r : ℕ) : ℚ) := by
        have : m + r + d = m' + r := by omega
        exact_mod_cast this
      rw [hcast, hper r, sub_self]
    have hQper : ∀ x : ℚ, Q.eval (x + (d : ℚ)) = Q.eval x := by
      intro x
      have := congrArg (Polynomial.eval x) hR0
      simp only [R, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at this
      linarith
    have hQzero_k : ∀ k : ℕ, Q.eval ((0 + k * d : ℕ) : ℚ) = 0 := by
      intro k
      induction k with
      | zero => simp [Q, h0]
      | succ k ih =>
        have hstep : ((0 + (k + 1) * d : ℕ) : ℚ) = ((0 + k * d : ℕ) : ℚ) + (d : ℚ) := by
          push_cast; ring
        rw [hstep, hQper, ih]
    have hQ0 : Q = 0 := poly_eval_eq_zero_of_nat_roots Q 0 d hd hQzero_k
    have hQ1 : Q.eval 1 = 0 := by rw [hQ0]; simp
    simp only [Q, Polynomial.eval_pow, sq_eq_zero_iff] at hQ1
    exact h1 hQ1
  refine ⟨hpart1, hpart2, ?_⟩
  intro v1 L Eset diffeoRel signs hv1 hEpos hshift hsigns hfin
  obtain ⟨P₀, hdeg0, hadm0⟩ := hpart1 v1 L Eset diffeoRel signs hfin
  have hP0_0 : P₀.eval 0 = 0 := by simpa using hadm0.1.1
  have hP0_1 : P₀.eval 1 = v1 := by simpa using hadm0.1.2
  have hP0_ne : P₀ ≠ 0 := by
    intro h0; rw [h0, Polynomial.eval_zero] at hP0_1; exact hv1 hP0_1.symm
  have hno_diffeo : ∀ m m' : ℕ, m < m' → ¬ diffeoRel m m' := by
    intro m m' hlt hd
    refine hpart2 P₀ m m' hP0_0 (by rw [hP0_1]; exact hv1) hlt fun r => ?_
    have hd' : diffeoRel (m + r) (m' + r) := hshift m m' r hd
    have heq := hadm0.2.2.1 (m + r) (m' + r) (by omega) hd'
    rcases hsigns (m + r) (m' + r) with hs | hs
    · rw [hs] at heq
      simp only [Int.cast_one, one_mul] at heq
      rw [heq]
    · rw [hs] at heq
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at heq
      rw [heq]; ring
  have hE_roots : (Nat.cast '' Eset : Set ℚ) ⊆ (P₀.roots.toFinset : Set ℚ) := by
    rintro x ⟨m, hm, rfl⟩
    simp [Polynomial.mem_roots hP0_ne, hadm0.2.1 m hm]
  have hE_fin : Eset.Finite :=
    ((P₀.roots.toFinset.finite_toSet).subset hE_roots).of_finite_image (Nat.cast_injective.injOn)
  have h1_not : 1 ∉ Eset := by
    intro h1
    have h := hadm0.2.1 1 h1
    simp only [Nat.cast_one] at h
    rw [hP0_1] at h
    exact hv1 h
  have h0_not : 0 ∉ Eset := by
    intro h0; have := hEpos 0 h0; omega
  have hE_card : Eset.ncard ≤ 5 * L + 2 := by
    let F : Finset ℕ := hE_fin.toFinset
    have hF_sub : (insert (0 : ℕ) F).image (Nat.cast : ℕ → ℚ) ⊆ P₀.roots.toFinset := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0_ne]
      rcases Finset.mem_insert.mp hm with rfl | hmF
      · simpa using hP0_0
      · exact hadm0.2.1 m (hE_fin.mem_toFinset.mp hmF)
    have hcard_le : (insert (0 : ℕ) F).card ≤ P₀.roots.card := by
      calc (insert (0 : ℕ) F).card
          = ((insert (0 : ℕ) F).image (Nat.cast : ℕ → ℚ)).card :=
            (Finset.card_image_of_injective _ Nat.cast_injective).symm
        _ ≤ P₀.roots.toFinset.card := Finset.card_le_card hF_sub
        _ ≤ P₀.roots.card := Multiset.toFinset_card_le _
    have h0_notF : 0 ∉ F := by simpa [F] using h0_not
    rw [Finset.card_insert_of_notMem h0_notF] at hcard_le
    have hroots_deg : P₀.roots.card ≤ P₀.natDegree := Polynomial.card_roots' P₀
    have hncard : Eset.ncard = F.card := by
      rw [Set.ncard_eq_toFinset_card Eset hE_fin]
    omega
  have hZ_eq : canonicalExceptionalSet v1 L Eset diffeoRel signs = Eset := by
    ext m
    constructor
    · intro ⟨hm1, hmZ⟩
      classical
      let F : Finset ℕ := hE_fin.toFinset
      let Pmin : Polynomial ℚ :=
        Polynomial.C v1 * Polynomial.X *
          ∏ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ)))
      have hdeg_prod :
          (∏ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ)))).natDegree ≤
            F.card := by
        have h1 : (∏ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ)))).natDegree ≤
            ∑ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ))).natDegree :=
          Polynomial.natDegree_prod_le F (fun j => Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ)))
        have h2 : (∑ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ))).natDegree) ≤
            ∑ _j ∈ F, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := Polynomial.natDegree_mul_le (p := Polynomial.C ((1 - (j : ℚ))⁻¹))
            (q := Polynomial.X - Polynomial.C (j : ℚ))
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X_sub_C] at hj
          exact hj
        simpa using le_trans h1 h2
      have hdeg_Pmin : Pmin.natDegree ≤ 5 * L + 3 := by
        have h1 : Pmin.natDegree ≤ (Polynomial.C v1 * Polynomial.X).natDegree +
            (∏ j ∈ F, (Polynomial.C ((1 - (j : ℚ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℚ)))).natDegree :=
          Polynomial.natDegree_mul_le
        have h2 : (Polynomial.C v1 * Polynomial.X).natDegree ≤ 1 := by
          have h := Polynomial.natDegree_mul_le (p := Polynomial.C v1) (q := (Polynomial.X : Polynomial ℚ))
          simp only [Polynomial.natDegree_C, zero_add, Polynomial.natDegree_X] at h
          exact h
        have hFcard : F.card ≤ 5 * L + 2 := by
          rwa [← Set.ncard_eq_toFinset_card Eset hE_fin]
        omega
      have hPmin_adm : IsAdmissiblePoly v1 L Eset diffeoRel signs Pmin := by
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · simp [Pmin]
        · simp only [Pmin, Nat.cast_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            Polynomial.eval_prod, Polynomial.eval_sub, mul_one]
          have hprod1 : ∏ j ∈ F, ((1 - (j : ℚ))⁻¹ * (1 - (j : ℚ))) = 1 := by
            refine Finset.prod_eq_one fun j hj => ?_
            have hj1 : j ≠ 1 := fun h => h1_not (h ▸ hE_fin.mem_toFinset.mp hj)
            have hne : (1 : ℚ) - (j : ℚ) ≠ 0 := by
              intro h
              have : (j : ℚ) = 1 := by linarith
              exact hj1 (by exact_mod_cast this)
            exact inv_mul_cancel₀ hne
          rw [hprod1, mul_one]
        · intro k hk
          have hkF : k ∈ F := hE_fin.mem_toFinset.mpr hk
          simp only [Pmin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_prod]
          have hprod0 : (∏ x ∈ F, (1 - (x : ℚ))⁻¹ * (Polynomial.X - Polynomial.C (x : ℚ)).eval (k : ℚ)) = 0 :=
            Finset.prod_eq_zero hkF (by simp)
          rw [hprod0, mul_zero]
        · intro a b hab hd
          exact (hno_diffeo a b hab hd).elim
        · intro r hr
          exact poly_fwdDiff_vanish_of_natDegree_lt r Pmin (by omega) 0
      have hPm0 : Pmin.eval (m : ℚ) = 0 := hmZ Pmin hPmin_adm
      simp only [Pmin, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub] at hPm0
      have hm_ne : (m : ℚ) ≠ 0 := by
        have : m ≠ 0 := by omega
        exact_mod_cast this
      rcases mul_eq_zero.mp hPm0 with hleft | hprod0
      · rcases mul_eq_zero.mp hleft with h | h
        · exact (hv1 h).elim
        · exact (hm_ne h).elim
      · obtain ⟨j, hjF, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
        have hj1 : j ≠ 1 := fun h => h1_not (h ▸ hE_fin.mem_toFinset.mp hjF)
        have hinv_ne : ((1 : ℚ) - (j : ℚ))⁻¹ ≠ 0 := inv_ne_zero fun h => by
          have : (j : ℚ) = 1 := by linarith
          exact hj1 (by exact_mod_cast this)
        rcases mul_eq_zero.mp hj0 with h | h
        · exact (hinv_ne h).elim
        · have hmj : (m : ℚ) = (j : ℚ) := by linarith
          have hmjN : m = j := by exact_mod_cast hmj
          rw [hmjN]
          exact hE_fin.mem_toFinset.mp hjF
    · intro hmE
      exact ⟨hEpos m hmE, fun P hP => hP.2.1 m hmE⟩
  exact ⟨hno_diffeo, hE_fin, h1_not, hE_card, hZ_eq⟩

end ExoticCP2
