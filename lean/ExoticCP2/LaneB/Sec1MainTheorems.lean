-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
public import ExoticCP2.Core.Interfaces
public import Mathlib.Data.Set.Card
import ExoticCP2.LaneA.Sec6PolySystem
import ExoticCP2.LaneB.Sec6YamabeBound
import ExoticCP2.LaneB.Sec6YamabeSurgery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

/-- **C11 (Section 1, Theorems 1.1–1.4 — Conditional Headline Synthesis under `NonSpinGaugeBridge` & `SmoothFamilyBridge`):**
For every `k ∈ {1, 2, 3}`, odd `n ≥ 1`, and any `B : NonSpinGaugeBridge k n` with
`S : SmoothFamilyBridge k n B`:
1. **Theorem 1.3 (`thm:bn`):** There exists an admissible polynomial `P : Polynomial ℚ`
   (`IsAdmissiblePoly v1 B.L B.Eset B.diffeoPos B.signs P`, `P.natDegree ≤ 5 * B.L + 3`) with
   `P(0) = 0`, `|P(1)| = 6^k * |B.etaBn| * |B.nuE| > 0`, and `P(m)^2` invariant under `B.diffeoPos`;
   the canonical exceptional set `Z := canonicalExceptionalSet ...` equals `B.Eset`, is finite,
   satisfies `1 ∉ Z` and `Z.ncard ≤ 5 * B.L + 2`.
2. **Theorems 1.1 & 1.3–1.4 (Unmarked All-Pairs Nondiffeomorphism & Standard PSC for all `g ≥ 0`):**
   For every `g : ℕ`, standard `m = 0` admits PSC (`S.admitsPSCHg g 0`), `S.homeomorphicToBase g m`
   holds for all `m`, and `¬ S.diffeoUnoriented g m m'` for all `0 ≤ m < m'`.
3. **Theorems 1.1, 1.3 & 1.4 (Explicit Negative Yamabe Bound & No PSC for all `g ≥ 0`):**
   For every `m ≥ 1` outside `Z` (including `m = 1`), every `g : ℕ`, and every `metric : B.Metric m`:
   `4 * π * √(8 - 2k) ≤ B.rNegL2 m metric`,
   `S.yamabeHg g m = B.yamabeInv m ≤ -4 * π * √(8 - 2k) < 0`, and `¬ S.admitsPSCHg g m`.
4. **Theorem 1.2 (`thm:rosenberg`, guarded strictly by `n = 1`):** For `n = 1` and `m ≥ 1` outside
   `Z`, strict Yamabe jump `22 * π < S.yamabeHg 0 0 - S.yamabeHg 0 m` (`S.yamabeHg 0 m < 0 < S.yamabeHg 0 0`),
   plus the supplied Seiberg–Witten input predicates (`S.swVanishesChamberIndep m` for `k ∈ {2, 3}`
   and `S.swVanishesSmallPert m` for `k = 1`). -/
theorem c11_headline_exotic_cp2_rosenberg_and_hg :
    ∀ (k n : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (hn : Odd n)
      (B : NonSpinGaugeBridge k n) (S : SmoothFamilyBridge k n B),
      let v1 : ℚ := ((B.s1 * B.etaCP2 ^ k * B.etaBn * B.nuE : ℤ) : ℚ)
      let Z : Set ℕ := canonicalExceptionalSet v1 B.L B.Eset B.diffeoPos B.signs
      (∃ P : Polynomial ℚ,
        IsAdmissiblePoly v1 B.L B.Eset B.diffeoPos B.signs P ∧
        P.natDegree ≤ 5 * B.L + 3 ∧
        P.eval 0 = 0 ∧
        |P.eval 1| = ((6 ^ k * |B.etaBn| * |B.nuE| : ℤ) : ℚ) ∧
        0 < |P.eval 1| ∧
        (∀ m m' : ℕ, B.diffeoPos m m' → (P.eval (m : ℚ)) ^ 2 = (P.eval (m' : ℚ)) ^ 2)) ∧
      (Z = B.Eset ∧ Z.Finite ∧ 1 ∉ Z ∧ Z.ncard ≤ 5 * B.L + 2) ∧
      (∀ (g m m' : ℕ), m < m' → ¬ S.diffeoUnoriented g m m') ∧
      (∀ (g m : ℕ), S.homeomorphicToBase g m) ∧
      (∀ g : ℕ, S.admitsPSCHg g 0) ∧
      (∀ (m : ℕ), 1 ≤ m → m ∉ Z →
        (∀ metric : B.Metric m, 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) ≤ B.rNegL2 m metric) ∧
        (∀ g : ℕ,
          S.yamabeHg g m = B.yamabeInv m ∧
          S.yamabeHg g m ≤ -4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) ∧
          S.yamabeHg g m < 0 ∧
          ¬ S.admitsPSCHg g m) ∧
        (n = 1 →
          22 * Real.pi < S.yamabeHg 0 0 - S.yamabeHg 0 m ∧
          (2 ≤ k → S.swVanishesChamberIndep m) ∧
          (k = 1 → S.swVanishesSmallPert m))) := by
  intro k n hk1 hk3 _hn B S
  dsimp only
  set v1 : ℚ := ((B.s1 * B.etaCP2 ^ k * B.etaBn * B.nuE : ℤ) : ℚ)
  set Z : Set ℕ := canonicalExceptionalSet v1 B.L B.Eset B.diffeoPos B.signs
  have hs1_abs : |B.s1| = 1 := by
    rcases B.s1_pm_one with h | h <;> simp [h]
  have hetaBn_ne : B.etaBn ≠ 0 := by
    intro h0
    rcases B.etaBn_odd with ⟨m, hm⟩
    omega
  have hnuE_ne : B.nuE ≠ 0 := by
    intro h0
    apply B.nuE_not_div3
    rw [h0]
    exact dvd_zero 3
  have hv1_abs_int : |B.s1 * B.etaCP2 ^ k * B.etaBn * B.nuE| =
      6 ^ k * |B.etaBn| * |B.nuE| := by
    rw [abs_mul, abs_mul, abs_mul, hs1_abs, one_mul, abs_pow, B.etaCP2_abs]
  have hv1_abs_pos : (0 : ℚ) < ((6 ^ k * |B.etaBn| * |B.nuE| : ℤ) : ℚ) := by
    have h1 : (0 : ℤ) < 6 ^ k := by positivity
    have h2 : (0 : ℤ) < |B.etaBn| := abs_pos.mpr hetaBn_ne
    have h3 : (0 : ℤ) < |B.nuE| := abs_pos.mpr hnuE_ne
    have hprod : (0 : ℤ) < 6 ^ k * |B.etaBn| * |B.nuE| := mul_pos (mul_pos h1 h2) h3
    exact_mod_cast hprod
  have hv1_abs : |v1| = ((6 ^ k * |B.etaBn| * |B.nuE| : ℤ) : ℚ) := by
    simp only [v1]
    rw [← Int.cast_abs, hv1_abs_int]
  have hv1_ne : v1 ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hv1_abs
    linarith
  have hc06 := c06_rational_extension_periodicity_and_exceptional_set
  obtain ⟨P, hP_deg, hP_adm⟩ := hc06.1 v1 B.L B.Eset B.diffeoPos B.signs B.finite_diagram_real
  obtain ⟨hno_pos, hE_fin, h1_notE, hE_card, hZ_eq⟩ :=
    hc06.2.2 v1 B.L B.Eset B.diffeoPos B.signs hv1_ne B.Eset_pos B.diffeo_shift B.signs_pm_one
      B.finite_diagram_real
  have hP0 : P.eval 0 = 0 := by
    simpa using hP_adm.1.1
  have hP1 : P.eval 1 = v1 := by
    simpa using hP_adm.1.2
  have hZ_eq' : Z = B.Eset := hZ_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨P, hP_adm, hP_deg, hP0, ?_, ?_, ?_⟩
    · rw [hP1, hv1_abs]
    · rw [hP1, hv1_abs]; exact hv1_abs_pos
    · intro m m' hd
      rcases lt_trichotomy m m' with hlt | rfl | hgt
      · exact False.elim (hno_pos m m' hlt hd)
      · rfl
      · exact False.elim (hno_pos m' m hgt (B.diffeo_symm m m' hd))
  · refine ⟨hZ_eq', ?_, ?_, ?_⟩
    · rwa [hZ_eq']
    · rwa [hZ_eq']
    · rwa [hZ_eq']
  · intro g m m' hlt hd
    exact hno_pos m m' hlt (S.unoriented_implies_pos_at_g0 m m' (S.hg_cancel g m m' hd))
  · exact S.all_homeomorphic
  · exact S.standardPSC
  · intro m hm1 hmZ
    have hmE : m ∉ B.Eset := by rwa [← hZ_eq']
    have hc07 := c07_yamabe_square_completion_and_curvature_bounds
    have hc10 := c10_yamabe_surgery_invariance_and_k4_boundary
    have hc_pos : 0 < 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) := by
      have hk_pos : 0 < 8 - 2 * (k : ℝ) := by
        have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
        linarith
      have hpi : 0 < Real.pi := Real.pi_pos
      positivity
    have hrNeg : ∀ metric : B.Metric m,
        4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) ≤ B.rNegL2 m metric := by
      intro metric
      obtain ⟨sol, hsol⟩ := B.solution_outside_Eset m hm1 hmE metric
      rw [hsol]
      exact (hc07.2.1 k sol hk1 hk3).2.2.1
    have hyam_le : B.yamabeInv m ≤ -(4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ))) :=
      B.yamabe_le_neg_rNegL2 m (4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ))) hc_pos hrNeg
    have hyam_neg : B.yamabeInv m < 0 := by linarith
    have hyamHg : ∀ g : ℕ, S.yamabeHg g m = B.yamabeInv m := by
      intro g
      have h0 : S.yamabeHg 0 m = B.yamabeInv m := S.yamabeHg_zero m
      have hind := hc10.1 (fun g' => S.yamabeHg g' m) S.lambda40 S.lambda41
        S.lambda40_pos S.lambda41_pos (by linarith)
        (fun g' => S.adh_step_up g' m) (fun g' => S.adh_step_down g' m) g
      rw [hind, h0]
    refine ⟨hrNeg, ?_, ?_⟩
    · intro g
      refine ⟨hyamHg g, ?_, ?_, ?_⟩
      · rw [hyamHg g]; linarith
      · rw [hyamHg g]; exact hyam_neg
      · rw [S.pscHg_iff, hyamHg g]; linarith
    · intro hn1
      refine ⟨?_, fun hk2 => S.sw_vanishes_k23 hn1 hk2 m, fun hk1' => S.sw_vanishes_k1 hn1 hk1' m⟩
      have hstd : 12 * Real.sqrt 2 * Real.pi ≤ S.yamabeHg 0 0 := by
        rw [S.yamabeHg_zero 0]
        exact S.standardYamabe_ge hn1
      have hgap := hc07.2.2.2 k hk1 hk3
      have hm0 : S.yamabeHg 0 m ≤ -4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) := by
        rw [hyamHg 0]; linarith
      linarith

end ExoticCP2
