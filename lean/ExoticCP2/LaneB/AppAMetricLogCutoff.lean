-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem log_radial_hasDerivAt (r₁ L r : ℝ) (hr₁ : 0 < r₁) (hL : L ≠ 0) (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => Real.log (x / r₁) / L) (1 / (L * r)) r := by
  have h1 : HasDerivAt (fun x : ℝ => x / r₁) (1 / r₁) r :=
    (hasDerivAt_id r).div_const r₁
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x / r₁)) ((1 / r₁) / (r / r₁)) r :=
    h1.log (ne_of_gt (div_pos hr hr₁))
  have h3 : HasDerivAt (fun x : ℝ => Real.log (x / r₁) / L) (((1 / r₁) / (r / r₁)) / L) r :=
    h2.div_const L
  have heq : ((1 / r₁) / (r / r₁)) / L = 1 / (L * r) := by
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
    field_simp [hr_ne, hr₁_ne, hL]
  rwa [heq] at h3

/-- **C08 (Appendix A.1 Step 1, Proposition 5.1 — Log-Radial Cutoff Derivative & Curvature Perturbation Bounds):**
1. For `0 < ε`, `1 < L`, `r₁ = ε * exp(-L)`, and any `C^2` cutoff `η : ℝ → ℝ` with `|η'| ≤ C₀`,
   `|η''| ≤ C₀`, setting `χ(r) = η(log(r / r₁) / L)`:
   - Endpoint matching `χ(r₁) = η(0)` and `χ(ε) = η(1)`.
   - Exact first and second derivatives on `0 < r`:
     `deriv χ r = deriv η (log(r/r₁)/L) / (L * r)` and
     `deriv (deriv χ) r = (deriv (deriv η) (log(r/r₁)/L) / L - deriv η (log(r/r₁)/L)) / (L * r^2)`.
   - Pointwise bounds `|deriv χ r| ≤ C₀ / (L * r)` and `|deriv (deriv χ) r| ≤ 2 * C₀ / (L * r^2)`.
2. For any curvature-perturbation constants `C_R ≥ 0`, `C_W ≥ 0`, there exist `ε > 0` and `L > 1`
   such that `24 - C_R * (ε + 1/L) ≥ 20` and `(1/3) * (24 - C_R * (ε + 1/L)) - 2 * C_W * (ε + 1/L) ≥ 6`. -/
theorem c08_log_radial_cutoff_derivative_bounds :
    (∀ (ε L C₀ : ℝ) (η : ℝ → ℝ),
      0 < ε → 1 < L → 0 ≤ C₀ →
      ContDiff ℝ 2 η →
      (∀ u : ℝ, |deriv η u| ≤ C₀) →
      (∀ u : ℝ, |deriv (deriv η) u| ≤ C₀) →
      let r₁ : ℝ := ε * Real.exp (-L)
      let χ : ℝ → ℝ := fun r => η (Real.log (r / r₁) / L)
      χ r₁ = η 0 ∧
      χ ε = η 1 ∧
      ∀ r : ℝ, 0 < r →
        deriv χ r = deriv η (Real.log (r / r₁) / L) / (L * r) ∧
        deriv (deriv χ) r =
          (deriv (deriv η) (Real.log (r / r₁) / L) / L - deriv η (Real.log (r / r₁) / L)) /
            (L * r ^ 2) ∧
        |deriv χ r| ≤ C₀ / (L * r) ∧
        |deriv (deriv χ) r| ≤ 2 * C₀ / (L * r ^ 2)) ∧
    (∀ C_R C_W : ℝ, 0 ≤ C_R → 0 ≤ C_W →
      ∃ ε L : ℝ, 0 < ε ∧ 1 < L ∧
        20 ≤ 24 - C_R * (ε + 1 / L) ∧
        6 ≤ (1 / 3 : ℝ) * (24 - C_R * (ε + 1 / L)) - 2 * C_W * (ε + 1 / L)) := by
  constructor
  · intro ε L C₀ η hε hL hC₀ hη hη1 hη2
    dsimp only
    set r₁ : ℝ := ε * Real.exp (-L)
    set χ : ℝ → ℝ := fun r => η (Real.log (r / r₁) / L)
    have hr₁_pos : 0 < r₁ := by positivity
    have hL_pos : 0 < L := by linarith
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁_pos
    have hη_diff : Differentiable ℝ η := hη.differentiable (by norm_num)
    have hdη_c1 : ContDiff ℝ 1 (deriv η) := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) η from hη)).2.2
    have hdη_diff : Differentiable ℝ (deriv η) := hdη_c1.differentiable (by norm_num)
    have hderiv1 : ∀ r : ℝ, 0 < r →
        deriv χ r = deriv η (Real.log (r / r₁) / L) / (L * r) := by
      intro r hr
      have hg := log_radial_hasDerivAt r₁ L r hr₁_pos hL_ne hr
      have hcomp : HasDerivAt χ (deriv η (Real.log (r / r₁) / L) * (1 / (L * r))) r :=
        (hη_diff (Real.log (r / r₁) / L)).hasDerivAt.comp r hg
      rw [hcomp.deriv, mul_one_div]
    refine ⟨?_, ?_, ?_⟩
    · simp only [div_self hr₁_ne, Real.log_one, zero_div]
    · have hratio : ε / r₁ = Real.exp L := by
        simp only [r₁, Real.exp_neg]
        field_simp [hε_ne, ne_of_gt (Real.exp_pos L)]
      simp only [hratio, Real.log_exp, div_self hL_ne]
    · intro r hr
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hLr_pos : 0 < L * r := mul_pos hL_pos hr
      have hLr_ne : L * r ≠ 0 := ne_of_gt hLr_pos
      have hd1 := hderiv1 r hr
      have hd2 : deriv (deriv χ) r =
          (deriv (deriv η) (Real.log (r / r₁) / L) / L - deriv η (Real.log (r / r₁) / L)) /
            (L * r ^ 2) := by
        have heq : deriv χ =ᶠ[nhds r] fun x => deriv η (Real.log (x / r₁) / L) / (L * x) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun x hx => hderiv1 x hx
        rw [heq.deriv_eq]
        have hg := log_radial_hasDerivAt r₁ L r hr₁_pos hL_ne hr
        have hnum : HasDerivAt (fun x => deriv η (Real.log (x / r₁) / L))
            (deriv (deriv η) (Real.log (r / r₁) / L) * (1 / (L * r))) r := by
          have hc := HasDerivAt.comp r (hdη_diff (Real.log (r / r₁) / L)).hasDerivAt hg
          exact hc
        have hden : HasDerivAt (fun x => L * x) L r := by
          simpa using (hasDerivAt_id r).const_mul L
        have hq := hnum.div hden hLr_ne
        change deriv ((fun x => deriv η (Real.log (x / r₁) / L)) / fun x => L * x) r = _
        rw [hq.deriv]
        field_simp [hL_ne, hr_ne]
      refine ⟨hd1, hd2, ?_, ?_⟩
      · rw [hd1, abs_div, abs_of_pos hLr_pos]
        exact div_le_div_of_nonneg_right (hη1 _) (le_of_lt hLr_pos)
      · rw [hd2, abs_div, abs_of_pos (by positivity : 0 < L * r ^ 2)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have htri :
            |deriv (deriv η) (Real.log (r / r₁) / L) / L - deriv η (Real.log (r / r₁) / L)| ≤
              |deriv (deriv η) (Real.log (r / r₁) / L) / L| + |deriv η (Real.log (r / r₁) / L)| :=
          abs_sub _ _
        have hdiv : |deriv (deriv η) (Real.log (r / r₁) / L) / L| ≤ C₀ := by
          rw [abs_div, abs_of_pos hL_pos]
          calc |deriv (deriv η) (Real.log (r / r₁) / L)| / L
              ≤ C₀ / L := div_le_div_of_nonneg_right (hη2 _) (le_of_lt hL_pos)
            _ ≤ C₀ / 1 := div_le_div_of_nonneg_left hC₀ (by norm_num) (le_of_lt hL)
            _ = C₀ := div_one C₀
        linarith [hη1 (Real.log (r / r₁) / L)]
  · intro C_R C_W hCR hCW
    refine ⟨1 / (C_R + 3 * C_W + 1), C_R + 3 * C_W + 2, ?_, ?_, ?_, ?_⟩
    · positivity
    · linarith
    · have hsum : 1 / (C_R + 3 * C_W + 1) + 1 / (C_R + 3 * C_W + 2) ≤ 2 / (C_R + 3 * C_W + 1) := by
        have h1 : 1 / (C_R + 3 * C_W + 2) ≤ 1 / (C_R + 3 * C_W + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 1 / (C_R + 3 * C_W + 1) + 1 / (C_R + 3 * C_W + 1) = 2 / (C_R + 3 * C_W + 1) := by ring
        linarith
      have hprod : C_R * (2 / (C_R + 3 * C_W + 1)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < C_R + 3 * C_W + 1)]
        linarith
      nlinarith
    · have hsum : 1 / (C_R + 3 * C_W + 1) + 1 / (C_R + 3 * C_W + 2) ≤ 2 / (C_R + 3 * C_W + 1) := by
        have h1 : 1 / (C_R + 3 * C_W + 2) ≤ 1 / (C_R + 3 * C_W + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        have h2 : 1 / (C_R + 3 * C_W + 1) + 1 / (C_R + 3 * C_W + 1) = 2 / (C_R + 3 * C_W + 1) := by ring
        linarith
      have hprod : (C_R / 3 + 2 * C_W) * (2 / (C_R + 3 * C_W + 1)) ≤ 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity : 0 < C_R + 3 * C_W + 1)]
        linarith
      have hnn : 0 ≤ C_R / 3 + 2 * C_W := by positivity
      nlinarith

end ExoticCP2
