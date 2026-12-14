-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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

private theorem round_cap_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.log (Real.sqrt 2 * Real.cosh s)) (-Real.tanh t) t := by
  have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
  have hprod_ne : Real.sqrt 2 * Real.cosh t ≠ 0 := ne_of_gt (mul_pos hrt_pos hcosh_pos)
  have h1 : HasDerivAt (fun s : ℝ => Real.sqrt 2 * Real.cosh s) (Real.sqrt 2 * Real.sinh t) t :=
    (Real.hasDerivAt_cosh t).const_mul (Real.sqrt 2)
  have h2 : HasDerivAt (fun s : ℝ => Real.log (Real.sqrt 2 * Real.cosh s))
      ((Real.sqrt 2 * Real.sinh t) / (Real.sqrt 2 * Real.cosh t)) t :=
    h1.log hprod_ne
  have h3 := h2.neg
  have heq : -((Real.sqrt 2 * Real.sinh t) / (Real.sqrt 2 * Real.cosh t)) = -Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hrt_pos
    have hcosh_ne : Real.cosh t ≠ 0 := ne_of_gt hcosh_pos
    field_simp [hrt_ne, hcosh_ne]
  rwa [heq] at h3

private theorem neg_tanh_hasDerivAt (t : ℝ) :
    HasDerivAt (fun s : ℝ => -Real.tanh s) (-((Real.cosh t)⁻¹ ^ 2)) t := by
  have hcosh_ne : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
  have h1 : HasDerivAt (fun s : ℝ => -(Real.sinh s / Real.cosh s))
      (-((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2)) t :=
    ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hcosh_ne).neg
  have heq_fn : (fun s : ℝ => -(Real.sinh s / Real.cosh s)) = (fun s : ℝ => -Real.tanh s) := by
    funext s; rw [Real.tanh_eq_sinh_div_cosh]
  have heq_val :
      -((Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t) / Real.cosh t ^ 2) =
        -((Real.cosh t)⁻¹ ^ 2) := by
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      linarith [sq (Real.cosh t), sq (Real.sinh t)]
    rw [hnum, one_div, inv_pow]
  rw [heq_fn, heq_val] at h1
  exact h1

/-- **C09 (Appendix A.1 Step 2, Proposition 5.1 — Conformal Cylinder Scalar Curvature ODE & PSC Grafting):**
1. For any `C^2` function `v : ℝ → ℝ` with `u(t) = exp(v(t))`,
   `deriv (deriv u) t = (deriv (deriv v) t + (deriv v t)^2) * u t` and
   `u t ^ (-3 : ℤ) * (-6 * deriv (deriv u) t + 6 * u t) = 6 * u t ^ (-2 : ℤ) * (1 - deriv (deriv v) t - (deriv v t)^2)`.
2. Round `S^4` cap profile `v₀(t) = -log(√2 * cosh t)`:
   `deriv v₀ t = -Real.tanh t`, `deriv (deriv v₀) t = -(Real.cosh t)⁻¹ ^ 2`, and
   `6 * (Real.exp (v₀ t)) ^ (-2 : ℤ) * (1 - deriv (deriv v₀) t - (deriv v₀ t)^2) = 24`.
3. Phase-1 ramp inequality: for `t₀ < 0`, `α = -Real.tanh (t₀ - 1)`, `δ₁ = 1 - α^2`, we have
   `0 < α ∧ α < 1 ∧ 0 < δ₁`; and whenever `0 ≤ φ ≤ α` and `φ' ≤ δ₁ / 2`,
   `φ' + φ^2 ≤ 1 - δ₁ / 2` and `3 * δ₁ * exp(-2 v) ≤ 6 * exp(-2 v) * (1 - φ' - φ^2)`.
4. Phase-2 tail inequality: whenever `|v'| ≤ 1/3` and `|v''| ≤ 1/3`,
   `v'' + v'^2 ≤ 4/9` and `(10/3) * exp(-2 v) ≤ 6 * exp(-2 v) * (1 - v'' - v'^2)`. -/
theorem c09_conformal_cylinder_ode_and_psc_grafting :
    (∀ (v : ℝ → ℝ), ContDiff ℝ 2 v → ∀ t : ℝ,
      let u : ℝ → ℝ := fun s => Real.exp (v s)
      deriv (deriv u) t = (deriv (deriv v) t + (deriv v t) ^ 2) * u t ∧
      (u t) ^ (-3 : ℤ) * (-6 * deriv (deriv u) t + 6 * u t) =
        6 * (u t) ^ (-2 : ℤ) * (1 - deriv (deriv v) t - (deriv v t) ^ 2)) ∧
    (∀ t : ℝ,
      let v₀ : ℝ → ℝ := fun s => -Real.log (Real.sqrt 2 * Real.cosh s)
      deriv v₀ t = -Real.tanh t ∧
      deriv (deriv v₀) t = -((Real.cosh t)⁻¹ ^ 2) ∧
      6 * (Real.exp (v₀ t)) ^ (-2 : ℤ) *
        (1 - deriv (deriv v₀) t - (deriv v₀ t) ^ 2) = 24) ∧
    (∀ t₀ : ℝ, t₀ < 0 →
      let α : ℝ := -Real.tanh (t₀ - 1)
      let δ₁ : ℝ := 1 - α ^ 2
      0 < α ∧ α < 1 ∧ 0 < δ₁ ∧
      ∀ (φ φ' v : ℝ), 0 ≤ φ → φ ≤ α → φ' ≤ δ₁ / 2 →
        φ' + φ ^ 2 ≤ 1 - δ₁ / 2 ∧
        3 * δ₁ * Real.exp (-2 * v) ≤ 6 * Real.exp (-2 * v) * (1 - φ' - φ ^ 2)) ∧
    (∀ v' v'' v : ℝ, |v'| ≤ 1 / 3 → |v''| ≤ 1 / 3 →
      v'' + v' ^ 2 ≤ 4 / 9 ∧
      (10 / 3 : ℝ) * Real.exp (-2 * v) ≤ 6 * Real.exp (-2 * v) * (1 - v'' - v' ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv t
    dsimp only
    set u : ℝ → ℝ := fun s => Real.exp (v s)
    have hv_diff : Differentiable ℝ v := hv.differentiable (by norm_num)
    have hdv_diff : Differentiable ℝ (deriv v) :=
      ((contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : ℕ) + 1) v from hv)).2.2).differentiable (by norm_num)
    have hu_hasDeriv : ∀ s : ℝ, HasDerivAt u (deriv v s * u s) s := by
      intro s
      have hc := (hv_diff s).hasDerivAt.exp
      rw [mul_comm] at hc
      exact hc
    have hdu_eq : deriv u = fun s => deriv v s * u s := by
      funext s; exact (hu_hasDeriv s).deriv
    have hdu2 : deriv (deriv u) t = (deriv (deriv v) t + (deriv v t) ^ 2) * u t := by
      rw [hdu_eq]
      have hmul : HasDerivAt (fun s => deriv v s * u s)
          (deriv (deriv v) t * u t + deriv v t * (deriv v t * u t)) t :=
        (hdv_diff t).hasDerivAt.mul (hu_hasDeriv t)
      rw [hmul.deriv]; ring
    refine ⟨hdu2, ?_⟩
    rw [hdu2]
    have hu_ne : u t ≠ 0 := ne_of_gt (Real.exp_pos (v t))
    rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, show (-2 : ℤ) = -(2 : ℕ) by rfl,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    field_simp [hu_ne]
    ring
  · intro t
    dsimp only
    set v₀ : ℝ → ℝ := fun s => -Real.log (Real.sqrt 2 * Real.cosh s)
    have hd1_all : deriv v₀ = fun s => -Real.tanh s := by
      funext s; exact (round_cap_hasDerivAt s).deriv
    have hd1 : deriv v₀ t = -Real.tanh t := congrFun hd1_all t
    have hd2 : deriv (deriv v₀) t = -((Real.cosh t)⁻¹ ^ 2) := by
      rw [hd1_all]; exact (neg_tanh_hasDerivAt t).deriv
    refine ⟨hd1, hd2, ?_⟩
    rw [hd1, hd2, Real.tanh_eq_sinh_div_cosh]
    have hcosh_pos : 0 < Real.cosh t := Real.cosh_pos t
    have hcosh_ne : Real.cosh t ≠ 0 := ne_of_gt hcosh_pos
    have hrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hexp : Real.exp (v₀ t) = (Real.sqrt 2 * Real.cosh t)⁻¹ := by
      simp only [v₀, Real.exp_neg, Real.exp_log (mul_pos hrt_pos hcosh_pos)]
    rw [hexp, show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, inv_pow, inv_inv,
      mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    field_simp [hcosh_ne]
    linear_combination 12 * hcs
  · intro t₀ ht₀
    dsimp only
    set x : ℝ := t₀ - 1
    have hx_neg : x < 0 := by linarith
    have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
    have hsinh_neg : Real.sinh x < 0 := by
      rw [Real.sinh_eq]
      have h1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx_neg
      have h2 : 1 < Real.exp (-x) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    have hcs : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hneg_sinh_lt : -Real.sinh x < Real.cosh x := by
      nlinarith [hcosh_pos, hsinh_neg, hcs]
    set α : ℝ := -Real.tanh x
    have hα_eq : α = (-Real.sinh x) / Real.cosh x := by
      simp only [α, Real.tanh_eq_sinh_div_cosh, neg_div]
    have hα_pos : 0 < α := by rw [hα_eq]; exact div_pos (by linarith) hcosh_pos
    have hα_lt : α < 1 := by rw [hα_eq, div_lt_one hcosh_pos]; exact hneg_sinh_lt
    have hδ_pos : 0 < 1 - α ^ 2 := by nlinarith
    refine ⟨hα_pos, hα_lt, hδ_pos, ?_⟩
    intro φ φ' v hφ0 hφα hφ'
    have hφ2 : φ ^ 2 ≤ α ^ 2 := by nlinarith
    have h1 : φ' + φ ^ 2 ≤ 1 - (1 - α ^ 2) / 2 := by linarith
    refine ⟨h1, ?_⟩
    have hexp_pos : 0 < Real.exp (-2 * v) := Real.exp_pos _
    nlinarith
  · intro v' v'' v hv' hv''
    have hv'b := abs_le.mp hv'
    have hv''b := abs_le.mp hv''
    have h1 : v'' + v' ^ 2 ≤ 4 / 9 := by nlinarith [hv'b.1, hv'b.2, hv''b.2]
    refine ⟨h1, ?_⟩
    have hexp_pos : 0 < Real.exp (-2 * v) := Real.exp_pos _
    nlinarith

end ExoticCP2
