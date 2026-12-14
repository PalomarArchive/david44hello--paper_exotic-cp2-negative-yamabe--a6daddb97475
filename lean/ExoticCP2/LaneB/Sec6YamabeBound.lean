-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.Interfaces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem coordSum_tK_sub (k : ℕ) (q : Charge) :
    ((tK k - q).coordSum : ℝ) = (3 * (k : ℝ) / 4 - 3) - (q.coordSum : ℝ) := by
  simp only [tK, betaK, qStar, Charge.coordSum, Charge.add_qA, Charge.add_qB, Charge.add_qC,
    Charge.add_qD, Charge.sub_qA, Charge.sub_qB, Charge.sub_qC, Charge.sub_qD]
  push_cast
  ring

private theorem coordSum_tK_sub_nonneg (k : ℕ) (q : Charge) (hq : q ≤ tK k) :
    0 ≤ ((tK k - q).coordSum : ℝ) := by
  have hle : q.qA ≤ (tK k).qA ∧ q.qB ≤ (tK k).qB ∧ q.qC ≤ (tK k).qC ∧ q.qD ≤ (tK k).qD := hq
  have hq_nn : (0 : ℚ) ≤ (tK k - q).coordSum := by
    simp only [Charge.coordSum, Charge.sub_qA, Charge.sub_qB, Charge.sub_qC, Charge.sub_qD]
    linarith
  exact_mod_cast hq_nn

/-- **C07 (Section 6.2, Theorem 6.4 — Yamabe Square Completion, Derived Six-Term Identity, and Explicit Curvature Bounds):**
1. Pointwise square-completion identity `w^2 / 24 - (1/8) s w = (1/24)(w - 3s/2)^2 - (3/32) s^2`.
2. Derived six-term identity & curvature lower bound on raw `MetricSolutionData k` energy inputs
   (`1 ≤ k ≤ 3`): derives the completed six-term identity from `lichnerowicz`, `chern_weil`,
   `moment_eq`, and `square_expand`, then uses `moment_ineq` and `q ≤ t_k` to deduce
   `16 * (8 - 2*k) * π^2 ≤ sol.intRnegSq` and `4 * π * √(8 - 2*k) ≤ √sol.intRnegSq` with
   `0 < 4 * π * √(8 - 2*k)`.
3. Explicit numerical evaluations for `k = 1, 2, 3, 4`:
   `4√6 π`, `8 π`, `4√2 π`, and `0` at `k = 4`.
4. Strict Yamabe gap between standard `kℂℙ^2` (`≥ 12 √2 π`) and exotic `X_{k, m}` (`≤ -4 π √(8 - 2k)`):
   for every `k ∈ {1, 2, 3}`, `22 * π < 12 * √2 * π - (-4 * π * √(8 - 2*k))`. -/
theorem c07_yamabe_square_completion_and_curvature_bounds :
    (∀ w s : ℝ,
      w ^ 2 / 24 - (1 / 8 : ℝ) * s * w =
        (1 / 24 : ℝ) * (w - (3 / 2 : ℝ) * s) ^ 2 - (3 / 32 : ℝ) * s ^ 2) ∧
    (∀ (k : ℕ) (sol : MetricSolutionData k),
      1 ≤ k → k ≤ 3 →
      ((3 / 32 : ℝ) * sol.intRnegSq - 3 * (4 - (k : ℝ)) * Real.pi ^ 2 =
        4 * Real.pi ^ 2 * ((tK k - sol.q).coordSum : ℝ) +
        sol.intFminusSq + (1 / 2 : ℝ) * sol.intGradSq + (1 / 8 : ℝ) * sol.intRplusW +
        (1 / 24 : ℝ) * sol.intSquareTerm + (sol.intMuSq - sol.intWSq / 24)) ∧
      16 * (8 - 2 * (k : ℝ)) * Real.pi ^ 2 ≤ sol.intRnegSq ∧
      4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) ≤ Real.sqrt sol.intRnegSq ∧
      0 < 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ))) ∧
    (4 * Real.pi * Real.sqrt (8 - 2 * (1 : ℝ)) = 4 * Real.sqrt 6 * Real.pi ∧
      4 * Real.pi * Real.sqrt (8 - 2 * (2 : ℝ)) = 8 * Real.pi ∧
      4 * Real.pi * Real.sqrt (8 - 2 * (3 : ℝ)) = 4 * Real.sqrt 2 * Real.pi ∧
      4 * Real.pi * Real.sqrt (8 - 2 * (4 : ℝ)) = 0) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      22 * Real.pi < 12 * Real.sqrt 2 * Real.pi - (-4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w s; ring
  · intro k sol hk1 hk3
    have htk := coordSum_tK_sub k sol.q
    have hδ := coordSum_tK_sub_nonneg k sol.q sol.q_le
    have hsix :
        (3 / 32 : ℝ) * sol.intRnegSq - 3 * (4 - (k : ℝ)) * Real.pi ^ 2 =
          4 * Real.pi ^ 2 * ((tK k - sol.q).coordSum : ℝ) +
          sol.intFminusSq + (1 / 2 : ℝ) * sol.intGradSq + (1 / 8 : ℝ) * sol.intRplusW +
          (1 / 24 : ℝ) * sol.intSquareTerm + (sol.intMuSq - sol.intWSq / 24) := by
      linear_combination -(1 / 2 : ℝ) * sol.lichnerowicz + sol.chern_weil + sol.moment_eq -
        (1 / 24 : ℝ) * sol.square_expand - 4 * Real.pi ^ 2 * htk
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq_nn : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
    have hterm1 : 0 ≤ 4 * Real.pi ^ 2 * ((tK k - sol.q).coordSum : ℝ) := by positivity
    have hterm2 : 0 ≤ sol.intFminusSq := sol.intFminusSq_nonneg
    have hterm3 : 0 ≤ (1 / 2 : ℝ) * sol.intGradSq := by linarith [sol.intGradSq_nonneg]
    have hterm4 : 0 ≤ (1 / 8 : ℝ) * sol.intRplusW := by linarith [sol.intRplusW_nonneg]
    have hterm5 : 0 ≤ (1 / 24 : ℝ) * sol.intSquareTerm := by linarith [sol.intSquareTerm_nonneg]
    have hterm6 : 0 ≤ sol.intMuSq - sol.intWSq / 24 := by linarith [sol.moment_ineq]
    have hrhs_nn : 0 ≤ (3 / 32 : ℝ) * sol.intRnegSq - 3 * (4 - (k : ℝ)) * Real.pi ^ 2 := by
      linarith
    have hsq_bound : 16 * (8 - 2 * (k : ℝ)) * Real.pi ^ 2 ≤ sol.intRnegSq := by
      linarith
    have hk_pos : 0 < 8 - 2 * (k : ℝ) := by
      have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
      linarith
    have hsqrt_le : 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) ≤ Real.sqrt sol.intRnegSq := by
      have h1 : 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) =
          Real.sqrt (16 * (8 - 2 * (k : ℝ)) * Real.pi ^ 2) := by
        rw [show 16 * (8 - 2 * (k : ℝ)) * Real.pi ^ 2 = (4 * Real.pi) ^ 2 * (8 - 2 * (k : ℝ)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      rw [h1]
      exact Real.sqrt_le_sqrt hsq_bound
    have hpos : 0 < 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)) := by positivity
    exact ⟨hsix, hsq_bound, hsqrt_le, hpos⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · norm_num; ring
    · rw [show (8 - 2 * (2 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
    · norm_num; ring
    · norm_num
  · intro k _hk1 hk3
    have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    have hge2 : (2 : ℝ) ≤ 8 - 2 * (k : ℝ) := by linarith
    have hsqrt_ge : Real.sqrt 2 ≤ Real.sqrt (8 - 2 * (k : ℝ)) := Real.sqrt_le_sqrt hge2
    have h22_lt : (22 : ℝ) < 16 * Real.sqrt 2 := by
      have hsq : (22 : ℝ) ^ 2 < (16 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    nlinarith

end ExoticCP2
