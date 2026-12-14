-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Explicit Non-Circular Geometric & Gauge-Theoretic Interfaces (`ExoticCP2.Core.Interfaces`)

Separates the unformalized infinite-dimensional gauge-theoretic / differential-topological inputs
from the pure-Mathlib core theorems:
- `MetricSolutionData`: raw integrated Lichnerowicz, Chern–Weil, curvature-moment, square-expansion,
  and pointwise moment-inequality data of an ordinary (`B = 0`) solution at `q ≤ t_k` (from which
  the completed six-term identity and `L^2` curvature floor are derived in `c07`).
- `NonSpinGaugeBridge`: finite-diagram real realization of `(E1)–(E4)` from `[OAI-D, OAI-E]` +
  Sections 2–5, and solution existence / Yamabe realization for `m ∉ Eset`.
- `SmoothFamilyBridge`: topological homeomorphism (Freedman/Brown), signature orientation-rigidity,
  connected-sum shift invariance, `H_g` circle-surgery cancellation (`Lemma 6.6` / `[AP26, Prop. 4]`),
  ADH Yamabe surgery bounds (`Lemma 6.7` / `[Pet98, ADH13]`), standard PSC at `m = 0`, and (`n = 1`
  only) standard `kℂℙ^2` Yamabe lower bound (`[Oba71, GL98, Kob87]`) and Seiberg–Witten inputs.

All structures are proved non-vacuous in `ExoticCP2.LaneB.NonVacuity` (`c12`).
-/

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

/-- Real-valued realization of a finite subset of the `(E1)–(E4)` constraints (from one finite
connected-sum diagram in `[OAI-D, OAI-E]` + Sections 2–5). -/
def FiniteRealConsistent (v1 : ℚ) (L : ℕ) (Eset : Set ℕ)
    (diffeoRel : ℕ → ℕ → Prop) (signs : ℕ → ℕ → ℤ) : Prop :=
  ∀ (S_E : Finset ℕ) (S_D : Finset (ℕ × ℕ)) (Rmax : ℕ),
    (∀ m ∈ S_E, m ∈ Eset) →
    (∀ p ∈ S_D, p.1 < p.2 ∧ diffeoRel p.1 p.2) →
    ∃ v : ℕ → ℝ,
      v 0 = 0 ∧
      v 1 = (v1 : ℝ) ∧
      (∀ m ∈ S_E, v m = 0) ∧
      (∀ p ∈ S_D, v p.1 = (signs p.1 p.2 : ℝ) * v p.2) ∧
      (∀ r : ℕ, 5 * L + 4 ≤ r → r ≤ Rmax →
        ∑ j ∈ Finset.range (r + 1),
          ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) * v j = 0)

/-- Raw integrated Lichnerowicz, Chern–Weil, curvature-moment, and square-expansion energy data
of an ordinary (`B = 0`) triple-twist solution on a Riemannian metric `g` at charge `q ≤ t_k`
(Theorem 6.4, equations before completing the square). The completed six-term identity and
`L^2` curvature lower bound are derived from these fields in `c07`. -/
structure MetricSolutionData (k : ℕ) where
  q : Charge
  q_le : q ≤ tK k
  intRnegSq : ℝ
  intRnegW : ℝ
  intRplusW : ℝ
  intWSq : ℝ
  intGradSq : ℝ
  intFplusSq : ℝ
  intFminusSq : ℝ
  intMuSq : ℝ
  intSquareTerm : ℝ
  intRnegSq_nonneg : 0 ≤ intRnegSq
  intRplusW_nonneg : 0 ≤ intRplusW
  intGradSq_nonneg : 0 ≤ intGradSq
  intFminusSq_nonneg : 0 ≤ intFminusSq
  intSquareTerm_nonneg : 0 ≤ intSquareTerm
  /-- Integrated Lichnerowicz identity `‖∇_A ψ‖_2^2 + 4 ‖F^+‖_2^2 = (1/4) ∫ R^- w - (1/4) ∫ R^+ w`. -/
  lichnerowicz :
    intGradSq + 4 * intFplusSq = (1 / 4 : ℝ) * intRnegW - (1 / 4 : ℝ) * intRplusW
  /-- Summed Chern–Weil identity `‖F^+‖_2^2 - ‖F^-‖_2^2 = -4 π^2 ∑_i q_i`. -/
  chern_weil :
    intFplusSq - intFminusSq = -4 * Real.pi ^ 2 * (q.coordSum : ℝ)
  /-- Curvature equation `F_A^+ = μ(ψ)` in `L^2`. -/
  moment_eq : intFplusSq = intMuSq
  /-- Integrated sharp moment inequality `∫ |μ(ψ)|^2 ≥ (1/24) ∫ |ψ|^4` (`[OAI-D, Thm. 3.1]`). -/
  moment_ineq : intWSq / 24 ≤ intMuSq
  /-- Integrated expansion of `∫ (w - (3/2) s)^2`. -/
  square_expand :
    intSquareTerm = intWSq - 3 * intRnegW + (9 / 4 : ℝ) * intRnegSq

/-- Explicit gauge-theoretic interface for fixed `(k, n)` (`k ∈ {1, 2, 3}`, `Odd n`), recording
the exact finite-diagram Airy monopole inputs from `[OAI-D, OAI-E]` and Sections 2–5. -/
structure NonSpinGaugeBridge (k n : ℕ) where
  etaCP2 : ℤ
  etaBn : ℤ
  nuE : ℤ
  s1 : ℤ
  L : ℕ
  etaCP2_abs : |etaCP2| = 6
  etaBn_odd : Odd etaBn
  nuE_not_div3 : ¬ (3 ∣ nuE)
  s1_pm_one : s1 = 1 ∨ s1 = -1
  Eset : Set ℕ
  Eset_pos : ∀ m ∈ Eset, 1 ≤ m
  diffeoPos : ℕ → ℕ → Prop
  signs : ℕ → ℕ → ℤ
  signs_pm_one : ∀ m m', signs m m' = 1 ∨ signs m m' = -1
  diffeo_symm : ∀ m m' : ℕ, diffeoPos m m' → diffeoPos m' m
  diffeo_shift : ∀ m m' r : ℕ, diffeoPos m m' → diffeoPos (m + r) (m' + r)
  finite_diagram_real :
    FiniteRealConsistent ((s1 * etaCP2 ^ k * etaBn * nuE : ℤ) : ℚ) L Eset diffeoPos signs
  Metric : ℕ → Type
  rNegL2 : ∀ m, Metric m → ℝ
  rNegL2_nonneg : ∀ m g, 0 ≤ rNegL2 m g
  yamabeInv : ℕ → ℝ
  admitsPSC : ℕ → Prop
  psc_iff_yamabe_pos : ∀ m, admitsPSC m ↔ 0 < yamabeInv m
  solution_outside_Eset :
    ∀ m : ℕ, 1 ≤ m → m ∉ Eset → ∀ g : Metric m,
      ∃ sol : MetricSolutionData k, rNegL2 m g = Real.sqrt sol.intRnegSq
  yamabe_le_neg_rNegL2 :
    ∀ m : ℕ, ∀ c : ℝ, 0 < c → (∀ g : Metric m, c ≤ rNegL2 m g) → yamabeInv m ≤ -c

/-- Explicit smooth-topology & surgery interface extending `NonSpinGaugeBridge k n` to unoriented
diffeomorphism, homeomorphism, standard PSC (`m = 0`), (`n = 1` only) standard `kℂℙ^2` Yamabe
lower bound & Seiberg–Witten inputs, and connected sums with `H_g`. -/
structure SmoothFamilyBridge (k n : ℕ) (B : NonSpinGaugeBridge k n) where
  diffeoUnoriented : ℕ → ℕ → ℕ → Prop
  homeomorphicToBase : ℕ → ℕ → Prop
  all_homeomorphic : ∀ g m : ℕ, homeomorphicToBase g m
  unoriented_implies_pos_at_g0 :
    ∀ m m' : ℕ, diffeoUnoriented 0 m m' → B.diffeoPos m m'
  hg_cancel :
    ∀ g m m' : ℕ, diffeoUnoriented g m m' → diffeoUnoriented 0 m m'
  yamabeHg : ℕ → ℕ → ℝ
  admitsPSCHg : ℕ → ℕ → Prop
  yamabeHg_zero : ∀ m : ℕ, yamabeHg 0 m = B.yamabeInv m
  pscHg_iff : ∀ g m : ℕ, admitsPSCHg g m ↔ 0 < yamabeHg g m
  /-- Standard `C_k # B_n # H_g` (`m = 0`) admits positive scalar curvature (`[GL80, Rei24]`). -/
  standardPSC : ∀ g : ℕ, admitsPSCHg g 0
  lambda40 : ℝ
  lambda41 : ℝ
  lambda40_pos : 0 < lambda40
  lambda41_pos : 0 < lambda41
  adh_step_up : ∀ g m : ℕ, min (yamabeHg g m) lambda40 ≤ yamabeHg (g + 1) m
  adh_step_down : ∀ g m : ℕ, min (yamabeHg (g + 1) m) lambda41 ≤ yamabeHg g m
  /-- Sourced strictly for `C_k` (`n = 1`, `[Oba71, GL98, Kob87]`). -/
  standardYamabe_ge : n = 1 → 12 * Real.sqrt 2 * Real.pi ≤ B.yamabeInv 0
  swVanishesChamberIndep : ℕ → Prop
  swVanishesSmallPert : ℕ → Prop
  /-- Sourced for `X_{k, m}` (`n = 1`, `k ∈ {2, 3}`, connected-sum SW vanishing). -/
  sw_vanishes_k23 : n = 1 → 2 ≤ k → ∀ m : ℕ, swVanishesChamberIndep m
  /-- Sourced for `X_{1, m}` (`n = 1`, `k = 1`, small-perturbation chamber SW vanishing). -/
  sw_vanishes_k1 : n = 1 → k = 1 → ∀ m : ℕ, swVanishesSmallPert m

end ExoticCP2
