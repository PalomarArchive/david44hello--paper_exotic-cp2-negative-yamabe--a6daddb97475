-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import ExoticCP2.Core.PolynomialSystem
public import ExoticCP2.Core.Interfaces
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem alt_sum_choose_mul_idx (r : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.range (r + 1),
      ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) * (j : ℝ) = 0 := by
  have h1 :
      ∑ j ∈ Finset.range (r + 1),
        ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) * (j : ℝ) =
      ∑ j ∈ Finset.range r,
        ((-1 : ℝ) ^ (r - (j + 1))) * (Nat.choose r (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
    rw [Finset.sum_range_succ']
    simp
  rw [h1]
  have hterm : ∀ j ∈ Finset.range r,
      ((-1 : ℝ) ^ (r - (j + 1))) * (Nat.choose r (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
      (r : ℝ) * (((-1 : ℝ) ^ (r - 1 - j)) * (Nat.choose (r - 1) j : ℝ)) := by
    intro j _hj
    have hch : Nat.choose r (j + 1) * (j + 1) = r * Nat.choose (r - 1) j := by
      rcases r with _ | m
      · omega
      · simp only [Nat.add_sub_cancel]
        have h := Nat.add_one_mul_choose_eq m j
        linarith [mul_comm (Nat.choose (m + 1) (j + 1)) (j + 1), mul_comm (m + 1) (Nat.choose m j)]
    have hchR : (Nat.choose r (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (r : ℝ) * (Nat.choose (r - 1) j : ℝ) := by
      exact_mod_cast hch
    have hexp : r - (j + 1) = r - 1 - j := by omega
    rw [hexp, mul_assoc, hchR]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hzero :
      ∑ j ∈ Finset.range r, ((-1 : ℝ) ^ (r - 1 - j)) * (Nat.choose (r - 1) j : ℝ) = 0 := by
    rcases r with _ | m
    · omega
    · simp only [Nat.add_sub_cancel]
      have hm : 1 ≤ m := by omega
      have hbin := add_pow (1 : ℝ) (-1 : ℝ) m
      have hlhs : ((1 : ℝ) + (-1 : ℝ)) ^ m = 0 := by
        rw [add_neg_cancel, zero_pow (by omega : m ≠ 0)]
      rw [hlhs] at hbin
      have hconv :
          ∑ j ∈ Finset.range (m + 1), ((-1 : ℝ) ^ (m - j)) * (Nat.choose m j : ℝ) =
          ∑ j ∈ Finset.range (m + 1), (1 : ℝ) ^ j * (-1 : ℝ) ^ (m - j) * (Nat.choose m j : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hconv, ← hbin]
  rw [hzero, mul_zero]

private noncomputable def witnessMetricSolution (k : ℕ) (hk3 : k ≤ 3) : MetricSolutionData k :=
  have hk4 : 0 ≤ 4 - (k : ℝ) := by
    have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
    linarith
  have hpi2 : 0 ≤ Real.pi ^ 2 := sq_nonneg Real.pi
  { q := tK k
    q_le := ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    intRnegSq := 32 * (4 - (k : ℝ)) * Real.pi ^ 2
    intRnegW := 48 * (4 - (k : ℝ)) * Real.pi ^ 2
    intRplusW := 0
    intWSq := 72 * (4 - (k : ℝ)) * Real.pi ^ 2
    intGradSq := 0
    intFplusSq := 3 * (4 - (k : ℝ)) * Real.pi ^ 2
    intFminusSq := 0
    intMuSq := 3 * (4 - (k : ℝ)) * Real.pi ^ 2
    intSquareTerm := 0
    intRnegSq_nonneg := by positivity
    intRplusW_nonneg := le_rfl
    intGradSq_nonneg := le_rfl
    intFminusSq_nonneg := le_rfl
    intSquareTerm_nonneg := le_rfl
    lichnerowicz := by ring
    chern_weil := by
      simp only [tK, betaK, qStar, Charge.coordSum, Charge.add_qA, Charge.add_qB, Charge.add_qC,
        Charge.add_qD]
      push_cast
      ring
    moment_eq := rfl
    moment_ineq := by linarith
    square_expand := by ring }

private noncomputable def witnessGaugeBridge (k n : ℕ) (hk3 : k ≤ 3) :
    NonSpinGaugeBridge k n :=
  { etaCP2 := 6
    etaBn := 1
    nuE := 1
    s1 := 1
    L := 0
    etaCP2_abs := by norm_num
    etaBn_odd := ⟨0, by norm_num⟩
    nuE_not_div3 := by omega
    s1_pm_one := Or.inl rfl
    Eset := ∅
    Eset_pos := by intro m hm; exact False.elim hm
    diffeoPos := Eq
    signs := fun _ _ => 1
    signs_pm_one := fun _ _ => Or.inl rfl
    diffeo_symm := fun _ _ h => h.symm
    diffeo_shift := fun _ _ r h => congrArg (· + r) h
    finite_diagram_real := by
      intro S_E S_D Rmax hSE hSD
      refine ⟨fun m => (m : ℝ) * (((1 * (6 : ℤ) ^ k * 1 * 1 : ℤ) : ℚ) : ℝ), ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro m hm; exact False.elim (hSE m hm)
      · intro p hp
        obtain ⟨hlt, heq⟩ := hSD p hp
        omega
      · intro r hr _hR
        have hfac :
            ∑ j ∈ Finset.range (r + 1),
              ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) *
                ((j : ℝ) * (((1 * (6 : ℤ) ^ k * 1 * 1 : ℤ) : ℚ) : ℝ)) =
            (∑ j ∈ Finset.range (r + 1),
              ((-1 : ℝ) ^ (r - j)) * (Nat.choose r j : ℝ) * (j : ℝ)) *
              (((1 * (6 : ℤ) ^ k * 1 * 1 : ℤ) : ℚ) : ℝ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, alt_sum_choose_mul_idx r (by omega), zero_mul]
    Metric := fun _ => Unit
    rNegL2 := fun m _ => if m = 0 then 0 else 4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ))
    rNegL2_nonneg := fun m _ => by
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        have hpi : 0 < Real.pi := Real.pi_pos
        positivity
    yamabeInv := fun m =>
      if m = 0 then 12 * Real.sqrt 2 * Real.pi
      else -(4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ)))
    admitsPSC := fun m =>
      0 < (if m = 0 then 12 * Real.sqrt 2 * Real.pi
        else -(4 * Real.pi * Real.sqrt (8 - 2 * (k : ℝ))))
    psc_iff_yamabe_pos := fun _ => Iff.rfl
    solution_outside_Eset := by
      intro m hm _hE _g
      have hm0 : m ≠ 0 := by omega
      refine ⟨witnessMetricSolution k hk3, ?_⟩
      simp only [hm0, ↓reduceIte, witnessMetricSolution]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hk8 : 0 ≤ 8 - 2 * (k : ℝ) := by
        have hk3R : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
        linarith
      rw [show 32 * (4 - (k : ℝ)) * Real.pi ^ 2 = (4 * Real.pi) ^ 2 * (8 - 2 * (k : ℝ)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    yamabe_le_neg_rNegL2 := by
      intro m c hc hle
      have hc_le := hle ()
      by_cases hm : m = 0
      · simp only [hm, ↓reduceIte] at hc_le
        linarith
      · simp only [hm, ↓reduceIte] at hc_le ⊢
        linarith }

private noncomputable def witnessSmoothBridge (k n : ℕ) (hk3 : k ≤ 3) :
    SmoothFamilyBridge k n (witnessGaugeBridge k n hk3) :=
  { diffeoUnoriented := fun _ m m' => m = m'
    homeomorphicToBase := fun _ _ => True
    all_homeomorphic := fun _ _ => trivial
    unoriented_implies_pos_at_g0 := fun _ _ h => h
    hg_cancel := fun _ _ _ h => h
    yamabeHg := fun _ m => (witnessGaugeBridge k n hk3).yamabeInv m
    admitsPSCHg := fun _ m => 0 < (witnessGaugeBridge k n hk3).yamabeInv m
    yamabeHg_zero := fun _ => rfl
    pscHg_iff := fun _ _ => Iff.rfl
    standardPSC := fun _ => by
      simp only [witnessGaugeBridge, ↓reduceIte]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      positivity
    lambda40 := 1
    lambda41 := 1
    lambda40_pos := by norm_num
    lambda41_pos := by norm_num
    adh_step_up := fun _ _ => min_le_left _ _
    adh_step_down := fun _ _ => min_le_left _ _
    standardYamabe_ge := fun _ => by
      simp only [witnessGaugeBridge, ↓reduceIte]
      exact le_rfl
    swVanishesChamberIndep := fun _ => True
    swVanishesSmallPert := fun _ => True
    sw_vanishes_k23 := fun _ _ _ => trivial
    sw_vanishes_k1 := fun _ _ _ => trivial }

private def witnessOrientationAlgebra : OrientationAlgebra :=
  { Word := Unit
    mulWord := fun _ _ => ()
    unitWord := ()
    mul_unit := fun _ => rfl
    sign := fun _ _ => 1
    sign_pm_one := fun _ _ => Or.inl rfl
    sign_mul := fun _ _ _ _ => by norm_num }

/-- **C12 (Non-Vacuity of Explicit Interfaces):**
For every `k ∈ {1, 2, 3}` and every odd `n ≥ 1`, there exist concrete inhabitants
`B : NonSpinGaugeBridge k n` and `S : SmoothFamilyBridge k n B` satisfying every field of both
interface structures simultaneously, and a concrete `OrientationAlgebra` inhabitant. -/
theorem c12_interface_nonvacuity_witnesses :
    (∀ k n : ℕ, 1 ≤ k → k ≤ 3 → Odd n →
      ∃ B : NonSpinGaugeBridge k n, Nonempty (SmoothFamilyBridge k n B)) ∧
    Nonempty OrientationAlgebra := by
  refine ⟨?_, ⟨witnessOrientationAlgebra⟩⟩
  intro k n _hk1 hk3 _hn
  exact ⟨witnessGaugeBridge k n hk3, ⟨witnessSmoothBridge k n hk3⟩⟩

end ExoticCP2
