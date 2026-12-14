-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

/-- **C10 (Section 6.3, Lemma 6.7 / Appendix A.2 & Section 7 Question 7.1 — Yamabe Surgery Invariance and `k = 4` vs `k ≤ 10` Boundary):**
1. ADH surgery induction (`Lemma 6.7`): if `y : ℕ → ℝ` and `Λ₀, Λ₁ > 0` satisfy
   `min (y g) Λ₀ ≤ y (g + 1)` and `min (y (g + 1)) Λ₁ ≤ y g` for all `g : ℕ`, and `y 0 ≤ 0`,
   then `∀ g : ℕ, y g = y 0`.
2. Discussion Question 7.1 arithmetic: for `t'_k = (k/4 - 3, k/4 - 3, k/4 - 3, 1)`,
   `framedIndex k (tPrimeK k) = 12` for all `k : ℕ`, and
   `((tPrimeK k).qA < 0 ∧ (tPrimeK k).qB < 0 ∧ (tPrimeK k).qC < 0 ∧ (tPrimeK k).coordSum < 0) ↔ k ≤ 10`. -/
theorem c10_yamabe_surgery_invariance_and_k4_boundary :
    (∀ (y : ℕ → ℝ) (Λ₀ Λ₁ : ℝ),
      0 < Λ₀ → 0 < Λ₁ → y 0 ≤ 0 →
      (∀ g : ℕ, min (y g) Λ₀ ≤ y (g + 1)) →
      (∀ g : ℕ, min (y (g + 1)) Λ₁ ≤ y g) →
      ∀ g : ℕ, y g = y 0) ∧
    (∀ k : ℕ,
      framedIndex k (tPrimeK k) = 12 ∧
      ((tPrimeK k).qA < 0 ∧ (tPrimeK k).qB < 0 ∧ (tPrimeK k).qC < 0 ∧
        (tPrimeK k).coordSum < 0 ↔ k ≤ 10)) := by
  constructor
  · intro y Λ₀ Λ₁ hΛ₀ hΛ₁ hy0 hup hdown g
    induction g with
    | zero => rfl
    | succ g ih =>
      have h1 : y 0 ≤ y (g + 1) := by
        have hu := hup g
        rw [ih, min_eq_left (le_trans hy0 (le_of_lt hΛ₀))] at hu
        exact hu
      have h2 : y (g + 1) ≤ y 0 := by
        have hd := hdown g
        rw [ih] at hd
        rcases min_cases (y (g + 1)) Λ₁ with ⟨hmin, _⟩ | ⟨hmin, _⟩
        · linarith
        · linarith
      linarith
  · intro k
    constructor
    · unfold framedIndex tPrimeK
      ring
    · unfold tPrimeK Charge.coordSum
      dsimp only
      constructor
      · rintro ⟨_, _, _, hsum⟩
        have hlt : (k : ℚ) < 32 / 3 := by linarith
        have hk11 : ¬ (11 ≤ k) := by
          intro h11
          have h11q : (11 : ℚ) ≤ (k : ℚ) := by exact_mod_cast h11
          linarith
        omega
      · intro hk
        have hkq : (k : ℚ) ≤ 10 := by exact_mod_cast hk
        refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end ExoticCP2
