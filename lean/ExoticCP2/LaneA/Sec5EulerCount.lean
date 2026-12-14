-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ExoticCP2.Core.ChargeLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

private theorem eulerCubePoly_coeff_top (εA εB εC : ℤ) :
    (eulerCubePoly εA εB εC).coeff topClassMonomial = 6 * εA * εB * εC := by
  unfold eulerCubePoly
  set A : MvPolynomial (Fin 3) ℤ := MvPolynomial.C εA * MvPolynomial.X 0
  set B : MvPolynomial (Fin 3) ℤ := MvPolynomial.C εB * MvPolynomial.X 1
  set C : MvPolynomial (Fin 3) ℤ := MvPolynomial.C εC * MvPolynomial.X 2
  have hexp : (A + B + C) ^ 3 =
      A ^ 3 + B ^ 3 + C ^ 3 +
      3 * A ^ 2 * B + 3 * A ^ 2 * C +
      3 * B ^ 2 * A + 3 * B ^ 2 * C +
      3 * C ^ 2 * A + 3 * C ^ 2 * B +
      6 * (A * B * C) := by ring
  rw [hexp]
  have hmon : ∀ (c : ℤ) (a b d : ℕ),
      MvPolynomial.C c * MvPolynomial.X (0 : Fin 3) ^ a *
        MvPolynomial.X (1 : Fin 3) ^ b * MvPolynomial.X (2 : Fin 3) ^ d =
      MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 d) c := by
    intro c a b d
    simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_apply,
      MvPolynomial.monomial_mul_monomial, zero_add, mul_one]
  have hABC : 6 * (A * B * C) = MvPolynomial.monomial topClassMonomial (6 * εA * εB * εC) := by
    have h1 : 6 * (A * B * C) =
        MvPolynomial.C (6 * εA * εB * εC) * MvPolynomial.X (0 : Fin 3) ^ 1 *
          MvPolynomial.X (1 : Fin 3) ^ 1 * MvPolynomial.X (2 : Fin 3) ^ 1 := by
      simp only [A, B, C, pow_one, map_mul, map_ofNat]
      ring
    rw [h1, hmon]; rfl
  have hne : ∀ (a b d : ℕ), (a, b, d) ≠ (1, 1, 1) →
      Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b + Finsupp.single 2 d ≠ topClassMonomial := by
    intro a b d hneq heq
    apply hneq
    have h0 := congrArg (fun f : Fin 3 →₀ ℕ => f 0) heq
    have h1 := congrArg (fun f : Fin 3 →₀ ℕ => f 1) heq
    have h2 := congrArg (fun f : Fin 3 →₀ ℕ => f 2) heq
    simp [topClassMonomial] at h0 h1 h2
    exact Prod.ext h0 (Prod.ext h1 h2)
  have hzero : ∀ (c : ℤ) (a b d : ℕ), (a, b, d) ≠ (1, 1, 1) →
      (MvPolynomial.C c * MvPolynomial.X (0 : Fin 3) ^ a *
        MvPolynomial.X (1 : Fin 3) ^ b * MvPolynomial.X (2 : Fin 3) ^ d).coeff topClassMonomial = 0 := by
    intro c a b d hneq
    rw [hmon, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    exact (hne a b d hneq heq).elim
  have hA3 : A ^ 3 = MvPolynomial.C (εA ^ 3) * MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 0 := by
    simp only [A, pow_zero, mul_one, mul_pow, map_pow]
  have hB3 : B ^ 3 = MvPolynomial.C (εB ^ 3) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 0 := by
    simp only [B, pow_zero, mul_one, mul_pow, map_pow]
  have hC3 : C ^ 3 = MvPolynomial.C (εC ^ 3) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 3 := by
    simp only [C, pow_zero, mul_one, mul_pow, map_pow]
  have hA2B : 3 * A ^ 2 * B = MvPolynomial.C (3 * εA ^ 2 * εB) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 0 := by
    simp only [A, B, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  have hA2C : 3 * A ^ 2 * C = MvPolynomial.C (3 * εA ^ 2 * εC) * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 1 := by
    simp only [A, C, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  have hB2A : 3 * B ^ 2 * A = MvPolynomial.C (3 * εB ^ 2 * εA) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 0 := by
    simp only [A, B, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  have hB2C : 3 * B ^ 2 * C = MvPolynomial.C (3 * εB ^ 2 * εC) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 1 := by
    simp only [B, C, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  have hC2A : 3 * C ^ 2 * A = MvPolynomial.C (3 * εC ^ 2 * εA) * MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0 * MvPolynomial.X 2 ^ 2 := by
    simp only [A, C, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  have hC2B : 3 * C ^ 2 * B = MvPolynomial.C (3 * εC ^ 2 * εB) * MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1 * MvPolynomial.X 2 ^ 2 := by
    simp only [B, C, pow_zero, pow_one, mul_one, mul_pow, map_mul, map_pow, map_ofNat]; ring
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [hA3, hB3, hC3, hA2B, hA2C, hB2A, hB2C, hC2A, hC2B, hABC,
    hzero _ 3 0 0 (by decide), hzero _ 0 3 0 (by decide), hzero _ 0 0 3 (by decide),
    hzero _ 2 1 0 (by decide), hzero _ 2 0 1 (by decide), hzero _ 1 2 0 (by decide),
    hzero _ 0 2 1 (by decide), hzero _ 1 0 2 (by decide), hzero _ 0 1 2 (by decide),
    MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => (h rfl).elim)]
  ring

/-- **C04 (Section 5, Proposition 5.2 & Theorem 5.3 — Bare `overline(ℂℙ^2)` Minimal Charge, `Spin^c` Cube, and Euler Count `±6`):**
1. Minimal nonnegative charge on `overline(ℂℙ^2)`: every `1`-admissible `q ≥ 0` satisfies `q ≥ β_1`,
   hence no nontrivial nonnegative integral charge can be subtracted from `β_1`.
2. On the 8-element `Spin^c` weight cube `{±1}^3`, all 8 sums are odd; exactly 6 equatorial mixed
   weights have `spincWeightIndex = 0`; the 2 antipodal weights `(true, true, true)` and
   `(false, false, false)` have `spincWeightIndex = -1`.
3. Exact Euler cube coefficient: for every `ε_A, ε_B, ε_C ∈ {±1}`, the `X_0 X_1 X_2` coefficient of
   `(ε_A X_0 + ε_B X_1 + ε_C X_2)^3` is `6 ε_A ε_B ε_C` (absolute value `6`), and equivariantly
   `x (x + 2 y) (x - 2 y) = x^3 - 4 x y^2`.
4. Multiplicative `m = 1` seed positivity: for `|η_{CP2}| = 6`, `Odd η_{Bn}`, and `¬ (3 ∣ ν_E)`,
   `|η_{CP2}^k * η_{Bn} * ν_E| = 6^k * |η_{Bn}| * |ν_E| > 0`. -/
theorem c04_bare_cp2bar_spinc_cube_and_euler6 :
    (∀ q : Charge,
      IsAdmissibleCharge 1 q → 0 ≤ q →
      betaK 1 ≤ q ∧
      ∀ q' b : Charge, IsAdmissibleCharge 1 q' → 0 ≤ q' → b.IsNonnegIntegral →
        q' + b = betaK 1 → q' = betaK 1 ∧ b = 0) ∧
    ((∀ σ : Bool × Bool × Bool, Odd (spincWeightSum σ)) ∧
      ((Finset.univ.filter fun σ : Bool × Bool × Bool => spincWeightIndex σ = 0).card = 6) ∧
      ((Finset.univ.filter fun σ : Bool × Bool × Bool => spincWeightIndex σ = -1).card = 2) ∧
      spincWeightIndex (true, true, true) = -1 ∧
      spincWeightIndex (false, false, false) = -1) ∧
    (∀ εA εB εC : ℤ,
      (εA = 1 ∨ εA = -1) → (εB = 1 ∨ εB = -1) → (εC = 1 ∨ εC = -1) →
      (eulerCubePoly εA εB εC).coeff topClassMonomial = 6 * εA * εB * εC ∧
      |(eulerCubePoly εA εB εC).coeff topClassMonomial| = 6) ∧
    (∀ x y : ℤ, x * (x + 2 * y) * (x - 2 * y) = x ^ 3 - 4 * x * y ^ 2) ∧
    (∀ (k : ℕ) (ηCP2 ηBn νE : ℤ),
      |ηCP2| = 6 → Odd ηBn → ¬ (3 ∣ νE) →
      |ηCP2 ^ k * ηBn * νE| = 6 ^ k * |ηBn| * |νE| ∧ 0 < |ηCP2 ^ k * ηBn * νE|) := by
  have hmin : ∀ q : Charge, IsAdmissibleCharge 1 q → 0 ≤ q → betaK 1 ≤ q := by
    intro q ⟨nA, nB, nC, nD, hA, hB, hC, hD⟩ ⟨h0A, h0B, h0C, h0D⟩
    have hnA : (0 : ℤ) ≤ nA := by
      have : (0 : ℚ) ≤ 1 / 4 + (nA : ℚ) := by simpa [hA] using h0A
      have : (0 : ℚ) < 1 + (nA : ℚ) := by linarith
      have : (0 : ℤ) < 1 + nA := by exact_mod_cast this
      omega
    have hnB : (0 : ℤ) ≤ nB := by
      have : (0 : ℚ) ≤ 1 / 4 + (nB : ℚ) := by simpa [hB] using h0B
      have : (0 : ℚ) < 1 + (nB : ℚ) := by linarith
      have : (0 : ℤ) < 1 + nB := by exact_mod_cast this
      omega
    have hnC : (0 : ℤ) ≤ nC := by
      have : (0 : ℚ) ≤ 1 / 4 + (nC : ℚ) := by simpa [hC] using h0C
      have : (0 : ℚ) < 1 + (nC : ℚ) := by linarith
      have : (0 : ℤ) < 1 + nC := by exact_mod_cast this
      omega
    have hA' : (1 : ℚ) / 4 ≤ q.qA := by
      have h : (0 : ℚ) ≤ nA := by exact_mod_cast hnA
      rw [hA]; simp only [Nat.cast_one]; linarith
    have hB' : (1 : ℚ) / 4 ≤ q.qB := by
      have h : (0 : ℚ) ≤ nB := by exact_mod_cast hnB
      rw [hB]; simp only [Nat.cast_one]; linarith
    have hC' : (1 : ℚ) / 4 ≤ q.qC := by
      have h : (0 : ℚ) ≤ nC := by exact_mod_cast hnC
      rw [hC]; simp only [Nat.cast_one]; linarith
    exact ⟨by simpa [betaK] using hA', by simpa [betaK] using hB',
      by simpa [betaK] using hC', by simpa [betaK] using h0D⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hadm h0
    refine ⟨hmin q hadm h0, ?_⟩
    intro q' b hadm' h0' ⟨bA, bB, bC, bD, hb⟩ hsum
    have hq'ge : betaK 1 ≤ q' := hmin q' hadm' h0'
    have hb0 : (0 : Charge) ≤ b := by
      rw [hb]
      exact ⟨by positivity, by positivity, by positivity, by positivity⟩
    have hqA : q'.qA + b.qA = (betaK 1).qA := congrArg Charge.qA hsum
    have hqB : q'.qB + b.qB = (betaK 1).qB := congrArg Charge.qB hsum
    have hqC : q'.qC + b.qC = (betaK 1).qC := congrArg Charge.qC hsum
    have hqD : q'.qD + b.qD = (betaK 1).qD := congrArg Charge.qD hsum
    have hq'_eq : q' = betaK 1 := by
      obtain ⟨gA, gB, gC, gD⟩ := hq'ge
      obtain ⟨zA, zB, zC, zD⟩ := hb0
      simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD] at zA zB zC zD
      ext <;> linarith
    have hb_eq : b = 0 := by
      obtain ⟨gA, gB, gC, gD⟩ := hq'ge
      obtain ⟨zA, zB, zC, zD⟩ := hb0
      simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD] at zA zB zC zD
      ext <;> (simp only [Charge.zero_qA, Charge.zero_qB, Charge.zero_qC, Charge.zero_qD]; linarith)
    exact ⟨hq'_eq, hb_eq⟩
  · have hcube : ∀ a b c : Bool,
        spincWeightIndex (a, b, c) = if (a = b ∧ b = c) then -1 else 0 := by
      intro a b c; cases a <;> cases b <;> cases c <;> norm_num [spincWeightIndex, signOfBool]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide
    · have hfilt : (Finset.univ.filter fun σ : Bool × Bool × Bool => spincWeightIndex σ = 0) =
          Finset.univ.filter fun σ : Bool × Bool × Bool => ¬ (σ.1 = σ.2.1 ∧ σ.2.1 = σ.2.2) := by
        ext ⟨a, b, c⟩; simp [hcube a b c]
      rw [hfilt]; decide
    · have hfilt : (Finset.univ.filter fun σ : Bool × Bool × Bool => spincWeightIndex σ = -1) =
          Finset.univ.filter fun σ : Bool × Bool × Bool => (σ.1 = σ.2.1 ∧ σ.2.1 = σ.2.2) := by
        ext ⟨a, b, c⟩; simp [hcube a b c]
      rw [hfilt]; decide
    · simp [hcube]
    · simp [hcube]
  · intro εA εB εC hA hB hC
    rw [eulerCubePoly_coeff_top]
    refine ⟨rfl, ?_⟩
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> rcases hC with rfl | rfl <;> decide
  · intro x y; ring
  · intro k ηCP2 ηBn νE hη hodd hndiv
    have heq : |ηCP2 ^ k * ηBn * νE| = 6 ^ k * |ηBn| * |νE| := by
      rw [abs_mul, abs_mul, abs_pow, hη]
    have hBn_ne : ηBn ≠ 0 := by
      intro h0; rw [h0] at hodd; exact (Int.not_odd_zero) hodd
    have hnu_ne : νE ≠ 0 := by
      intro h0; apply hndiv; rw [h0]; exact dvd_zero 3
    have hpos : 0 < 6 ^ k * |ηBn| * |νE| := by
      have h1 : (0 : ℤ) < 6 ^ k := by positivity
      have h2 : (0 : ℤ) < |ηBn| := abs_pos.mpr hBn_ne
      have h3 : (0 : ℤ) < |νE| := abs_pos.mpr hnu_ne
      positivity
    exact ⟨heq, by rw [heq]; exact hpos⟩

end ExoticCP2
