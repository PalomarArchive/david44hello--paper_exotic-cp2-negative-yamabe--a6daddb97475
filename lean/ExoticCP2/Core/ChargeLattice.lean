-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff

/-!
# Core Charge Lattice, Triple-Twist Structure, and `Spin^c` Weight Cube (`ExoticCP2.Core.ChargeLattice`)

Defines the four-component rational Airy monopole charge vector `q = (q_A, q_B, q_C, q_D)`,
the canonical triple-twist affine lattices `q_i ∈ k/4 + ℤ` (`i ∈ {A, B, C}`), `q_D ∈ ℤ`,
the base charge `β_k`, target charge `t_k`, framed/unframed Fredholm indices `I_k(q)`, `d_k(q)`,
mod-diagonal Stiefel–Whitney lifting obstruction, ineffective central sign subgroup,
characteristic vectors in the negative-definite lattice `⟨-1⟩^{⊕ k}`, and the `Spin^c`
weight cube `{±1}^3` on `overline(ℂℙ^2)`.
-/

@[expose] public section

open scoped BigOperators

namespace ExoticCP2

/-- Four-component rational monopole charge `q = (q_A, q_B, q_C, q_D)`. -/
@[ext]
structure Charge where
  qA : ℚ
  qB : ℚ
  qC : ℚ
  qD : ℚ
deriving DecidableEq, Repr

namespace Charge

/-- Zero charge `(0, 0, 0, 0)`. -/
def zero : Charge := ⟨0, 0, 0, 0⟩

/-- Componentwise addition of charge vectors. -/
def add (p q : Charge) : Charge :=
  ⟨p.qA + q.qA, p.qB + q.qB, p.qC + q.qC, p.qD + q.qD⟩

/-- Componentwise negation of a charge vector. -/
def neg (q : Charge) : Charge :=
  ⟨-q.qA, -q.qB, -q.qC, -q.qD⟩

/-- Componentwise subtraction of charge vectors. -/
def sub (p q : Charge) : Charge :=
  ⟨p.qA - q.qA, p.qB - q.qB, p.qC - q.qC, p.qD - q.qD⟩

instance : Zero Charge := ⟨zero⟩
instance : Add Charge := ⟨add⟩
instance : Neg Charge := ⟨neg⟩
instance : Sub Charge := ⟨sub⟩

/-- Componentwise partial order `p ≤ q`. -/
def le (p q : Charge) : Prop :=
  p.qA ≤ q.qA ∧ p.qB ≤ q.qB ∧ p.qC ≤ q.qC ∧ p.qD ≤ q.qD

instance : LE Charge := ⟨le⟩

/-- Coordinate sum `s(q) = q_A + q_B + q_C + q_D`. -/
def coordSum (q : Charge) : ℚ :=
  q.qA + q.qB + q.qC + q.qD

/-- Integral charge predicate `q ∈ ℤ^4`. -/
def IsIntegral (q : Charge) : Prop :=
  ∃ nA nB nC nD : ℤ, q = ⟨nA, nB, nC, nD⟩

/-- Nonnegative integral charge predicate `q ∈ ℤ_{≥ 0}^4`. -/
def IsNonnegIntegral (q : Charge) : Prop :=
  ∃ nA nB nC nD : ℕ, q = ⟨nA, nB, nC, nD⟩

@[simp] theorem zero_qA : (0 : Charge).qA = 0 := rfl
@[simp] theorem zero_qB : (0 : Charge).qB = 0 := rfl
@[simp] theorem zero_qC : (0 : Charge).qC = 0 := rfl
@[simp] theorem zero_qD : (0 : Charge).qD = 0 := rfl

@[simp] theorem add_qA (p q : Charge) : (p + q).qA = p.qA + q.qA := rfl
@[simp] theorem add_qB (p q : Charge) : (p + q).qB = p.qB + q.qB := rfl
@[simp] theorem add_qC (p q : Charge) : (p + q).qC = p.qC + q.qC := rfl
@[simp] theorem add_qD (p q : Charge) : (p + q).qD = p.qD + q.qD := rfl

@[simp] theorem sub_qA (p q : Charge) : (p - q).qA = p.qA - q.qA := rfl
@[simp] theorem sub_qB (p q : Charge) : (p - q).qB = p.qB - q.qB := rfl
@[simp] theorem sub_qC (p q : Charge) : (p - q).qC = p.qC - q.qC := rfl
@[simp] theorem sub_qD (p q : Charge) : (p - q).qD = p.qD - q.qD := rfl

@[simp] theorem neg_qA (q : Charge) : (-q).qA = -q.qA := rfl
@[simp] theorem neg_qB (q : Charge) : (-q).qB = -q.qB := rfl
@[simp] theorem neg_qC (q : Charge) : (-q).qC = -q.qC := rfl
@[simp] theorem neg_qD (q : Charge) : (-q).qD = -q.qD := rfl

theorem le_def (p q : Charge) :
    p ≤ q ↔ p.qA ≤ q.qA ∧ p.qB ≤ q.qB ∧ p.qC ≤ q.qC ∧ p.qD ≤ q.qD :=
  Iff.rfl

end Charge

/-- Minimal nonnegative triple-twist charge `β_k = (k/4, k/4, k/4, 0)`. -/
def betaK (k : ℕ) : Charge :=
  ⟨(k : ℚ) / 4, (k : ℚ) / 4, (k : ℚ) / 4, 0⟩

/-- Calibrated homotopy-sphere charge `q_* = (-1, -1, -1, 0)`. -/
def qStar : Charge :=
  ⟨-1, -1, -1, 0⟩

/-- Target charge `t_k = β_k + q_* = (k/4 - 1, k/4 - 1, k/4 - 1, 0)`. -/
def tK (k : ℕ) : Charge :=
  betaK k + qStar

/-- Alternative `q_D = 1` index-12 charge `t'_k = (k/4 - 3, k/4 - 3, k/4 - 3, 1)` from §7 Open Question 7.1. -/
def tPrimeK (k : ℕ) : Charge :=
  ⟨(k : ℚ) / 4 - 3, (k : ℚ) / 4 - 3, (k : ℚ) / 4 - 3, 1⟩

/-- Admissible triple-twist charge lattice on `M_k`:
`q_i ∈ k/4 + ℤ` for `i ∈ {A, B, C}` and `q_D ∈ ℤ`. -/
def IsAdmissibleCharge (k : ℕ) (q : Charge) : Prop :=
  ∃ nA nB nC nD : ℤ,
    q.qA = (k : ℚ) / 4 + nA ∧
    q.qB = (k : ℚ) / 4 + nB ∧
    q.qC = (k : ℚ) / 4 + nC ∧
    q.qD = nD

/-- Framed Fredholm index `I_k(q) = 3k - 4(q_A + q_B + q_C) - 24 q_D` (Lemma 2.2). -/
def framedIndex (k : ℕ) (q : Charge) : ℚ :=
  3 * (k : ℚ) - 4 * (q.qA + q.qB + q.qC) - 24 * q.qD

/-- Unframed Fredholm index `d_k(q) = I_k(q) - 12` (Lemma 2.2). -/
def unframedIndex (k : ℕ) (q : Charge) : ℚ :=
  framedIndex k q - 12

/-- Mod-diagonal lifting obstruction map `(w_A, w_B, w_C, w_T) ↦ (w_A + w_T, w_B + w_T, w_C + w_T)` in `(ℤ/2)^3`
for lifting to `K̂ = (Spin(4) × SU(2)^4) / ⟨(-1; -1, -1, -1, +1)⟩` (Lemma 2.1). -/
def khatLiftObstruction (wA wB wC wT : ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (wA + wT, wB + wT, wC + wT)

/-- Ineffective central gauge sign tuples `(ε_A, ε_B, ε_C, ε_D) ∈ (ℤ/2)^4` with `ε_A + ε_B + ε_C = 0` (§2.1). -/
def ineffectiveCentralSigns : Finset (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :=
  Finset.univ.filter fun t => t.1 + t.2.1 + t.2.2.1 = 0

/-- Characteristic integer vector in the negative-definite lattice `⟨-1⟩^{⊕ k}`: all coordinates are odd. -/
def IsCharacteristicVec (k : ℕ) (v : Fin k → ℤ) : Prop :=
  ∀ i : Fin k, Odd (v i)

/-- Self-intersection `v · v = - ∑_i v_i^2` in the negative-definite lattice `⟨-1⟩^{⊕ k}`. -/
def negDefSelfInt (k : ℕ) (v : Fin k → ℤ) : ℤ :=
  - ∑ i : Fin k, (v i) ^ 2

/-- Sign `±1` encoded by a `Bool` (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Complex `Spin^c` Dirac index `(1 - (σ_A + σ_B + σ_C)^2) / 8` on `overline(ℂℙ^2)` at weight `σ ∈ {±1}^3` (Theorem 5.3). -/
def spincWeightIndex (σ : Bool × Bool × Bool) : ℚ :=
  (1 - (((signOfBool σ.1 + signOfBool σ.2.1 + signOfBool σ.2.2 : ℤ) : ℚ) ^ 2)) / 8

/-- Weight-sum `σ_A + σ_B + σ_C ∈ {-3, -1, 1, 3}` on the `Spin^c` weight cube. -/
def spincWeightSum (σ : Bool × Bool × Bool) : ℤ :=
  signOfBool σ.1 + signOfBool σ.2.1 + signOfBool σ.2.2

/-- Polynomial `c_1(ℒ)^3 = (ε_A X_0 + ε_B X_1 + ε_C X_2)^3 ∈ ℤ[X_0, X_1, X_2]` whose `X_0 X_1 X_2`
coefficient is the framed Euler count `∫_{(S^2)^3} c_1(ℒ)^3 = 6 ε_A ε_B ε_C = ±6` (Theorem 5.3). -/
noncomputable def eulerCubePoly (εA εB εC : ℤ) : MvPolynomial (Fin 3) ℤ :=
  (MvPolynomial.C εA * MvPolynomial.X 0 +
   MvPolynomial.C εB * MvPolynomial.X 1 +
   MvPolynomial.C εC * MvPolynomial.X 2) ^ 3

/-- Monomial exponent `(1, 1, 1)` corresponding to the fundamental class `h_A h_B h_C` of `(S^2)^3`. -/
noncomputable def topClassMonomial : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

/-- Coordinate-sum helper for the three twisted factors `A, B, C` indexed by `Fin 3`. -/
def Charge.twistedCoord (q : Charge) : Fin 3 → ℚ
  | 0 => q.qA
  | 1 => q.qB
  | 2 => q.qC

/-- Partial sum `u = ∑_{i ∈ {A, B, C} \ J} q_i` in Lemma 4.1. -/
def Charge.unreducedSum (q : Charge) (J : Finset (Fin 3)) : ℚ :=
  ∑ i ∈ (Finset.univ \ J), q.twistedCoord i

/-- Fixed-symbol index ceiling `(8 - r/2) u + r k / 8 + 4 ℓ + 1` in Lemma 4.1 / eq. (6). -/
def fixedSymbolCeiling (k ℓ : ℕ) (r u : ℚ) : ℚ :=
  (8 - r / 2) * u + r * (k : ℚ) / 8 + 4 * (ℓ : ℚ) + 1

end ExoticCP2
