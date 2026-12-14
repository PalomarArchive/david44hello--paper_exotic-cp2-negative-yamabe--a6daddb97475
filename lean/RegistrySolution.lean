/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A sharp finite test for unsigned polynomial comparisons

This extends the scalar argument in Steps 1 and 2 of Theorem 6.3.
The paper supplies the geometry behind the finite diagrams. The comparison
does not construct gauge solutions or establish a statement about smooth
manifolds or Yamabe invariants.
-/

@[expose] public section
noncomputable section

namespace UnsignedDiagram

open Polynomial Finset

/-- Last entry needed for a finite selection of zero rows and increasing pairs. -/
def lastIndex (S : Finset ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  max 1 (max (S.sup id) (T.sup Prod.snd))

/-- Binomial difference of order r at the origin. -/
def difference (v : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ range (r+1), (-1 : ℝ) ^ (r-j) * r.choose j * v j

/-- Each selection of at most b rows gets its own table. Only entries up to
`lastIndex S T` are used. The seed and difference equations are always imposed. -/
def Tests (d b : ℕ) (c : ℚ) (E : Set ℕ) (R : ℕ → ℕ → Prop) (check : ℝ → ℝ → Prop) : Prop :=
  ∀ (S : Finset ℕ) (T : Finset (ℕ × ℕ)),
    S.card + T.card ≤ b → (∀ j ∈ S, j ∈ E) → (∀ p ∈ T, p.1 < p.2 ∧ R p.1 p.2) →
    ∃ v : ℕ → ℝ, v 0 = 0 ∧ v 1 = c ∧ (∀ j ∈ S, v j = 0) ∧
      (∀ p ∈ T, check (v p.1) (v p.2)) ∧
      ∀ r, d < r → r ≤ lastIndex S T → difference v r = 0

def sameSquare (u v : ℝ) : Prop := u ^ 2 = v ^ 2

/-- A simultaneous signed solution with rational coefficients. -/
def Fits (d : ℕ) (c : ℚ) (E : Set ℕ) (R : ℕ → ℕ → Prop) (σ : ℕ → ℕ → ℤ)
    (P : ℚ[X]) : Prop :=
  P.natDegree ≤ d ∧ P.eval 0 = 0 ∧ P.eval 1 = c ∧
    (∀ j ∈ E, P.eval (j : ℚ) = 0) ∧
    ∀ i j, i < j → R i j → P.eval (i : ℚ) = (σ i j : ℚ) * P.eval (j : ℚ)

/-- The normalized product with the mandatory root at zero. -/
def normalized (c : ℚ) (S : Finset ℕ) : ℚ[X] :=
  C c * X * ∏ j ∈ S, C ((1 - (j : ℚ))⁻¹) * (X - C (j : ℚ))

def adjacent (i j : ℕ) : Prop := 1 ≤ i ∧ j = i + 1

variable {d b M : ℕ} {c : ℚ} {E : Set ℕ} {R : ℕ → ℕ → Prop}
  {σ : ℕ → ℕ → ℤ} {S : Finset ℕ} {T : Finset (ℕ × ℕ)}

private lemma difference_nat (v : ℕ → ℝ) (r : ℕ) :
    difference v r = (fwdDiff (1 : ℕ))^[r] v 0 := by
  simp [difference, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul]

lemma difference_vanish {P : ℝ[X]} {r : ℕ} (hr : P.natDegree < r) :
    difference (fun j => P.eval (j : ℝ)) r = 0 := by
  have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hr) (0 : ℝ)
  simpa [difference, fwdDiff_iter_eq_sum_shift, zsmul_eq_mul] using h

/-- The first d+1 values interpolate the whole tested prefix. The last
coefficient in each further binomial difference is one. -/
lemma interpolate_prefix {v : ℕ → ℝ}
    (h : ∀ r, d < r → r ≤ M → difference v r = 0) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ j ≤ M, P.eval (j : ℝ) = v j := by
  let U := range (d+1)
  have hi : Set.InjOn (Nat.cast : ℕ → ℝ) (U : Set ℕ) := Nat.cast_injective.injOn
  let P := Lagrange.interpolate U (Nat.cast : ℕ → ℝ) v
  have hdeg : P.natDegree ≤ d := natDegree_le_of_degree_le (by
    simpa [U, P] using Lagrange.degree_interpolate_le v hi)
  refine ⟨P, hdeg, ?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    by_cases hs : j ≤ d
    · exact Lagrange.eval_interpolate_at_node v hi (mem_range.mpr (by omega))
    have he := (difference_vanish (P := P) (r := j) (by omega)).trans (h j (by omega) hj).symm
    unfold difference at he
    rw [sum_range_succ, sum_range_succ] at he
    have hsum : (∑ i ∈ range j, (-1 : ℝ) ^ (j-i) * j.choose i * P.eval (i : ℝ)) =
        ∑ i ∈ range j, (-1 : ℝ) ^ (j-i) * j.choose i * v i := by
      refine sum_congr rfl fun i hi' => ?_
      have hlt := mem_range.mp hi'
      rw [ih i hlt (by omega)]
    rw [hsum] at he
    simpa using he

lemma tests_interpolate (ht : Tests d b c E R sameSquare)
    (hsize : S.card + T.card ≤ b) (hs : ∀ j ∈ S, j ∈ E)
    (ht' : ∀ p ∈ T, p.1 < p.2 ∧ R p.1 p.2) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ P.eval 0 = 0 ∧ P.eval 1 = c ∧
      (∀ j ∈ S, P.eval (j : ℝ) = 0) ∧
      (∀ p ∈ T, P.eval (p.1 : ℝ) ^ 2 = P.eval (p.2 : ℝ) ^ 2) := by
  obtain ⟨v,h0,h1,hz,hpairs,hΔ⟩ := ht S T hsize hs ht'
  obtain ⟨P,hdeg,hP⟩ := interpolate_prefix hΔ
  refine ⟨P, hdeg, by simpa using (hP 0 (Nat.zero_le _)).trans h0,
    by simpa using (hP 1 (le_max_left _ _)).trans h1, ?_, ?_⟩
  · intro j hj
    exact (hP j (le_trans (Finset.le_sup (f := id) hj)
      (le_trans (le_max_left _ _) (le_max_right _ _)))).trans (hz j hj)
  · intro p hp
    have h₂ : p.2 ≤ lastIndex S T :=
      le_trans (Finset.le_sup (f := Prod.snd) hp)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [hP p.2 h₂, hP p.1 ((ht' p hp).1.le.trans h₂)]
    exact hpairs p hp

/-- Integer linear combinations preserve any additive subgroup. Newton's
formula thus propagates membership beyond a block of d+1 values. -/
private lemma propagate {P : ℝ[X]} (hp : P.natDegree ≤ d) (G : AddSubgroup ℝ)
    (h : ∀ i : ℕ, i ≤ d → P.eval (i : ℝ) ∈ G) (n : ℕ) : P.eval (n : ℝ) ∈ G := by
  have hnewton := shift_eq_sum_fwdDiff_iter (1 : ℝ) (fun y => P.eval y) n 0
  simp only [nsmul_eq_mul, mul_one, zero_add] at hnewton
  rw [hnewton]
  apply G.sum_mem
  intro j _
  rw [← nsmul_eq_mul]
  apply G.nsmul_mem
  by_cases hj : j ≤ d
  · rw [fwdDiff_iter_eq_sum_shift]
    apply G.sum_mem
    intro i hi
    have hi' := mem_range.mp hi
    apply G.zsmul_mem
    simpa using h i (by omega)
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (P := P) (by omega)]
    exact G.zero_mem

/-- Reverse the sample order to extrapolate to zero. Subtracting the common
reference value puts the full block in its doubled integer multiples. -/
lemma parity {P : ℝ[X]} (hp : P.natDegree ≤ d) (hz : P.eval 0 = 0)
    (m h : ℕ) (A : ℝ)
    (he : ∀ i : ℕ, i ≤ d → P.eval ((h * (m + i) : ℕ) : ℝ) ^ 2 = A ^ 2) :
    A = 0 := by
  let F : ℝ[X] := C (h : ℝ) * (C ((m + d : ℕ) : ℝ) - X)
  let Q := P.comp F - C A
  have hf : F.natDegree ≤ 1 := by
    apply (natDegree_C_mul_le _ _).trans
    exact (natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; decide)
  have hq : Q.natDegree ≤ d := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_C, natDegree_comp]
    exact max_le (by simpa using Nat.mul_le_mul hp hf) (Nat.zero_le _)
  let G := AddSubgroup.zmultiples (2 * A)
  have hall : ∀ i : ℕ, i ≤ d → Q.eval (i : ℝ) ∈ G := by
    intro i hi
    have hi' : F.eval (i : ℝ) = ((h * (m + (d - i)) : ℕ) : ℝ) := by
      simp only [F, eval_mul, eval_C, eval_sub, eval_X, Nat.cast_mul, Nat.cast_add,
        Nat.cast_sub hi]
      ring
    unfold Q
    rw [eval_sub, eval_C, eval_comp, hi']
    apply AddSubgroup.mem_zmultiples_iff.mpr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he (d-i) (by omega)) with e | e
    · exact ⟨0, by rw [e, sub_self, zero_smul]⟩
    · exact ⟨-1, by rw [e, zsmul_eq_mul]; push_cast; ring⟩
  have hh := propagate hq G hall (m+d)
  have hv : Q.eval ((m+d : ℕ) : ℝ) = -A := by simp [Q, F, hz]
  rw [hv] at hh
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hh
  rw [zsmul_eq_mul] at hk
  have hodd : (2 * (k : ℝ) + 1) ≠ 0 := by
    exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
  exact (mul_eq_zero.mp (show (2 * (k : ℝ) + 1) * A = 0 by linarith)).resolve_left hodd

lemma block_impossible {P : ℝ[X]} (hp : P.natDegree ≤ d) (hz : P.eval 0 = 0)
    (hone : P.eval 1 ≠ 0) (m h : ℕ) (hh : 0 < h)
    (he : ∀ i < d, P.eval ((h * (m + i) : ℕ) : ℝ) ^ 2 =
      P.eval ((h * (m + (i+1)) : ℕ) : ℝ) ^ 2) : False := by
  let A := P.eval ((h * (m + 0) : ℕ) : ℝ)
  have ha (i : ℕ) (hi : i ≤ d) : P.eval ((h * (m + i) : ℕ) : ℝ) ^ 2 = A ^ 2 := by
    induction i with
    | zero => rfl
    | succ i ih => exact (he i hi).symm.trans (ih (by omega))
  have ha0 := parity hp hz m h A ha
  have hzer : P = 0 := by
    apply P.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun i : Fin (d+1) => ((h * (m + i.val) : ℕ) : ℝ))
    · intro i j hij
      exact Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left hh
        (Nat.cast_injective hij)))
    · intro i
      simpa [ha0] using ha i.val (by omega)
    · rw [Fintype.card_fin]; omega
  exact hone (by rw [hzer, eval_zero])

lemma no_pairs (ht : Tests d d c E R sameSquare) (hc : c ≠ 0)
    (hshift : ∀ i j r, R i j → R (i+r) (j+r)) :
    ∀ i j, i < j → ¬ R i j := by
  intro m j hm hj
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have hh : 0 < h := by omega
  let edge := fun i : ℕ => (h * (m+i), h * (m+(i+1)))
  let U := (range d).image edge
  have hs : (∅ : Finset ℕ).card + U.card ≤ d := by
    simpa [U] using (card_image_le (s := range d) (f := edge))
  have hu : ∀ p ∈ U, p.1 < p.2 ∧ R p.1 p.2 := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    change h * (m+i) < h * (m+(i+1)) ∧ R (h * (m+i)) (h * (m+(i+1)))
    have hl : m ≤ h * (m+i) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hh)
    have hr := hshift m (m+h) (h * (m+i) - m) hj
    rw [Nat.add_sub_of_le hl, show m+h+(h*(m+i)-m) = h*(m+(i+1)) by
      rw [← Nat.add_assoc m i 1, Nat.mul_add h (m+i) 1, mul_one]; omega] at hr
    exact ⟨Nat.mul_lt_mul_of_pos_left (by omega) hh, hr⟩
  obtain ⟨P,hp,h0,h1,_,he⟩ := tests_interpolate ht hs (by simp) hu
  exact block_impossible hp h0 (by rw [h1]; exact_mod_cast hc) m h hh
    (fun i hi => he (edge i) (mem_image_of_mem edge (mem_range.mpr hi)))

lemma forced_degree {K : Type} [Field K] [CharZero K] {P : K[X]}
    (h0 : P.eval 0 = 0) (h1 : P.eval 1 ≠ 0)
    (hs : ∀ j ∈ S, 1 ≤ j) (hz : ∀ j ∈ S, P.eval (j : K) = 0) :
    S.card + 1 ≤ P.natDegree := by
  classical
  have hne : P ≠ 0 := fun h => h1 (by rw [h, eval_zero])
  have hsub : (insert 0 S).image (Nat.cast : ℕ → K) ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hne]
    rcases mem_insert.mp hj with rfl | hj
    · simpa using h0
    · exact hz j hj
  have hcard := card_le_card hsub
  have hzero : 0 ∉ S := fun h => Nat.not_succ_le_zero _ (hs 0 h)
  rw [card_image_of_injective _ Nat.cast_injective, card_insert_of_notMem hzero] at hcard
  exact hcard.trans (P.roots.toFinset_card_le.trans P.card_roots')

lemma few_zeros (ht : Tests d d c E R sameSquare) (hd : 1 ≤ d) (hc : c ≠ 0)
    (hpos : ∀ j ∈ E, 1 ≤ j) : E.Finite ∧ 1 ∉ E ∧ E.ncard < d := by
  have small (U : Finset ℕ) (hu : ∀ j ∈ U, j ∈ E) (hcard : U.card ≤ d) :
      U.card < d ∧ 1 ∉ U := by
    obtain ⟨P,hp,h0,h1,hz,_⟩ := tests_interpolate ht (S := U) (T := ∅)
      (by simpa) hu (by simp)
    have hn : P.eval 1 ≠ 0 := by rw [h1]; exact_mod_cast hc
    refine ⟨(forced_degree h0 hn (fun j hj => hpos j (hu j hj)) hz).trans hp, ?_⟩
    intro h
    exact hn (by simpa using hz 1 h)
  have forbid (A : Set ℕ) (ha : A ⊆ E) (hf : A.Finite) (hc' : A.ncard = d) : False := by
    rw [Set.ncard_eq_toFinset_card _ hf] at hc'
    exact (small hf.toFinset (fun j hj => ha (hf.mem_toFinset.mp hj)) hc'.le).1.ne hc'
  have hf : E.Finite := by
    by_contra hi
    obtain ⟨A,ha,ha',hsize⟩ := Set.Infinite.exists_subset_ncard_eq hi d
    exact forbid A ha ha' hsize
  refine ⟨hf, ?_, ?_⟩
  · intro h
    exact (small {1} (by simpa) (by simpa)).2 (mem_singleton_self _)
  · by_contra! hge
    obtain ⟨A,ha,hsize⟩ := Set.exists_subset_card_eq hge
    exact forbid A ha (hf.subset ha) hsize

lemma normalized_bound : (normalized c S).natDegree ≤ S.card + 1 := by
  have hdeg : (∏ j ∈ S, C ((1 - (j : ℚ))⁻¹) * (X - C (j : ℚ))).natDegree ≤ S.card := by
    apply (natDegree_prod_le _ _).trans
    have hh : ∀ j : ℕ, (C ((1 - (j : ℚ))⁻¹) * (X - C (j : ℚ))).natDegree ≤ 1 := by
      intro j
      exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    simpa using sum_le_sum (s := S) (fun j _ => hh j)
  apply natDegree_mul_le.trans
  rw [add_comm S.card]
  exact Nat.add_le_add ((natDegree_C_mul_le _ _).trans natDegree_X.le) hdeg

lemma normalized_values (hc : c ≠ 0) (hs : 1 ∉ S) :
    (normalized c S).eval 0 = 0 ∧ (normalized c S).eval 1 = c ∧
    ∀ j : ℕ, 1 ≤ j → ((normalized c S).eval (j : ℚ) = 0 ↔ j ∈ S) := by
  have hd (j : ℕ) (hj : j ∈ S) : 1 - (j : ℚ) ≠ 0 := by
    intro he
    have he' : 1 = j := by exact_mod_cast sub_eq_zero.mp he
    exact hs (he'.symm ▸ hj)
  refine ⟨by simp [normalized], ?_, ?_⟩
  · simp only [normalized, eval_mul, eval_C, eval_X, eval_prod, eval_sub, mul_one]
    rw [prod_eq_one (fun j hj => inv_mul_cancel₀ (hd j hj)), mul_one]
  intro j hj
  have hj' : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [normalized, eval_mul, eval_C, eval_X, eval_prod, eval_sub, mul_eq_zero,
    hc, hj', false_or]
  rw [prod_eq_zero_iff]
  constructor
  · rintro ⟨k,hk,he⟩
    have he' := (mul_eq_zero.mp he).resolve_left (inv_ne_zero (hd k hk))
    exact (Nat.cast_injective (sub_eq_zero.mp he') : j = k).symm ▸ hk
  · exact fun h => ⟨j,h, by simp⟩

lemma fits_product (hc : c ≠ 0) (he : (S : Set ℕ) = E) (hs : S.card < d)
    (hpos : ∀ j ∈ E, 1 ≤ j) (hone : 1 ∉ E) (hr : ∀ i j, i < j → ¬ R i j) :
    Fits d c E R σ (normalized c S) := by
  subst E
  obtain ⟨h0,h1,hz⟩ := normalized_values hc (S := S) hone
  exact ⟨normalized_bound.trans hs, h0, h1, fun j hj => (hz j (hpos j hj)).mpr hj,
    fun i j hij h => (hr i j hij h).elim⟩

lemma real_values {P : ℚ[X]} (hp : P.natDegree ≤ d) {r : ℕ} (hr : d < r) :
    difference (fun j => (↑(P.eval (j : ℚ) : ℚ) : ℝ)) r = 0 := by
  let f : ℚ →+* ℝ := Rat.castHom ℝ
  have he : (fun j : ℕ => (↑(P.eval (j : ℚ) : ℚ) : ℝ)) =
      (fun j : ℕ => (P.map f).eval (j : ℝ)) := by
    funext j
    simp [f]
  rw [he]
  exact difference_vanish (natDegree_map_le.trans_lt (hp.trans_lt hr))

lemma tests_of_fit {P : ℚ[X]} (hσ : ∀ i j, σ i j = 1 ∨ σ i j = -1)
    (hf : Fits d c E R σ P) : Tests d b c E R sameSquare := by
  intro U V _ hu hv
  obtain ⟨hp,h0,h1,hz,hp'⟩ := hf
  refine ⟨fun j => (↑(P.eval (j : ℚ) : ℚ) : ℝ), by simp [h0], by simp [h1],
    fun j hj => by simp [hz j (hu j hj)], ?_, fun r hr _ => real_values hp hr⟩
  intro p h
  have he := hp' _ _ (hv p h).1 (hv p h).2
  unfold sameSquare
  rcases hσ p.1 p.2 with hsign | hsign <;> simp [he, hsign]

/-- Even exact equality on any d−1 positive adjacent edges can be realized.
Use the running sum of a polynomial vanishing at the selected left endpoints. -/
lemma adjacent_lower (hd : 1 ≤ d) (c : ℚ) : Tests d (d-1) c ∅ adjacent Eq := by
  intro S T hsize hs ht
  let U := T.image Prod.fst
  have hcard : U.card < d := by
    have hle : U.card ≤ T.card := card_image_le
    omega
  have hpos (j : ℕ) (hj : j ∈ U) : 0 < j := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact (ht p hp).2.1
  let factor (j : ℕ) : ℝ[X] := C ((-(j : ℝ))⁻¹) * (X - C (j : ℝ))
  let G : ℝ[X] := C (c : ℝ) * ∏ j ∈ U, factor j
  have hdeg : G.natDegree < d := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    apply lt_of_le_of_lt (natDegree_prod_le _ _)
    have hfac (j : ℕ) : (factor j).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C _).le
    exact lt_of_le_of_lt (sum_le_sum (fun j _ => hfac j)) (by simpa using hcard)
  have h0 : G.eval 0 = c := by
    have hf (j : ℕ) (hj : j ∈ U) : (factor j).eval 0 = 1 := by
      have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos j hj).ne'
      simp only [factor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
      exact inv_mul_cancel₀ (neg_ne_zero.mpr hj')
    rw [show G = C (c : ℝ) * ∏ j ∈ U, factor j from rfl, eval_mul, eval_C, eval_prod,
      prod_eq_one hf, mul_one]
  have hz (j : ℕ) (hj : j ∈ U) : G.eval (j : ℝ) = 0 := by
    unfold G
    rw [eval_mul, eval_prod, prod_eq_zero hj (by simp [factor]), mul_zero]
  let v := fun n : ℕ => ∑ j ∈ range n, G.eval (j : ℝ)
  have hstep : fwdDiff (1 : ℕ) v = fun j : ℕ => G.eval (j : ℝ) := by
    funext n
    simp [fwdDiff, v, sum_range_succ]
  refine ⟨v, by simp [v], by simp [v,h0], fun j hj => (hs j hj).elim, ?_, ?_⟩
  · intro p hp
    have he : p.2 = p.1 + 1 := (ht p hp).2.2
    simp [v, he, sum_range_succ, hz p.1 (mem_image_of_mem Prod.fst hp)]
  · intro r hr _
    cases r with
    | zero => omega
    | succ k =>
      rw [difference_nat, Function.iterate_succ_apply, hstep, ← difference_nat]
      exact difference_vanish (by omega)

lemma zeros_lower (hd : 1 ≤ d) (hc : c ≠ 0) (hs : ∀ j ∈ S, 2 ≤ j) :
    Tests d (d-1) c S (fun _ _ => False) sameSquare := by
  intro U V hsize hu hv
  have hU : ∀ j ∈ (U : Set ℕ), 1 ≤ j := fun j hj => le_trans (by decide : 1 ≤ 2) (hs j (hu j hj))
  have h1 : 1 ∉ (U : Set ℕ) := by
    intro h
    have := hs 1 (hu _ h)
    omega
  have hfit := fits_product (σ := fun _ _ => 1) (R := fun _ _ => False)
    (d := d) hc (S := U) rfl (by omega) hU h1 (by simp)
  exact tests_of_fit (b := d-1) (by simp) hfit U V hsize (fun _ h => h) hv

/-- Sharp row threshold for the scalar diagram of Theorem 6.3 (d = 5L + 3 there).
For positive d, nonzero rational seed, positive zero indices and a shift-closed
relation, d unsigned rows per test characterize global rational solvability for
every prescribed sign assignment. The normalized product attains minimum degree
and has exactly the forced positive roots. The bound fails at d−1 even for
positive adjacent comparisons alone, and also for d zero rows above one. -/
theorem sharp_unsigned_diagram_threshold (d : ℕ) (hd : 1 ≤ d) (c : ℚ) (hc : c ≠ 0) :
    (∀ (E : Set ℕ) (R : ℕ → ℕ → Prop), (∀ j ∈ E, 1 ≤ j) →
      (∀ i j r, R i j → R (i+r) (j+r)) →
      (Tests d d c E R sameSquare ↔
        (∀ i j, i < j → ¬ R i j) ∧ E.Finite ∧ 1 ∉ E ∧ E.ncard < d) ∧
      (∀ σ : ℕ → ℕ → ℤ, (∀ i j, σ i j = 1 ∨ σ i j = -1) →
        (Tests d d c E R sameSquare ↔ ∃ P, Fits d c E R σ P) ∧
        (Tests d d c E R sameSquare →
          ∃ S : Finset ℕ, (S : Set ℕ) = E ∧ Fits d c E R σ (normalized c S) ∧
            (normalized c S).natDegree = S.card + 1 ∧
            (∀ P, Fits d c E R σ P → S.card + 1 ≤ P.natDegree) ∧
            (∀ j : ℕ, 1 ≤ j → ((normalized c S).eval (j : ℚ) = 0 ↔ j ∈ E)) ∧
            {j : ℕ | 1 ≤ j ∧ ∀ P, Fits d c E R σ P → P.eval (j : ℚ) = 0} = E))) ∧
    (Tests d (d-1) c ∅ adjacent Eq ∧ ¬ Tests d d c ∅ adjacent sameSquare) ∧
    (∀ S : Finset ℕ, S.card = d → (∀ j ∈ S, 2 ≤ j) →
      Tests d (d-1) c S (fun _ _ => False) sameSquare ∧
      ¬ Tests d d c S (fun _ _ => False) sameSquare) := by
  refine ⟨?_, ⟨adjacent_lower hd c, ?_⟩, ?_⟩
  · intro E R hpos hshift
    have feasible (ht : Tests d d c E R sameSquare) :=
      And.intro (no_pairs ht hc hshift) (few_zeros ht hd hc hpos)
    have product (hr : ∀ i j, i < j → ¬ R i j) (hf : E.Finite)
        (h1 : 1 ∉ E) (hcard : E.ncard < d) (σ : ℕ → ℕ → ℤ) :
        Fits d c E R σ (normalized c hf.toFinset) := by
      rw [Set.ncard_eq_toFinset_card _ hf] at hcard
      exact fits_product hc hf.coe_toFinset hcard hpos h1 hr
    refine ⟨⟨feasible, ?_⟩, ?_⟩
    · rintro ⟨hr,hf,h1,hcard⟩
      exact tests_of_fit (by simp) (product hr hf h1 hcard (fun _ _ => 1))
    intro σ hσ
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro ht
      obtain ⟨hr,hf,h1,hcard⟩ := feasible ht
      exact ⟨_, product hr hf h1 hcard σ⟩
    · rintro ⟨P,hP⟩
      exact tests_of_fit hσ hP
    · intro ht
      obtain ⟨hr,hf,h1,hcard⟩ := feasible ht
      let S := hf.toFinset
      have he : (S : Set ℕ) = E := hf.coe_toFinset
      have hmin := product hr hf h1 hcard σ
      have hlo (P : ℚ[X]) (h : Fits d c E R σ P) : S.card + 1 ≤ P.natDegree := by
        rw [← he] at h hpos
        exact forced_degree h.2.1 (by rw [h.2.2.1]; exact hc) hpos h.2.2.2.1
      have hex (j : ℕ) (hj : 1 ≤ j) :
          (normalized c S).eval (j : ℚ) = 0 ↔ j ∈ E := by
        rw [← he] at h1 ⊢
        exact (normalized_values hc (S := S) h1).2.2 j hj
      refine ⟨S, he, hmin, le_antisymm normalized_bound (hlo _ hmin), hlo, hex, ?_⟩
      ext j
      exact ⟨fun h => (hex j h.1).mp (h.2 _ hmin),
        fun h => ⟨hpos _ h, fun _ hp => hp.2.2.2.1 _ h⟩⟩
  · intro ht
    have hshift : ∀ i j r, adjacent i j → adjacent (i+r) (j+r) := by
      unfold adjacent
      intros
      omega
    exact no_pairs ht hc hshift 1 2 (by decide) (by unfold adjacent; decide)
  · intro S hcard hs
    refine ⟨zeros_lower hd hc hs, ?_⟩
    intro ht
    have hsmall := (few_zeros ht hd hc (fun j hj =>
      le_trans (by decide : 1 ≤ 2) (hs j hj))).2.2
    rw [Set.ncard_coe_finset, hcard] at hsmall
    exact lt_irrefl _ hsmall

end UnsignedDiagram
