module

public import LargeFugacity.ResponseExtension
public import LargeFugacity.WardSlots
public import LargeFugacity.WardConstantTerm
import Mathlib.Tactic.Ring

/-!
# Adjoining finitely many exterior indices to a response

The induction is over the finite set of new indices.  Its hypothesis and
conclusion range over all finite slot types, since the slot maps occurring in
later induction steps contain the slots of earlier inserted indices.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.ResponseMany

open ForestCorrelations WardOperator WardSlots TrivSqZeroExt
open scoped Classical

universe u a

variable {V : Type u} {E : Type u} {A : Type a}
variable [Fintype V] [Fintype E] [CommRing A]

/-- The grade-`r+1` contribution of one inserted exterior index. -/
def insertionContribution (G : Network V E) (w : E → DualNumber A)
    (n₀ v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → A)
    (j : V ⊕ E) {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) : A :=
  (indexCoefficient w j).fst *
    (v (prependIndexSlots G j R) +
      n₀ (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) * v R -
      n₀ R * v (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩))

private theorem leading_of_response_union_grade {z WD WB C v : A} {r : ℕ}
    (hbase : z^(r+1) ∣ WD - z^r*v)
    (h : z^(r+2) ∣ WB - WD - z^(r+1)*C) :
    z^(r+1) ∣ WB - z^r*v := by
  obtain ⟨b, hb⟩ := hbase
  obtain ⟨c, hc⟩ := h
  refine ⟨b + C + z*c, ?_⟩
  calc
    WB - z^r*v = (WD - z^r*v) + (WB - WD - z^(r+1)*C) + z^(r+1)*C := by ring
    _ = z^(r+1)*b + z^(r+2)*c + z^(r+1)*C := by rw [hb, hc]
    _ = z^(r+1) * (b + C + z*c) := by rw [pow_succ]; ring

/-- Adjoining a finite set of exterior indices adds the sum of the singleton
contributions at grade `r+1`.  All normalizer and numerator remainder
hypotheses are formulated for every index set occurring in the induction. -/
theorem response_union_grade (G : Network V E) (w : E → DualNumber A) (z : A)
    (D X : Finset (V ⊕ E)) (K : Matrix V V (DualNumber A))
    (U : Set V) (n₀ v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → A) (r : ℕ)
    (hM : ∀ B : Finset (V ⊕ E),
      z ∣ (constant G w (inl z) B K).fst - 1)
    (hN : ∀ (B : Finset (V ⊕ E)) {ι : Type}
      [Fintype ι] [DecidableEq ι] (R : ι → V),
      z ∣ (numerator G w (inl z) B K R).fst - n₀ R)
    (hW : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      z^(r+1) ∣ ResponseExtension.response G w z D K R - z^r*v R)
    (hDX : Disjoint D X)
    (ha : ∀ j ∈ X, (indexCoefficient w j).snd = 0)
    (hslot : ∀ j ∈ X, ∀ q : IndexSlot j, slotVertex G ⟨j, q⟩ ∈ U) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      z^(r+2) ∣ ResponseExtension.response G w z (D ∪ X) K R -
        ResponseExtension.response G w z D K R -
        z^(r+1) * ∑ j ∈ X, insertionContribution G w n₀ v j R := by
  classical
  induction X using Finset.induction_on with
  | empty =>
      intro ι _ _ R hR
      simp
  | @insert j X hjX ih =>
      intro ι _ _ R hR
      have hjD : j ∉ D := by
        intro hj
        exact (Finset.disjoint_left.mp hDX) hj (Finset.mem_insert_self j X)
      have hDX' : Disjoint D X :=
        hDX.mono_right (Finset.subset_insert j X)
      have ha' : ∀ k ∈ X, (indexCoefficient w k).snd = 0 :=
        fun k hk => ha k (Finset.mem_insert_of_mem hk)
      have hslot' : ∀ k ∈ X, ∀ q : IndexSlot k, slotVertex G ⟨k, q⟩ ∈ U :=
        fun k hk => hslot k (Finset.mem_insert_of_mem hk)
      have hprev : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (T : ι → V), (∀ x, T x ∈ U) →
          z^(r+2) ∣ ResponseExtension.response G w z (D ∪ X) K T -
            ResponseExtension.response G w z D K T -
            z^(r+1) * ∑ k ∈ X, insertionContribution G w n₀ v k T :=
        ih hDX' ha' hslot' 
      have hjDX : j ∉ D ∪ X := by simp [hjD, hjX]
      have hold : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
          (T : ι → V), (∀ x, T x ∈ U) →
          z^(r+1) ∣ ResponseExtension.response G w z (D ∪ X) K T - z^r*v T := by
        intro ι _ _ T hT
        exact leading_of_response_union_grade (hW T hT) (hprev T hT)
      have hsingle := ResponseExtension.response_insert_grade G w z hjDX K R
        (ha j (Finset.mem_insert_self j X)) r (n₀ R)
        (n₀ (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)) (v R)
        (v (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩))
        (v (prependIndexSlots G j R)) (hM (D ∪ X)) (hN (D ∪ X) R)
        (hN (D ∪ X) (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩))
        (hold R hR)
        (hold (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
          (hslot j (Finset.mem_insert_self j X)))
        (hold (prependIndexSlots G j R) (by
          intro q
          cases q with
          | inl q => exact hslot j (Finset.mem_insert_self j X) q
          | inr x => exact hR x))
      have hadd := dvd_add (hprev R hR) hsingle
      obtain ⟨c, hc⟩ := hadd
      refine ⟨c, ?_⟩
      rw [Finset.union_insert, Finset.sum_insert hjX]
      rw [← hc]
      dsimp only [insertionContribution]
      ring

/-- The response through grade `r` is independent of the adjoined exterior
indices. -/
theorem response_union_leading (G : Network V E) (w : E → DualNumber A) (z : A)
    (D X : Finset (V ⊕ E)) (K : Matrix V V (DualNumber A))
    (U : Set V) (n₀ v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → A) (r : ℕ)
    (hM : ∀ B : Finset (V ⊕ E),
      z ∣ (constant G w (inl z) B K).fst - 1)
    (hN : ∀ (B : Finset (V ⊕ E)) {ι : Type}
      [Fintype ι] [DecidableEq ι] (R : ι → V),
      z ∣ (numerator G w (inl z) B K R).fst - n₀ R)
    (hW : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      z^(r+1) ∣ ResponseExtension.response G w z D K R - z^r*v R)
    (hDX : Disjoint D X)
    (ha : ∀ j ∈ X, (indexCoefficient w j).snd = 0)
    (hslot : ∀ j ∈ X, ∀ q : IndexSlot j, slotVertex G ⟨j, q⟩ ∈ U)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ι → V) (hR : ∀ x, R x ∈ U) :
    z^(r+1) ∣ ResponseExtension.response G w z (D ∪ X) K R - z^r*v R := by
  exact leading_of_response_union_grade (hW R hR)
    (response_union_grade G w z D X K U n₀ v r hM hN hW hDX ha hslot R hR)

private theorem normalized_of_zero_leading {z MD MC WD WC C : A} {r : ℕ}
    (hMD : z ∣ MD - 1) (hMC : z ∣ MC - 1)
    (hWD : z^(r+1) ∣ WD)
    (h : z^(r+2) ∣ WC - WD - z^(r+1)*C) :
    z^(r+2) ∣ MD^2*WC - MC^2*WD - z^(r+1)*C := by
  obtain ⟨m, hm⟩ := hMD
  obtain ⟨c, hc⟩ := hMC
  obtain ⟨b, hb⟩ := hWD
  obtain ⟨d, hd⟩ := h
  refine ⟨MD^2*d + m*(MD+1)*C - (c-m)*(MC+MD)*b, ?_⟩
  rw [sub_eq_iff_eq_add.mp hm, sub_eq_iff_eq_add.mp hc,
    sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp hd), hb]
  rw [pow_succ]
  ring

/-- When the tested external slots have zero leading response, clearing the
normalizers leaves the same finite sum of grade-`r+1` corrections. -/
theorem response_union_normalized_of_zero (G : Network V E)
    (w : E → DualNumber A) (z : A) (D X : Finset (V ⊕ E))
    (K : Matrix V V (DualNumber A)) (U : Set V)
    (n₀ v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → A) (r : ℕ)
    (hM : ∀ B : Finset (V ⊕ E),
      z ∣ (constant G w (inl z) B K).fst - 1)
    (hN : ∀ (B : Finset (V ⊕ E)) {ι : Type}
      [Fintype ι] [DecidableEq ι] (R : ι → V),
      z ∣ (numerator G w (inl z) B K R).fst - n₀ R)
    (hW : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      z^(r+1) ∣ ResponseExtension.response G w z D K R - z^r*v R)
    (hDX : Disjoint D X)
    (ha : ∀ j ∈ X, (indexCoefficient w j).snd = 0)
    (hslot : ∀ j ∈ X, ∀ q : IndexSlot j, slotVertex G ⟨j, q⟩ ∈ U)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ι → V) (hR : ∀ x, R x ∈ U) (hvR : v R = 0) :
    z^(r+2) ∣ (constant G w (inl z) D K).fst^2 *
        ResponseExtension.response G w z (D ∪ X) K R -
      (constant G w (inl z) (D ∪ X) K).fst^2 *
        ResponseExtension.response G w z D K R -
      z^(r+1) * ∑ j ∈ X, (indexCoefficient w j).fst *
        (v (prependIndexSlots G j R) -
          n₀ R * v (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)) := by
  apply normalized_of_zero_leading (hM D) (hM (D ∪ X))
  · simpa only [hvR, mul_zero, sub_zero] using hW R hR
  · have h := response_union_grade G w z D X K U n₀ v r hM hN hW hDX ha hslot R hR
    simpa only [insertionContribution, hvR, mul_zero, add_zero] using h

/-- The constant term of an exterior numerator, as a polynomial. -/
def polynomialMinor {A : Type a} [CommRing A]
    (K : Matrix V V (DualNumber (Polynomial A)))
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) : Polynomial A :=
  Polynomial.C (((K.map WardConstantTerm.dualEvalZero).submatrix R R).det).fst

/-- The actual polynomial normalizer and exterior minors discharge the
constant-term premises of `response_union_grade`. -/
theorem polynomial_response_union_grade {A : Type a} [CommRing A]
    (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D X : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A)))
    (U : Set V) (v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → Polynomial A) (r : ℕ)
    (hW : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      Polynomial.X^(r+1) ∣ ResponseExtension.response G w Polynomial.X D K R -
        Polynomial.X^r*v R)
    (hDX : Disjoint D X)
    (ha : ∀ j ∈ X, (indexCoefficient w j).snd = 0)
    (hslot : ∀ j ∈ X, ∀ q : IndexSlot j, slotVertex G ⟨j, q⟩ ∈ U) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      Polynomial.X^(r+2) ∣ ResponseExtension.response G w Polynomial.X (D ∪ X) K R -
        ResponseExtension.response G w Polynomial.X D K R -
        Polynomial.X^(r+1) * ∑ j ∈ X, insertionContribution G w
          (polynomialMinor K) v j R := by
  apply response_union_grade G w Polynomial.X D X K U _ v r
  · intro B
    exact WardConstantTerm.X_dvd_constant_fst_sub_one G w B K
  · intro B ι _ _ R
    exact WardConstantTerm.X_dvd_numerator_fst_sub_minor G w B K R
  · exact hW
  · exact hDX
  · exact ha
  · exact hslot

/-- Polynomial form of the normalized finite-set comparison when the tested
slot map has zero grade-`r` leading response. -/
theorem polynomial_response_union_normalized_of_zero {A : Type a} [CommRing A]
    (G : Network V E) (w : E → DualNumber (Polynomial A))
    (D X : Finset (V ⊕ E)) (K : Matrix V V (DualNumber (Polynomial A)))
    (U : Set V)
    (v : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], (ι → V) → Polynomial A) (r : ℕ)
    (hW : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (R : ι → V), (∀ x, R x ∈ U) →
      Polynomial.X^(r+1) ∣ ResponseExtension.response G w Polynomial.X D K R -
        Polynomial.X^r*v R)
    (hDX : Disjoint D X)
    (ha : ∀ j ∈ X, (indexCoefficient w j).snd = 0)
    (hslot : ∀ j ∈ X, ∀ q : IndexSlot j, slotVertex G ⟨j, q⟩ ∈ U)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (R : ι → V) (hR : ∀ x, R x ∈ U) (hvR : v R = 0) :
    Polynomial.X^(r+2) ∣ (constant G w (inl Polynomial.X) D K).fst^2 *
        ResponseExtension.response G w Polynomial.X (D ∪ X) K R -
      (constant G w (inl Polynomial.X) (D ∪ X) K).fst^2 *
        ResponseExtension.response G w Polynomial.X D K R -
      Polynomial.X^(r+1) * ∑ j ∈ X, (indexCoefficient w j).fst *
        (v (prependIndexSlots G j R) - polynomialMinor K R *
          v (ι := IndexSlot j) (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)) := by
  apply response_union_normalized_of_zero G w Polynomial.X D X K U
    (polynomialMinor K) v r
  · intro B
    exact WardConstantTerm.X_dvd_constant_fst_sub_one G w B K
  · intro B ι _ _ T
    exact WardConstantTerm.X_dvd_numerator_fst_sub_minor G w B K T
  · exact hW
  · exact hDX
  · exact ha
  · exact hslot
  · exact hR
  · exact hvR

end LargeFugacity.ResponseMany

end
