module

public import LargeFugacity.CovarianceBridge
public import LargeFugacity.ThresholdAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The four forest sectors in Corollary 5.4

The marked weights are removed from the sector polynomials.  Thus `A`, `B`,
`C` and `D` below are polynomials in the common fugacity of the unmarked
edges, exactly as in `cor:threshold`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.ThresholdSectors

open ForestCorrelations Polynomial
open LargeFugacity LargeFugacity.ForestReflection LargeFugacity.ForestGrade

universe u v

variable {V : Type u} {E : Type v}

/-- Forests containing neither marked edge. -/
def sectorNone [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ[X] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∉ F ∧ f ∉ F),
    Polynomial.C (∏ g ∈ F, w g) * Polynomial.X ^ F.card

/-- Forests containing `e` but not `f`, with the weight of `e` removed. -/
def sectorLeft [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ[X] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F ∧ f ∉ F),
    Polynomial.C (∏ g ∈ F.erase e, w g) * Polynomial.X ^ (F.card - 1)

/-- Forests containing `f` but not `e`, with the weight of `f` removed. -/
def sectorRight [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ[X] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∉ F ∧ f ∈ F),
    Polynomial.C (∏ g ∈ F.erase f, w g) * Polynomial.X ^ (F.card - 1)

/-- Forests containing both marked edges, with both marked weights removed. -/
def sectorBoth [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ[X] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F),
    Polynomial.C (∏ g ∈ (F.erase e).erase f, w g) * Polynomial.X ^ (F.card - 2)

/-- The product in `P_*`, over all unmarked edge labels. -/
def unmarkedWeightProduct [Fintype E] (w : E → ℝ) (e f : E) : ℝ :=
  ∏ g ∈ (Finset.univ.erase e).erase f, (1 + w g)

private theorem forest_of_subset (G : Network V E) {F K : Finset E}
    (hsub : F ⊆ K) (hK : IsForest G K) : IsForest G F := by
  intro g hg hbad
  apply hK g (hsub hg)
  exact conn_mono G (fun j hj => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hj).1, hsub (Finset.mem_erase.mp hj).2⟩) hbad

set_option backward.isDefEq.respectTransparency false in
private theorem sum_four_sectors [Fintype E] (G : Network V E) (e f : E)
    (a : Finset E → ℝ[X]) :
    (∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G), a F) =
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∉ F ∧ f ∉ F), a F) +
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∈ F ∧ f ∉ F), a F) +
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∉ F ∧ f ∈ F), a F) +
      ∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F), a F := by
  let S := (Finset.univ : Finset E).powerset.filter (IsForest G)
  have h₁ := Finset.sum_filter_add_sum_filter_not S (fun F => e ∈ F) a
  have h₂ := Finset.sum_filter_add_sum_filter_not (S.filter (fun F => e ∈ F))
    (fun F => f ∈ F) a
  have h₃ := Finset.sum_filter_add_sum_filter_not (S.filter (fun F => ¬e ∈ F))
    (fun F => f ∈ F) a
  change (∑ F ∈ S, a F) = _
  rw [← h₁, ← h₂, ← h₃]
  simp only [S, Finset.filter_filter, and_assoc]
  ac_rfl

private theorem prod_term_mul_mark (w : E → ℝ) {S : Finset E} {g : E} (hg : g ∈ S) :
    Polynomial.C (∏ j ∈ S, w j) * Polynomial.X ^ S.card =
      (Polynomial.C (w g) * Polynomial.X) *
        (Polynomial.C (∏ j ∈ S.erase g, w j) * Polynomial.X ^ (S.card - 1)) := by
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨g, hg⟩
  have hpow : (Polynomial.X : ℝ[X]) ^ S.card =
      Polynomial.X * Polynomial.X ^ (S.card - 1) := by
    calc
      Polynomial.X ^ S.card = Polynomial.X ^ ((S.card - 1) + 1) := by congr 1; omega
      _ = Polynomial.X ^ (S.card - 1) * Polynomial.X := pow_succ _ _
      _ = Polynomial.X * Polynomial.X ^ (S.card - 1) := mul_comm _ _
  rw [← Finset.mul_prod_erase S w hg, Polynomial.C_mul, hpow]
  ring

private theorem prod_term_mul_two_marks (w : E → ℝ) {S : Finset E} {e f : E}
    (hef : e ≠ f) (he : e ∈ S) (hf : f ∈ S) :
    Polynomial.C (∏ j ∈ S, w j) * Polynomial.X ^ S.card =
      (Polynomial.C (w e) * Polynomial.C (w f) * Polynomial.X ^ 2) *
        (Polynomial.C (∏ j ∈ (S.erase e).erase f, w j) *
          Polynomial.X ^ (S.card - 2)) := by
  have hcard : 1 < S.card := Finset.one_lt_card.mpr ⟨e, he, f, hf, hef⟩
  have hf' : f ∈ S.erase e := Finset.mem_erase.mpr ⟨hef.symm, hf⟩
  have hprod : (∏ j ∈ S, w j) = w e * w f * ∏ j ∈ (S.erase e).erase f, w j := by
    calc
      (∏ j ∈ S, w j) = w e * ∏ j ∈ S.erase e, w j :=
        (Finset.mul_prod_erase S w he).symm
      _ = w e * (w f * ∏ j ∈ (S.erase e).erase f, w j) := by
        rw [Finset.mul_prod_erase (S.erase e) w hf']
      _ = w e * w f * ∏ j ∈ (S.erase e).erase f, w j := by ring
  have hpow : (Polynomial.X : ℝ[X]) ^ S.card =
      Polynomial.X ^ 2 * Polynomial.X ^ (S.card - 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hprod]
  simp only [Polynomial.C_mul]
  rw [hpow]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Expansion of the fugacity partition polynomial into its four marked sectors. -/
theorem fugacityPartitionPolynomial_eq_sectors [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    fugacityPartitionPolynomial G w = sectorNone G w e f +
      Polynomial.C (w e) * Polynomial.X * sectorLeft G w e f +
      Polynomial.C (w f) * Polynomial.X * sectorRight G w e f +
      Polynomial.C (w e) * Polynomial.C (w f) * Polynomial.X ^ 2 * sectorBoth G w e f := by
  let term : Finset E → ℝ[X] := fun F =>
    Polynomial.C (∏ g ∈ F, w g) * Polynomial.X ^ F.card
  have hleft :
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∈ F ∧ f ∉ F), term F) =
        Polynomial.C (w e) * Polynomial.X * sectorLeft G w e f := by
    unfold sectorLeft
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    exact prod_term_mul_mark w (Finset.mem_filter.mp hF).2.2.1
  have hright :
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∉ F ∧ f ∈ F), term F) =
        Polynomial.C (w f) * Polynomial.X * sectorRight G w e f := by
    unfold sectorRight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    exact prod_term_mul_mark w (Finset.mem_filter.mp hF).2.2.2
  have hboth :
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F), term F) =
        (Polynomial.C (w e) * Polynomial.C (w f) * Polynomial.X ^ 2) *
          sectorBoth G w e f := by
    unfold sectorBoth
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    exact prod_term_mul_two_marks w hef (Finset.mem_filter.mp hF).2.2.1
      (Finset.mem_filter.mp hF).2.2.2
  unfold fugacityPartitionPolynomial
  change (∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G), term F) = _
  rw [sum_four_sectors G e f term]
  rw [hleft, hright, hboth]
  unfold sectorNone
  ac_rfl

set_option backward.isDefEq.respectTransparency false in
/-- One marked weight derivative splits according to the other mark. -/
theorem weightDerivative_eq_sectors [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    fugacityPartitionWeightDerivative G w e = sectorLeft G w e f +
      Polynomial.C (w f) * Polynomial.X * sectorBoth G w e f := by
  let term : Finset E → ℝ[X] := fun F =>
    Polynomial.C (∏ g ∈ F.erase e, w g) * Polynomial.X ^ (F.card - 1)
  have hboth :
      (∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => (IsForest G F ∧ e ∈ F) ∧ f ∈ F), term F) =
        Polynomial.C (w f) * Polynomial.X * sectorBoth G w e f := by
    rw [show (Finset.univ : Finset E).powerset.filter
        (fun F => (IsForest G F ∧ e ∈ F) ∧ f ∈ F) =
      (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F) by
      ext F
      simp only [Finset.mem_filter]
      tauto]
    unfold sectorBoth
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F hF
    have hdata := (Finset.mem_filter.mp hF).2
    have hcard : (F.erase e).card - 1 = F.card - 2 := by
      rw [Finset.card_erase_of_mem hdata.2.1]
      omega
    rw [← hcard]
    change Polynomial.C (∏ g ∈ F.erase e, w g) * Polynomial.X ^ (F.card - 1) = _
    rw [show F.card - 1 = (F.erase e).card by rw [Finset.card_erase_of_mem hdata.2.1]]
    exact prod_term_mul_mark w (Finset.mem_erase.mpr ⟨hef.symm, hdata.2.2⟩)
  let S := (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ e ∈ F)
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun F => f ∈ F) term
  unfold fugacityPartitionWeightDerivative
  change (∑ F ∈ S, term F) = _
  rw [← hsplit]
  simp only [S, Finset.filter_filter]
  change _ + _ = sectorLeft G w e f + _
  rw [hboth, add_comm]
  unfold sectorLeft
  congr 1
  apply Finset.sum_congr
  · ext F
    simp only [Finset.mem_filter, Finset.mem_powerset]
    tauto
  · intros
    rfl

/-- The double marked weight derivative is the both-marks sector. -/
theorem weightDoubleDerivative_eq_sectorBoth [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) :
    fugacityPartitionWeightDoubleDerivative G w e f = sectorBoth G w e f := rfl

/-- The four actual marked sectors realize `ForestReflection.cernayPolynomial`. -/
theorem sector_determinant_eq_cernayPolynomial [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    sectorLeft G w e f * sectorRight G w e f -
        sectorNone G w e f * sectorBoth G w e f =
      cernayPolynomial G w e f := by
  rw [cernayPolynomial, weightDerivative_eq_sectors G w hef,
    weightDerivative_eq_sectors G w hef.symm, fugacityPartitionPolynomial_eq_sectors G w hef,
    weightDoubleDerivative_eq_sectorBoth]
  have hright : sectorLeft G w f e = sectorRight G w e f := by
    unfold sectorLeft sectorRight
    apply Finset.sum_congr
    · ext F
      simp only [Finset.mem_filter, Finset.mem_powerset]
      tauto
    · intros
      rfl
  have hboth : sectorBoth G w f e = sectorBoth G w e f := by
    unfold sectorBoth
    apply Finset.sum_congr
    · ext F
      simp only [Finset.mem_filter, Finset.mem_powerset]
      tauto
    · intro F hF
      rw [Finset.erase_right_comm]
  rw [hright, hboth]
  ring

private theorem coeff_weighted_sum_nonneg [Fintype E] (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (s : Finset (Finset E)) (r : Finset E → Finset E)
    (d : Finset E → ℕ) (n : ℕ) :
    0 ≤ (∑ F ∈ s, Polynomial.C (∏ g ∈ r F, w g) * Polynomial.X ^ d F).coeff n := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply Finset.sum_nonneg
  intro F hF
  by_cases h : n = d F
  · simp only [h, ite_true]
    exact Finset.prod_nonneg fun g _ => hw g
  · simp only [h, ite_false, le_refl]

/-- Every sector has nonnegative coefficients for nonnegative edge weights. -/
theorem sectorNone_coeff_nonneg [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (e f : E) (n : ℕ) :
    0 ≤ (sectorNone G w e f).coeff n := by
  unfold sectorNone
  exact coeff_weighted_sum_nonneg w hw _ _ _ n

/-- The left-marked sector has nonnegative coefficients. -/
theorem sectorLeft_coeff_nonneg [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (e f : E) (n : ℕ) :
    0 ≤ (sectorLeft G w e f).coeff n := by
  unfold sectorLeft
  exact coeff_weighted_sum_nonneg w hw _ _ _ n

/-- The right-marked sector has nonnegative coefficients. -/
theorem sectorRight_coeff_nonneg [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (e f : E) (n : ℕ) :
    0 ≤ (sectorRight G w e f).coeff n := by
  unfold sectorRight
  exact coeff_weighted_sum_nonneg w hw _ _ _ n

/-- The both-marked sector has nonnegative coefficients. -/
theorem sectorBoth_coeff_nonneg [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) (e f : E) (n : ℕ) :
    0 ≤ (sectorBoth G w e f).coeff n := by
  unfold sectorBoth
  exact coeff_weighted_sum_nonneg w hw _ _ _ n

/-- Deleting both marks bounds `D` by `A` coefficientwise. -/
theorem sectorBoth_coeff_le_sectorNone [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (n : ℕ) :
    (sectorBoth G w e f).coeff n ≤ (sectorNone G w e f).coeff n := by
  unfold sectorBoth sectorNone
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_le_sum_of_injOn (fun F => (F.erase e).erase f)
  · intro F hF K hK hEq
    have hFdata := (Finset.mem_filter.mp hF).2.2
    have hKdata := (Finset.mem_filter.mp hK).2.2
    have hfF : f ∈ F.erase e := Finset.mem_erase.mpr ⟨hef.symm, hFdata.2⟩
    have hfK : f ∈ K.erase e := Finset.mem_erase.mpr ⟨hef.symm, hKdata.2⟩
    exact Finset.erase_injOn' e hFdata.1 hKdata.1 (Finset.erase_injOn' f hfF hfK hEq)
  · intro K hK
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hK
    have hdata := (Finset.mem_filter.mp hF).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_, ?_⟩
    · exact forest_of_subset G (Finset.erase_subset _ _ |>.trans (Finset.erase_subset _ _)) hdata.1
    · exact fun hf => (Finset.notMem_erase _ _) (Finset.mem_of_mem_erase hf)
    · exact fun he => (Finset.notMem_erase _ _) he
  · intro F hF
    have hdata := (Finset.mem_filter.mp hF).2.2
    have hf : f ∈ F.erase e := Finset.mem_erase.mpr ⟨hef.symm, hdata.2⟩
    have hcard : ((F.erase e).erase f).card = F.card - 2 := by
      rw [Finset.card_erase_of_mem hf, Finset.card_erase_of_mem hdata.1]
      omega
    rw [hcard]
  · intro F hF hnot
    exact (by
      by_cases h : n = F.card
      · simp only [h, Polynomial.coeff_C_mul_X_pow, ite_true]
        exact Finset.prod_nonneg fun g _ => hw g
      · simp only [Polynomial.coeff_C_mul_X_pow, h, ite_false, le_refl])

/-- Deleting `f` bounds `D` by `B` coefficientwise. -/
theorem sectorBoth_coeff_le_sectorLeft [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (n : ℕ) :
    (sectorBoth G w e f).coeff n ≤ (sectorLeft G w e f).coeff n := by
  unfold sectorBoth sectorLeft
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_le_sum_of_injOn (fun F => F.erase f)
  · intro F hF K hK hEq
    have hFdata := (Finset.mem_filter.mp hF).2.2
    have hKdata := (Finset.mem_filter.mp hK).2.2
    exact Finset.erase_injOn' f hFdata.2 hKdata.2 hEq
  · intro K hK
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hK
    have hdata := (Finset.mem_filter.mp hF).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      forest_of_subset G (Finset.erase_subset _ _) hdata.1, ?_, Finset.notMem_erase _ _⟩
    exact Finset.mem_erase.mpr ⟨hef, hdata.2.1⟩
  · intro F hF
    have hdata := (Finset.mem_filter.mp hF).2.2
    rw [Finset.erase_right_comm, Finset.card_erase_of_mem hdata.2,
      show F.card - 1 - 1 = F.card - 2 by omega]
  · intro F hF hnot
    exact (by
      by_cases h : n = F.card - 1
      · simp only [h, Polynomial.coeff_C_mul_X_pow, ite_true]
        exact Finset.prod_nonneg fun g _ => hw g
      · simp only [Polynomial.coeff_C_mul_X_pow, h, ite_false, le_refl])

/-- Deleting `e` bounds `D` by `C` coefficientwise. -/
theorem sectorBoth_coeff_le_sectorRight [Fintype E] (G : Network V E) (w : E → ℝ)
    (hw : ∀ g, 0 ≤ w g) {e f : E} (hef : e ≠ f) (n : ℕ) :
    (sectorBoth G w e f).coeff n ≤ (sectorRight G w e f).coeff n := by
  unfold sectorBoth sectorRight
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_le_sum_of_injOn (fun F => F.erase e)
  · intro F hF K hK hEq
    have hFdata := (Finset.mem_filter.mp hF).2.2
    have hKdata := (Finset.mem_filter.mp hK).2.2
    exact Finset.erase_injOn' e hFdata.1 hKdata.1 hEq
  · intro K hK
    obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hK
    have hdata := (Finset.mem_filter.mp hF).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      forest_of_subset G (Finset.erase_subset _ _) hdata.1, Finset.notMem_erase _ _, ?_⟩
    exact Finset.mem_erase.mpr ⟨hef.symm, hdata.2.2⟩
  · intro F hF
    have hdata := (Finset.mem_filter.mp hF).2.2
    rw [Finset.card_erase_of_mem hdata.1,
      show F.card - 1 - 1 = F.card - 2 by omega]
  · intro F hF hnot
    exact (by
      by_cases h : n = F.card - 1
      · simp only [h, Polynomial.coeff_C_mul_X_pow, ite_true]
        exact Finset.prod_nonneg fun g _ => hw g
      · simp only [Polynomial.coeff_C_mul_X_pow, h, ite_false, le_refl])

/-- At fugacity one, `A` is bounded by the product over all unmarked subsets. -/
theorem sectorNone_eval_one_le_unmarkedWeightProduct [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ g, 0 ≤ w g) (e f : E) :
    (sectorNone G w e f).eval 1 ≤ unmarkedWeightProduct w e f := by
  let O := (Finset.univ.erase e).erase f
  have hsubset : (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∉ F ∧ f ∉ F) ⊆ O.powerset := by
    intro F hF
    have hdata := Finset.mem_filter.mp hF
    apply Finset.mem_powerset.mpr
    intro g hg
    have hgU := Finset.mem_powerset.mp hdata.1 hg
    exact Finset.mem_erase.mpr ⟨fun hgf => hdata.2.2.2 (hgf ▸ hg),
      Finset.mem_erase.mpr ⟨fun hge => hdata.2.2.1 (hge ▸ hg), hgU⟩⟩
  unfold sectorNone unmarkedWeightProduct
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  change (∑ F ∈ (Finset.univ : Finset E).powerset.filter
    (fun F => IsForest G F ∧ e ∉ F ∧ f ∉ F), ∏ g ∈ F, w g) ≤ _
  calc
    _ ≤ ∑ F ∈ O.powerset, ∏ g ∈ F, w g :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset
        (fun F _ _ => Finset.prod_nonneg fun g _ => hw g)
    _ = ∏ g ∈ O, (1 + w g) := (Finset.prod_one_add (f := w) O).symm

variable {V₀ E₀ : Type}

/-- **Corollary 5.4.** On a connected block, the actual first nonzero grade of
its Rayleigh numerator gives strict negative covariance above the explicit
threshold.  No covariance sign is assumed in the hypotheses. -/
theorem scaledCov_neg_of_threshold_of_first_grade [Fintype V₀] [Fintype E₀] [Nonempty V₀]
    (G : Network V₀ E₀) (_hG : ∀ x y, Conn G Finset.univ x y)
    (w : E₀ → ℝ) (hw : ∀ g, 0 < w g) {e f : E₀} (hef : e ≠ f) {m : ℕ}
    (hgrade : ∀ d < m, (rayleighNumerator G w e f).coeff d = 0)
    (hHm : 0 < (rayleighNumerator G w e f).coeff m) {t : ℝ}
    (ht : max 1 (unmarkedWeightProduct w e f ^ 2 /
      (4 * (rayleighNumerator G w e f).coeff m)) < t) :
    scaledCov G w e f t < 0 := by
  let N := 2 * Fintype.card V₀ - 4
  let R := rayleighNumerator G w e f
  let C := cernayPolynomial G w e f
  have ht0 : 0 < t := zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  have href : Polynomial.reflect N C = R := reflect_cernayPolynomial G w hef
  have hCdeg : C.natDegree ≤ N := natDegree_cernayPolynomial_le G w hef
  have hRdeg : R.natDegree ≤ N := by
    rw [← href]
    exact Polynomial.natDegree_reflect_le.trans (max_le le_rfl hCdeg)
  have hmn : m ≤ N := by
    by_contra h
    have hN : N < m := Nat.lt_of_not_ge h
    exact (ne_of_gt hHm) (Polynomial.coeff_eq_zero_of_natDegree_lt (hRdeg.trans_lt hN))
  have hlead : C.coeff (N - m) = R.coeff m := by
    rw [← href, Polynomial.coeff_reflect, Polynomial.revAt_le hmn]
  have hdeg : ∀ k, N - m < k → C.coeff k = 0 := by
    intro k hk
    by_cases hNk : N < k
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hCdeg.trans_lt hNk)
    · have hkN : k ≤ N := Nat.le_of_not_gt hNk
      have hz := hgrade (N - k) (by omega)
      change R.coeff (N - k) = 0 at hz
      rw [← href, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le N k)] at hz
      rwa [show N - (N - k) = k by omega] at hz
  have hlead' : (sectorLeft G w e f * sectorRight G w e f -
      sectorNone G w e f * sectorBoth G w e f).coeff (N - m) = R.coeff m := by
    rw [sector_determinant_eq_cernayPolynomial G w hef]
    exact hlead
  have hdeg' : ∀ k, N - m < k → (sectorLeft G w e f * sectorRight G w e f -
      sectorNone G w e f * sectorBoth G w e f).coeff k = 0 := by
    intro k hk
    rw [sector_determinant_eq_cernayPolynomial G w hef]
    exact hdeg k hk
  have hCpos : 0 < C.eval t := by
    have h := LargeFugacity.ThresholdAlgebra.cor_threshold_eval_pos
      (a := sectorNone G w e f) (b := sectorLeft G w e f)
      (c := sectorRight G w e f) (d := sectorBoth G w e f)
      N m (R.coeff m) (unmarkedWeightProduct w e f) t
      (sectorNone_coeff_nonneg G w (fun g => (hw g).le) e f)
      (sectorLeft_coeff_nonneg G w (fun g => (hw g).le) e f)
      (sectorRight_coeff_nonneg G w (fun g => (hw g).le) e f)
      (sectorBoth_coeff_nonneg G w (fun g => (hw g).le) e f)
      (sectorBoth_coeff_le_sectorNone G w (fun g => (hw g).le) hef)
      (sectorBoth_coeff_le_sectorLeft G w (fun g => (hw g).le) hef)
      (sectorBoth_coeff_le_sectorRight G w (fun g => (hw g).le) hef)
      hmn hlead' hHm hdeg' (sectorNone_eval_one_le_unmarkedWeightProduct G w
        (fun g => (hw g).le) e f) ht
    rwa [sector_determinant_eq_cernayPolynomial G w hef] at h
  have hprod : 0 < R.eval t⁻¹ * t ^ N := by
    rw [show R = rayleighNumerator G w e f from rfl,
      rayleighNumerator_eval_inv_mul_pow G w hef ht0.ne']
    rw [← cernayPolynomial_eval_smul G w hef t]
    exact hCpos
  have hRpos : 0 < R.eval t⁻¹ := pos_of_mul_pos_left hprod (pow_pos ht0 N).le
  have hmass : 0 < mass G (fun g => t * w g) (fun _ => True) :=
    total_mass_pos G _ fun g => (mul_pos ht0 (hw g)).le
  have hPprod : 0 < (normalizedForestPolynomial G w).eval t⁻¹ * t ^ (Fintype.card V₀ - 1) := by
    rw [normalizedForestPolynomial_eval_inv_mul_pow G w ht0.ne']
    exact hmass
  have hPpos : 0 < (normalizedForestPolynomial G w).eval t⁻¹ :=
    pos_of_mul_pos_left hPprod (pow_pos ht0 _).le
  rw [CovarianceBridge.scaledCov_eq_normalized_rayleigh G w hw hef ht0]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos (hw e) (hw f))) hRpos)
    (sq_pos_of_pos hPpos)

end LargeFugacity.ThresholdSectors

end
