module

public import LargeFugacity.ForestGrade
public import LargeFugacity.Roadmap
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-bound reflection of forest partition polynomials

The component grading identifies the normalized forest polynomial with the
reversal of the fugacity partition polynomial at the fixed bound `n - 1`.
Weight derivatives are represented by deleting the differentiated labels
from every product, so their reversals have fixed bounds as well.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.ForestReflection

open ForestCorrelations Polynomial
open LargeFugacity ForestGrade

universe u v

variable {V : Type u} {E : Type v}

/-- The ordinary fugacity polynomial `Z_G(w) = Σ_F w^F X^|F|`. -/
def fugacityPartitionPolynomial [Fintype E]
    (G : Network V E) (w : E → ℝ) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
    Polynomial.C (∏ e ∈ F, w e) * Polynomial.X ^ F.card

/-- The component-fugacity generating function `Z(z) = Σ_F z^k(F) w^F`. -/
def fugacityZ [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (z : ℝ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
    z ^ Fintype.card (Component G F) * ∏ e ∈ F, w e

/-- One weight derivative, with the differentiated label removed from each
nonzero product. -/
def fugacityPartitionWeightDerivative [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F),
    Polynomial.C (∏ g ∈ F.erase e, w g) * Polynomial.X ^ (F.card - 1)

/-- Two weight derivatives at distinct labels, represented by edge deletion. -/
def fugacityPartitionWeightDoubleDerivative [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F),
    Polynomial.C (∏ g ∈ (F.erase e).erase f, w g) * Polynomial.X ^ (F.card - 2)

/-- The corresponding derivative of the normalized component polynomial. -/
def normalizedForestWeightDerivative [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F),
    Polynomial.C (∏ g ∈ F.erase e, w g) *
      Polynomial.X ^ (Fintype.card (Component G F) - 1)

/-- The second normalized weight derivative at distinct labels. -/
def normalizedForestWeightDoubleDerivative [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ e ∈ F ∧ f ∈ F),
    Polynomial.C (∏ g ∈ (F.erase e).erase f, w g) *
      Polynomial.X ^ (Fintype.card (Component G F) - 1)

/-- The unnormed Rayleigh numerator `Z_e Z_f - Z Z_ef`. -/
def cernayPolynomial [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) : Polynomial ℝ :=
  fugacityPartitionWeightDerivative G w e * fugacityPartitionWeightDerivative G w f -
    fugacityPartitionPolynomial G w * fugacityPartitionWeightDoubleDerivative G w e f

/-- The normalized Rayleigh numerator `P_e P_f - P P_ef`. -/
def rayleighNumerator [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e f : E) : Polynomial ℝ :=
  normalizedForestWeightDerivative G w e * normalizedForestWeightDerivative G w f -
    normalizedForestPolynomial G w * normalizedForestWeightDoubleDerivative G w e f

private theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (N : ℕ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih, Polynomial.reflect_add]

private theorem component_card_pos (G : Network V E) [Fintype V] (F : Finset E) (e : E) :
    0 < Fintype.card (Component G F) :=
  Fintype.card_pos_iff.mpr ⟨componentOf G F (G.src e)⟩

private theorem forest_card_le [Fintype V] (G : Network V E) (F : Finset E)
    (hForest : IsForest G F) : F.card ≤ Fintype.card V - 1 := by
  have hgrade := card_components_add_card G F hForest
  by_cases hV : Nonempty V
  · have hcomp : 0 < Fintype.card (Component G F) :=
      Fintype.card_pos_iff.mpr ⟨componentOf G F (Classical.arbitrary V)⟩
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    have hE : IsEmpty E := ⟨fun e => G.loopless e (Subsingleton.elim _ _)⟩
    have hF0 : F = ∅ := Finset.eq_empty_of_isEmpty F
    simp [hF0]

/-- The natural degree bound at the fixed reflection parameter `n - 1`. -/
theorem natDegree_fugacityPartitionPolynomial_le [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) :
    (fugacityPartitionPolynomial G w).natDegree ≤ Fintype.card V - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro F hF
  have hForest : IsForest G F := (Finset.mem_filter.mp hF).2
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (forest_card_le G F hForest)

/-- At the fixed bound `n - 1`, reversal is exactly component normalization. -/
theorem reflect_fugacityPartitionPolynomial [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) :
    Polynomial.reflect (Fintype.card V - 1) (fugacityPartitionPolynomial G w) =
      normalizedForestPolynomial G w := by
  unfold fugacityPartitionPolynomial normalizedForestPolynomial
  simp only [reflect_sum, Polynomial.reflect_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro F hF
  have hForest : IsForest G F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hForest
  have hcard := forest_card_le G F hForest
  rw [Polynomial.revAt_le hcard]
  congr 2
  omega

/-- The component generating function satisfies `Z(z) = z^n Z_G(w/z)`. -/
theorem fugacityZ_eq_pow_mul_mass [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {z : ℝ} (hz : z ≠ 0) :
    fugacityZ G w z = z ^ Fintype.card V * mass G (fun e => w e / z) (fun _ => True) := by
  classical
  unfold fugacityZ mass
  simp only [and_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hForest : IsForest G F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hForest
  have hpow : z ^ Fintype.card V / z ^ F.card = z ^ Fintype.card (Component G F) := by
    rw [div_eq_mul_inv, ← pow_sub₀ z hz (show F.card ≤ Fintype.card V by omega)]
    congr 1
    omega
  rw [Finset.prod_div_distrib, Finset.prod_const]
  calc
    z ^ Fintype.card (Component G F) * ∏ e ∈ F, w e =
        (z ^ Fintype.card V / z ^ F.card) * ∏ e ∈ F, w e := by rw [hpow]
    _ = z ^ Fintype.card V * ((∏ e ∈ F, w e) / z ^ F.card) := by ring

/-- Natural degree bound after one weight differentiation. -/
theorem natDegree_fugacityPartitionWeightDerivative_le [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) :
    (fugacityPartitionWeightDerivative G w e).natDegree ≤ Fintype.card V - 2 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hdata.1
  have hcard : 0 < F.card := Finset.card_pos.mpr ⟨e, hdata.2⟩
  have hcomp := component_card_pos G F e
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Natural degree bound after two weight differentiations. -/
theorem natDegree_fugacityPartitionWeightDoubleDerivative_le [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    (fugacityPartitionWeightDoubleDerivative G w e f).natDegree ≤ Fintype.card V - 3 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hdata.1
  have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨e, hdata.2.1, f, hdata.2.2, hef⟩
  have hcomp := component_card_pos G F e
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- The fixed-bound reversal of one weight derivative. -/
theorem reflect_fugacityPartitionWeightDerivative [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) :
    Polynomial.reflect (Fintype.card V - 2) (fugacityPartitionWeightDerivative G w e) =
      normalizedForestWeightDerivative G w e := by
  unfold fugacityPartitionWeightDerivative normalizedForestWeightDerivative
  simp only [reflect_sum, Polynomial.reflect_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hdata.1
  have hcard : 0 < F.card := Finset.card_pos.mpr ⟨e, hdata.2⟩
  have hcomp := component_card_pos G F e
  rw [Polynomial.revAt_le (by omega)]
  congr 2
  omega

/-- The fixed-bound reversal of two weight derivatives. -/
theorem reflect_fugacityPartitionWeightDoubleDerivative [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    Polynomial.reflect (Fintype.card V - 3) (fugacityPartitionWeightDoubleDerivative G w e f) =
      normalizedForestWeightDoubleDerivative G w e f := by
  unfold fugacityPartitionWeightDoubleDerivative normalizedForestWeightDoubleDerivative
  simp only [reflect_sum, Polynomial.reflect_C_mul_X_pow]
  apply Finset.sum_congr rfl
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
  have hgrade := card_components_add_card G F hdata.1
  have hcard : 1 < F.card := Finset.one_lt_card.mpr ⟨e, hdata.2.1, f, hdata.2.2, hef⟩
  have hcomp := component_card_pos G F e
  rw [Polynomial.revAt_le (by omega)]
  congr 2
  omega

/-- The normalized Rayleigh numerator is the reversal of the unnormed one at
exactly `2n - 4`. -/
theorem reflect_cernayPolynomial [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    Polynomial.reflect (2 * Fintype.card V - 4) (cernayPolynomial G w e f) =
      rayleighNumerator G w e f := by
  rw [cernayPolynomial, rayleighNumerator, Polynomial.reflect_sub]
  rw [show 2 * Fintype.card V - 4 =
    (Fintype.card V - 2) + (Fintype.card V - 2) by omega]
  rw [Polynomial.reflect_mul _ _
    (natDegree_fugacityPartitionWeightDerivative_le G w e)
    (natDegree_fugacityPartitionWeightDerivative_le G w f)]
  simp only [reflect_fugacityPartitionWeightDerivative]
  by_cases hn : 3 ≤ Fintype.card V
  · rw [show (Fintype.card V - 2) + (Fintype.card V - 2) =
      (Fintype.card V - 1) + (Fintype.card V - 3) by omega]
    rw [Polynomial.reflect_mul _ _
      (natDegree_fugacityPartitionPolynomial_le G w)
      (natDegree_fugacityPartitionWeightDoubleDerivative_le G w hef)]
    simp only [reflect_fugacityPartitionPolynomial,
      reflect_fugacityPartitionWeightDoubleDerivative G w hef]
  · have hnpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.src e⟩
    by_cases hn2 : Fintype.card V = 2
    · have hzero : fugacityPartitionWeightDoubleDerivative G w e f = 0 := by
        unfold fugacityPartitionWeightDoubleDerivative
        apply Finset.sum_eq_zero
        intro F hF
        have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
        have hcard : 1 < F.card :=
          Finset.one_lt_card.mpr ⟨e, hdata.2.1, f, hdata.2.2, hef⟩
        have hle := forest_card_le G F hdata.1
        omega
      have hzeroN : normalizedForestWeightDoubleDerivative G w e f = 0 := by
        unfold normalizedForestWeightDoubleDerivative
        apply Finset.sum_eq_zero
        intro F hF
        have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
        have hcard : 1 < F.card :=
          Finset.one_lt_card.mpr ⟨e, hdata.2.1, f, hdata.2.2, hef⟩
        have hle := forest_card_le G F hdata.1
        omega
      simp [hzero, hzeroN]
    · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact (G.loopless e (Subsingleton.elim _ _)).elim

/-- The fixed Rayleigh degree bound. -/
theorem natDegree_cernayPolynomial_le [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    (cernayPolynomial G w e f).natDegree ≤ 2 * Fintype.card V - 4 := by
  rw [cernayPolynomial]
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_mul_le).trans (by
      have he := natDegree_fugacityPartitionWeightDerivative_le G w e
      have hf := natDegree_fugacityPartitionWeightDerivative_le G w f
      omega)
  · by_cases hn : 3 ≤ Fintype.card V
    · exact (Polynomial.natDegree_mul_le).trans (by
        have hZ := natDegree_fugacityPartitionPolynomial_le G w
        have hD := natDegree_fugacityPartitionWeightDoubleDerivative_le G w hef
        omega)
    · by_cases hn2 : Fintype.card V = 2
      · have hzero : fugacityPartitionWeightDoubleDerivative G w e f = 0 := by
          unfold fugacityPartitionWeightDoubleDerivative
          apply Finset.sum_eq_zero
          intro F hF
          have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
          have hcard : 1 < F.card :=
            Finset.one_lt_card.mpr ⟨e, hdata.2.1, f, hdata.2.2, hef⟩
          have hle := forest_card_le G F hdata.1
          omega
        simp [hzero]
      · have hnpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.src e⟩
        have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact (G.loopless e (Subsingleton.elim _ _)).elim

private theorem prod_erase_eq_update_prod (w : E → ℝ) (e : E) {F : Finset E}
    (he : e ∈ F) :
    (∏ g ∈ F.erase e, w g) = ∏ g ∈ F, Function.update w e 1 g := by
  rw [← Finset.mul_prod_erase F (Function.update w e 1) he]
  simp only [Function.update_self, one_mul]
  apply Finset.prod_congr rfl
  intro g hg
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]

private theorem prod_erase_two_eq_update_prod (w : E → ℝ) {e f : E} (hef : e ≠ f)
    {F : Finset E} (he : e ∈ F) (hf : f ∈ F) :
    (∏ g ∈ (F.erase e).erase f, w g) =
      ∏ g ∈ F, Function.update (Function.update w e 1) f 1 g := by
  let unit := Function.update (Function.update w e 1) f 1
  have hef' : e ∈ F.erase f := Finset.mem_erase.mpr ⟨hef, he⟩
  rw [Finset.erase_right_comm]
  change (∏ g ∈ (F.erase f).erase e, w g) = ∏ g ∈ F, unit g
  rw [← Finset.mul_prod_erase F unit hf,
    ← Finset.mul_prod_erase (F.erase f) unit hef']
  simp only [unit, Function.update_self, Function.update_of_ne hef, one_mul]
  apply Finset.prod_congr rfl
  intro g hg
  have hge : g ≠ e := Finset.ne_of_mem_erase hg
  have hgf : g ≠ f := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hg)
  rw [Function.update_of_ne hgf, Function.update_of_ne hge]

/-- Evaluation of the partition polynomial gives the total mass at scaled
weights. -/
theorem fugacityPartitionPolynomial_eval [Fintype E]
    (G : Network V E) (w : E → ℝ) (t : ℝ) :
    (fugacityPartitionPolynomial G w).eval t =
      mass G (fun e => t * w e) (fun _ => True) := by
  classical
  unfold fugacityPartitionPolynomial mass
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, and_true]
  apply Finset.sum_congr rfl
  intro F hF
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- Evaluation at one gives the sector mass of forests containing the mark. -/
theorem fugacityPartitionWeightDerivative_eval_one [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) :
    (fugacityPartitionWeightDerivative G w e).eval 1 =
      mass G (Function.update w e 1) (fun F => e ∈ F) := by
  classical
  unfold fugacityPartitionWeightDerivative mass
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro F hF
  exact prod_erase_eq_update_prod w e (Finset.mem_filter.mp hF).2.2

/-- Evaluation at one gives the mass in the two-mark inclusion sector. -/
theorem fugacityPartitionWeightDoubleDerivative_eval_one [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) :
    (fugacityPartitionWeightDoubleDerivative G w e f).eval 1 =
      mass G (Function.update (Function.update w e 1) f 1)
        (fun F => e ∈ F ∧ f ∈ F) := by
  classical
  unfold fugacityPartitionWeightDoubleDerivative mass
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
  exact prod_erase_two_eq_update_prod w hef hdata.2.1 hdata.2.2

/-- Scaling the weights by `t` is evaluation of the differentiated polynomial
at `t`. -/
theorem fugacityPartitionWeightDerivative_eval_smul [Fintype E]
    (G : Network V E) (w : E → ℝ) (e : E) (t : ℝ) :
    (fugacityPartitionWeightDerivative G w e).eval t =
      (fugacityPartitionWeightDerivative G (fun g => t * w g) e).eval 1 := by
  classical
  unfold fugacityPartitionWeightDerivative
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro F hF
  have he : e ∈ F := (Finset.mem_filter.mp hF).2.2
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem he]
  ring

/-- The analogous evaluation identity for the second weight derivative. -/
theorem fugacityPartitionWeightDoubleDerivative_eval_smul [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) (t : ℝ) :
    (fugacityPartitionWeightDoubleDerivative G w e f).eval t =
      (fugacityPartitionWeightDoubleDerivative G (fun g => t * w g) e f).eval 1 := by
  classical
  unfold fugacityPartitionWeightDoubleDerivative
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro F hF
  have hdata : IsForest G F ∧ e ∈ F ∧ f ∈ F := (Finset.mem_filter.mp hF).2
  have hfe : f ∈ F.erase e := Finset.mem_erase.mpr ⟨hef.symm, hdata.2.2⟩
  have hcard : ((F.erase e).erase f).card = F.card - 2 := by
    rw [Finset.card_erase_of_mem hfe, Finset.card_erase_of_mem hdata.2.1]
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_const, hcard]
  ring

/-- Evaluation of the Rayleigh numerator at scaled weights. -/
theorem cernayPolynomial_eval_smul [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) (t : ℝ) :
    (cernayPolynomial G w e f).eval t =
      (cernayPolynomial G (fun g => t * w g) e f).eval 1 := by
  unfold cernayPolynomial
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]
  rw [fugacityPartitionWeightDerivative_eval_smul G w e t,
    fugacityPartitionWeightDerivative_eval_smul G w f t,
    fugacityPartitionWeightDoubleDerivative_eval_smul G w hef t,
    fugacityPartitionPolynomial_eval G w t,
    fugacityPartitionPolynomial_eval G (fun g => t * w g) 1]
  simp only [one_mul]

/-- Reversing the normalized partition polynomial at `t⁻¹` and clearing its
fixed degree gives the mass at weights `t * w`. -/
theorem normalizedForestPolynomial_eval_inv_mul_pow [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {t : ℝ} (ht : t ≠ 0) :
    (normalizedForestPolynomial G w).eval t⁻¹ * t ^ (Fintype.card V - 1) =
      mass G (fun e => t * w e) (fun _ => True) := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) t (Fintype.card V - 1)
    (fugacityPartitionPolynomial G w) (natDegree_fugacityPartitionPolynomial_le G w)
  rw [reflect_fugacityPartitionPolynomial] at h
  simpa only [Polynomial.eval₂_id, invOf_eq_inv, fugacityPartitionPolynomial_eval] using h

/-- The same substitution for the Rayleigh numerator at its fixed degree. -/
theorem rayleighNumerator_eval_inv_mul_pow [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f : E} (hef : e ≠ f) {t : ℝ} (ht : t ≠ 0) :
    (rayleighNumerator G w e f).eval t⁻¹ * t ^ (2 * Fintype.card V - 4) =
      (cernayPolynomial G (fun g => t * w g) e f).eval 1 := by
  let _ : Invertible t := invertibleOfNonzero ht
  have h := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) t
    (2 * Fintype.card V - 4) (cernayPolynomial G w e f)
    (natDegree_cernayPolynomial_le G w hef)
  rw [reflect_cernayPolynomial G w hef] at h
  simp only [Polynomial.eval₂_id] at h
  rw [cernayPolynomial_eval_smul G w hef t] at h
  simpa only [invOf_eq_inv] using h

end LargeFugacity.ForestReflection

end
