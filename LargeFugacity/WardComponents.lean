module

public import LargeFugacity.ForestGrade
public import LargeFugacity.Scaling
public import ForestCorrelations.Kernel.Diagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Component evaluation for the forest half of Lemma 3.1

The matrix `E_o + s E_v + z I` becomes a diagonal point mass after the
translation used by `scaledForest`.  Its component determinants therefore
have only one or two nontrivial factors.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.WardComponents

open ForestCorrelations
open Polynomial

universe u v

variable {V : Type u} {E : Type v} [Fintype V] [DecidableEq V]
variable (G : Network V E) (F : Finset E)

/-- The diagonal point masses left after translating `E_o+sE_v+zI`. -/
def vertexLoad (o v : V) (z s : ℝ) (i : V) : ℝ :=
  (if i = o then z⁻¹ else 0) + if i = v then s * z⁻¹ else 0

/-- The unscaled matrix at which the Ward numerator is evaluated. -/
def probeMatrix (o v : V) (z s : ℝ) : Matrix V V ℝ :=
  Matrix.single o o 1 + s • Matrix.single v v 1 + z • (1 : Matrix V V ℝ)

omit [Fintype V] in
/-- Scaling and translation reduce the probe matrix to the two point masses. -/
theorem scaled_probeMatrix (o v : V) (z s : ℝ) (hz : z ≠ 0) :
    z⁻¹ • probeMatrix o v z s - 1 =
      Matrix.diagonal (vertexLoad o v z s) := by
  simp only [probeMatrix, smul_add, smul_smul]
  rw [inv_mul_cancel₀ hz, one_smul, add_sub_cancel_right]
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hio : i = o
    · subst i
      by_cases hiv : o = v
      · simp [vertexLoad, Matrix.single, Matrix.diagonal, hiv]
        ring
      · simp [vertexLoad, Matrix.single, Matrix.diagonal, hiv, Ne.symm hiv]
    · by_cases hiv : i = v
      · subst i
        simp [vertexLoad, Matrix.single, Matrix.diagonal, hio, Ne.symm hio]
        ring
      · simp [vertexLoad, Matrix.single, Matrix.diagonal, hio, hiv, Ne.symm hio, Ne.symm hiv]
  · have ho : ¬(o = i ∧ o = j) := fun h => hij (h.1.symm.trans h.2)
    have hv : ¬(v = i ∧ v = j) := fun h => hij (h.1.symm.trans h.2)
    simp [vertexLoad, Matrix.single, Matrix.diagonal, hij, ho, hv]

/-- A point load contributes to exactly one component. -/
theorem componentLoad_single (a : ℝ) (x : V) (C : Component G F) :
    componentLoad G F (fun i => if i = x then a else 0) C =
      if componentOf G F x = C then a else 0 := by
  unfold componentLoad
  by_cases h : componentOf G F x = C
  · simp only [h, ↓reduceIte]
    rw [Fintype.sum_eq_single x]
    · simp [h]
    · intro i hi
      simp [hi]
  · simp only [h, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hix : i = x
    · subst i
      simp [h]
    · simp [hix]

/-- Loads on the two selected components, with all other loads zero. -/
theorem componentLoad_vertexLoad (o v : V) (z s : ℝ) (C : Component G F) :
    componentLoad G F (vertexLoad o v z s) C =
      (if componentOf G F o = C then z⁻¹ else 0) +
        if componentOf G F v = C then s * z⁻¹ else 0 := by
  unfold vertexLoad
  rw [show componentLoad G F
      (fun i => (if i = o then z⁻¹ else 0) + if i = v then s * z⁻¹ else 0) C =
    componentLoad G F (fun i => if i = o then z⁻¹ else 0) C +
      componentLoad G F (fun i => if i = v then s * z⁻¹ else 0) C by
    unfold componentLoad
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring]
  rw [componentLoad_single, componentLoad_single]

/-- The compressed determinant is the product of the selected component factors. -/
theorem partitionDet_vertexLoad (o v : V) (z s : ℝ) :
    partitionDet G F (Matrix.diagonal (vertexLoad o v z s)) =
      ∏ C : Component G F,
        (1 + (if componentOf G F o = C then z⁻¹ else 0) +
          if componentOf G F v = C then s * z⁻¹ else 0) := by
  rw [partitionDet_diagonal]
  apply Finset.prod_congr rfl
  intro C hC
  rw [componentLoad_vertexLoad]
  ring

/-- If `o` and `v` are in the same component, only that component changes the determinant. -/
theorem partitionDet_vertexLoad_of_conn (o v : V) (z s : ℝ)
    (hov : Conn G F o v) :
    partitionDet G F (Matrix.diagonal (vertexLoad o v z s)) =
      1 + (1 + s) * z⁻¹ := by
  rw [partitionDet_vertexLoad]
  have hcomp : componentOf G F v = componentOf G F o :=
    (componentOf_eq_iff G F).mpr ((conn_symm G hov))
  rw [Fintype.prod_eq_single (componentOf G F o)]
  · simp [hcomp]
    ring
  · intro C hC
    have ho : componentOf G F o ≠ C := Ne.symm hC
    have hv : componentOf G F v ≠ C := hcomp.trans_ne ho
    simp [ho, hv]

/-- If `o` and `v` are separated, their two components give the only nontrivial factors. -/
theorem partitionDet_vertexLoad_of_not_conn (o v : V) (z s : ℝ)
    (hov : ¬ Conn G F o v) :
    partitionDet G F (Matrix.diagonal (vertexLoad o v z s)) =
      (1 + z⁻¹) * (1 + s * z⁻¹) := by
  rw [partitionDet_vertexLoad]
  have hcomp : componentOf G F o ≠ componentOf G F v := by
    simpa only [ne_eq, componentOf_eq_iff] using hov
  rw [Fintype.prod_eq_mul (componentOf G F o) (componentOf G F v) hcomp]
  · simp [hcomp, Ne.symm hcomp]
  · intro C hC
    simp [Ne.symm hC.1, Ne.symm hC.2]

omit [DecidableEq V] in
/-- Rescaling the edge weights turns the global power of `z` into the component power. -/
theorem scaled_weight [Fintype E] (w : E → ℝ) (z : ℝ) (hz : z ≠ 0)
    (hF : IsForest G F) :
    z ^ Fintype.card V * (∏ e ∈ F, w e / z) =
      z ^ Fintype.card (Component G F) * ∏ e ∈ F, w e := by
  have hcard := ForestGrade.card_components_add_card G F hF
  have hdiv : (∏ e ∈ F, w e / z) = (∏ e ∈ F, w e) / z ^ F.card := by
    simp [div_eq_mul_inv, Finset.prod_mul_distrib]
  rw [hdiv]
  have hn : Fintype.card V = F.card + Fintype.card (Component G F) := by omega
  rw [hn, pow_add]
  field_simp [hz]

/-- Multiplying by a natural power of `z` cancels a smaller power of `z⁻¹`. -/
theorem pow_mul_inv_pow (z : ℝ) (hz : z ≠ 0) {k d : ℕ} (hdk : d ≤ k) :
    z ^ k * z⁻¹ ^ d = z ^ (k - d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hdk
  rw [Nat.add_sub_cancel_left]
  calc
    z ^ (d + m) * z⁻¹ ^ d = (z * z⁻¹) ^ d * z ^ m := by rw [mul_pow, pow_add]; ring
    _ = z ^ m := by rw [mul_inv_cancel₀ hz, one_pow, one_mul]

/-- The normalized forest polynomial supported on forests separating two vertices. -/
def separatorForestPolynomial [Fintype E]
    (G : Network V E) (w : E → ℝ) (o v : V) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
      (fun F => IsForest G F ∧ ¬ Conn G F o v),
    Polynomial.C (∏ e ∈ F, w e) *
      Polynomial.X ^ (Fintype.card (Component G F) - 2)

/-- The normalized sum over forests containing `f`, with the factor `w f` stripped. -/
def strippedEdgeForestPolynomial [Fintype E]
    (G : Network V E) (w : E → ℝ) (f : E) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ f ∈ F),
    Polynomial.C (∏ e ∈ F.erase f, w e) *
      Polynomial.X ^ (Fintype.card (Component G F) - 1)

omit [DecidableEq V] in
/-- Evaluation of the normalized forest polynomial as a sum of graded terms. -/
theorem eval_normalizedForestPolynomial [Fintype E] (w : E → ℝ) (z : ℝ) :
    (ForestGrade.normalizedForestPolynomial G w).eval z =
      ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
        (∏ e ∈ F, w e) * z ^ (Fintype.card (Component G F) - 1) := by
  simp [ForestGrade.normalizedForestPolynomial, Polynomial.eval_finsetSum,
    Polynomial.eval_prod]

omit [DecidableEq V] in
/-- Evaluation of the separator polynomial as a sum of graded terms. -/
theorem eval_separatorForestPolynomial [Fintype E] (w : E → ℝ) (o v : V) (z : ℝ) :
    (separatorForestPolynomial G w o v).eval z =
      ∑ F ∈ (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ ¬ Conn G F o v),
        (∏ e ∈ F, w e) * z ^ (Fintype.card (Component G F) - 2) := by
  simp [separatorForestPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_prod]

omit [DecidableEq V] in
/-- Evaluation of the stripped-edge polynomial as a sum over forests containing the edge. -/
theorem eval_strippedEdgeForestPolynomial [Fintype E] (w : E → ℝ) (f : E) (z : ℝ) :
    (strippedEdgeForestPolynomial G w f).eval z =
      ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ f ∈ F),
        (∏ e ∈ F.erase f, w e) * z ^ (Fintype.card (Component G F) - 1) := by
  simp [strippedEdgeForestPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_prod]

/-- The scaled determinant of one forest whose selected vertices are connected. -/
theorem scaled_partitionDet_of_conn (o v : V) (z s : ℝ) (hz : z ≠ 0)
    (hov : Conn G F o v) :
    z ^ Fintype.card (Component G F) *
        partitionDet G F (Matrix.diagonal (vertexLoad o v z s)) =
      (1 + z) * z ^ (Fintype.card (Component G F) - 1) +
        s * z ^ (Fintype.card (Component G F) - 1) := by
  rw [partitionDet_vertexLoad_of_conn G F o v z s hov]
  have hk : 1 ≤ Fintype.card (Component G F) :=
    Fintype.card_pos_iff.mpr ⟨componentOf G F o⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [show Fintype.card (Component G F) = 1 + m by omega]
  simp only [Nat.add_sub_cancel_left, pow_add]
  field_simp [hz]
  ring

/-- The scaled determinant of one forest separating the selected vertices. -/
theorem scaled_partitionDet_of_not_conn (o v : V) (z s : ℝ) (hz : z ≠ 0)
    (hov : ¬ Conn G F o v) :
    z ^ Fintype.card (Component G F) *
        partitionDet G F (Matrix.diagonal (vertexLoad o v z s)) =
      (1 + z) * z ^ (Fintype.card (Component G F) - 1) +
        s * z ^ (Fintype.card (Component G F) - 1) +
          s * z ^ (Fintype.card (Component G F) - 2) := by
  rw [partitionDet_vertexLoad_of_not_conn G F o v z s hov]
  have hcomp : componentOf G F o ≠ componentOf G F v := by
    simpa only [ne_eq, componentOf_eq_iff] using hov
  have hk : 2 ≤ Fintype.card (Component G F) :=
    Fintype.one_lt_card_iff.mpr ⟨componentOf G F o, componentOf G F v, hcomp⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [show Fintype.card (Component G F) = 2 + m by omega]
  rw [show 2 + m - 1 = 1 + m by omega, show 2 + m - 2 = m by omega]
  simp only [pow_add, pow_one, pow_two]
  field_simp [hz]
  ring

/-- Component evaluation, before collecting the three normalized sums. -/
theorem scaledForest_probe_eq_sum [Fintype E] (w : E → ℝ) (o v : V) (z s : ℝ)
    (hz : z ≠ 0) :
    scaledForest G w z Finset.univ (probeMatrix o v z s) =
      ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
        ((1 + z) * ((∏ e ∈ F, w e) * z ^ (Fintype.card (Component G F) - 1)) +
          s * ((∏ e ∈ F, w e) * z ^ (Fintype.card (Component G F) - 1)) +
          if ¬ Conn G F o v then
            s * ((∏ e ∈ F, w e) * z ^ (Fintype.card (Component G F) - 2))
          else 0) := by
  rw [scaledForest, scaled_probeMatrix o v z s hz]
  unfold forestPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F hF
  have hforest : IsForest G F := (Finset.mem_filter.mp hF).2
  rw [← mul_assoc, scaled_weight G F w z hz hforest]
  by_cases hov : Conn G F o v
  · simp [hov]
    rw [mul_assoc, mul_left_comm (z ^ Fintype.card (Component G F)) (∏ e ∈ F, w e),
      scaled_partitionDet_of_conn G F o v z s hz hov]
    ring
  · simp [hov]
    rw [mul_assoc, mul_left_comm (z ^ Fintype.card (Component G F)) (∏ e ∈ F, w e),
      scaled_partitionDet_of_not_conn G F o v z s hz hov]
    ring

/-- Component evaluation as the total normalized polynomial plus a separator correction. -/
theorem scaledForest_probe (w : E → ℝ) [Fintype E] (o v : V) (z s : ℝ)
    (hz : z ≠ 0) :
    scaledForest G w z Finset.univ (probeMatrix o v z s) =
      (1 + z) * (ForestGrade.normalizedForestPolynomial G w).eval z +
        s * (ForestGrade.normalizedForestPolynomial G w).eval z +
          s * (separatorForestPolynomial G w o v).eval z := by
  rw [scaledForest_probe_eq_sum G w o v z s hz,
    eval_normalizedForestPolynomial G w z, eval_separatorForestPolynomial G w o v z]
  have hfilter : ((Finset.univ : Finset E).powerset.filter (IsForest G)).filter
      (fun F => ¬ Conn G F o v) = (Finset.univ : Finset E).powerset.filter
        (fun F => IsForest G F ∧ ¬ Conn G F o v) := by
    ext F
    simp only [Finset.mem_filter]
    tauto
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  rw [← hfilter]
  conv_rhs => rhs; rw [Finset.sum_filter]

/-- At `v=o` there is no separator contribution. -/
theorem scaledForest_probe_self (w : E → ℝ) [Fintype E] (o : V) (z s : ℝ)
    (hz : z ≠ 0) :
    scaledForest G w z Finset.univ (probeMatrix o o z s) =
      (1 + z) * (ForestGrade.normalizedForestPolynomial G w).eval z +
        s * (ForestGrade.normalizedForestPolynomial G w).eval z := by
  rw [scaledForest_probe G w o o z s hz]
  have hsep : separatorForestPolynomial G w o o = 0 := by
    unfold separatorForestPolynomial
    apply Finset.sum_eq_zero
    intro F hF
    exact ((Finset.mem_filter.mp hF).2.2 (conn_refl G F o)).elim
  rw [hsep]
  simp

omit [DecidableEq V] in
/-- Edge insertion identifies separated forests with forests containing the edge.

The stripped weight and the two shifted component exponents agree under
`F ↦ insert f F`. -/
theorem separatorForestPolynomial_eq_strippedEdge (w : E → ℝ) [Fintype E] (f : E) :
    separatorForestPolynomial G w (G.src f) (G.dst f) =
      strippedEdgeForestPolynomial G w f := by
  unfold separatorForestPolynomial strippedEdgeForestPolynomial
  apply Finset.sum_bij (fun F _ => insert f F)
  · intro F hF
    obtain ⟨hsub, hforest, hsep⟩ := Finset.mem_filter.mp hF
    have hf : f ∉ F := fun hf => hsep (conn_of_mem G hf)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset (Finset.mem_univ f) (Finset.mem_powerset.mp hsub)),
      (isForest_insert_iff G hf).mpr ⟨hforest, hsep⟩, Finset.mem_insert_self f F⟩
  · intro F hF K hK hEq
    have hfF : f ∉ F := fun hf => (Finset.mem_filter.mp hF).2.2 (conn_of_mem G hf)
    have hfK : f ∉ K := fun hf => (Finset.mem_filter.mp hK).2.2 (conn_of_mem G hf)
    simpa only [Finset.erase_insert hfF, Finset.erase_insert hfK] using
      congrArg (fun L : Finset E => L.erase f) hEq
  · intro K hK
    obtain ⟨hsub, hforest, hfK⟩ := Finset.mem_filter.mp hK
    refine ⟨K.erase f, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset f K).trans (Finset.mem_powerset.mp hsub)), ?_, hforest f hfK⟩,
      Finset.insert_erase hfK⟩
    intro e he hconn
    exact hforest e (Finset.mem_of_mem_erase he) (conn_mono G
      (Finset.erase_subset_erase e (Finset.erase_subset f K)) hconn)
  · intro F hF
    obtain ⟨hsub, hforest, hsep⟩ := Finset.mem_filter.mp hF
    have hf : f ∉ F := fun hf => hsep (conn_of_mem G hf)
    have hinsert : IsForest G (insert f F) :=
      (isForest_insert_iff G hf).mpr ⟨hforest, hsep⟩
    have hold := ForestGrade.card_components_add_card G F hforest
    have hnew := ForestGrade.card_components_add_card G (insert f F) hinsert
    rw [Finset.card_insert_of_notMem hf] at hnew
    have hpow : Fintype.card (Component G F) - 2 =
        Fintype.card (Component G (insert f F)) - 1 := by omega
    rw [Finset.erase_insert hf, hpow]

/-- The requested `f=ov` evaluation, with `P_f` stripped of its edge factor. -/
theorem scaledForest_probe_edge (w : E → ℝ) [Fintype E] (f : E) (z s : ℝ)
    (hz : z ≠ 0) :
    scaledForest G w z Finset.univ (probeMatrix (G.src f) (G.dst f) z s) =
      (1 + z) * (ForestGrade.normalizedForestPolynomial G w).eval z +
        s * ((ForestGrade.normalizedForestPolynomial G w).eval z +
          (strippedEdgeForestPolynomial G w f).eval z) := by
  rw [scaledForest_probe G w (G.src f) (G.dst f) z s hz,
    separatorForestPolynomial_eq_strippedEdge G w f]
  ring

end LargeFugacity.WardComponents

end
