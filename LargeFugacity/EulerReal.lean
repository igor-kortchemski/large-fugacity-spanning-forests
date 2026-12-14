module

public import LargeFugacity.WardAssembly
public import LargeFugacity.WardDifferentiated
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Shift
import ForestCorrelations.Forest.Orientation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lemma 3.1 over the real numbers

The minor ratio `F` is evaluated directly with the pinned Green matrix.  The
component-fugacity function is `ForestReflection.fugacityZ`, and its quotient
by `z` is the normalized forest polynomial.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.EulerReal

open ForestCorrelations
open scoped Classical BigOperators

universe u v w

variable {V : Type u} {E : Type v} {ι : Type w}
variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The Green-minor ratio `F_D(R)` at a real fugacity `z`. -/
def F [Fintype ι] [DecidableEq ι] (G : Network V E) (w : E → ℝ) (o : V)
    (D : Finset (V ⊕ E)) (R : ι → V) (z : ℝ) : ℝ :=
  WardOperator.numerator G w z D (Pinned.pinnedGreen G w o) R /
    WardOperator.constant G w z D (Pinned.pinnedGreen G w o)

/-- The real Green-minor ratio is the ratio of the evaluated minor polynomials. -/
theorem F_eq_eval [Fintype ι] [DecidableEq ι] (G : Network V E) (w : E → ℝ) (o : V)
    (D : Finset (V ⊕ E)) (R : ι → V) (z : ℝ) :
    F G w o D R z = (WardPolynomial.N G w o D R).eval z /
      (WardPolynomial.M G w o D).eval z := by
  rw [F, WardPolynomial.eval_N, WardPolynomial.eval_M]

omit [DecidableEq V] in
private theorem normalizedWeightDerivative_eq_stripped (G : Network V E) (w : E → ℝ)
    (f : E) :
    ForestReflection.normalizedForestWeightDerivative G w f =
      WardComponents.strippedEdgeForestPolynomial G w f := rfl

omit [DecidableEq V] in
private theorem fugacityZ_eq_mul_normalized [Nonempty V] (G : Network V E)
    (w : E → ℝ) (z : ℝ) :
    ForestReflection.fugacityZ G w z =
      z * (ForestGrade.normalizedForestPolynomial G w).eval z := by
  rw [WardComponents.eval_normalizedForestPolynomial]
  unfold ForestReflection.fugacityZ
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro F _hF
  have hk : 0 < Fintype.card (Component G F) :=
    Fintype.card_pos_iff.mpr ⟨componentOf G F (Classical.arbitrary V)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hk]
  simp only [Nat.succ_sub_one, pow_succ]
  ring

omit [DecidableEq V] in
private theorem normalized_eval_pos [Nonempty V] (G : Network V E) (w : E → ℝ)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    0 < (ForestGrade.normalizedForestPolynomial G w).eval z := by
  rw [WardComponents.eval_normalizedForestPolynomial]
  apply Finset.sum_pos'
  · intro F _hF
    exact mul_nonneg (Finset.prod_nonneg fun e _ => (hw e).le) (pow_nonneg hz.le _)
  · obtain ⟨F, hForest, hFconn⟩ := ForestGrade.exists_spanning_tree G hconn
    refine ⟨F, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hForest⟩, ?_⟩
    have hk : Fintype.card (Component G F) = 1 :=
      (ForestGrade.connected_iff_card_components G F).mp hFconn
    simpa [hk] using Finset.prod_pos (fun e (_ : e ∈ F) => hw e)

private theorem ward_eval [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (z : ℝ) :
    ForestGrade.weightedTreeSum G w * (WardPolynomial.M G w o Finset.univ).eval z =
      (1 + z) * (ForestGrade.normalizedForestPolynomial G w).eval z := by
  have h := congrArg (Polynomial.eval z) (WardAssembly.ward_polynomial G w o hconn hw)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X] using h

private theorem probe_self_eval [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (z : ℝ) :
    ForestGrade.weightedTreeSum G w *
        (WardPolynomial.N G w o Finset.univ (fun _ : Unit => o)).eval z =
      (ForestGrade.normalizedForestPolynomial G w).eval z := by
  have h := congrArg (Polynomial.eval z)
    (WardAssembly.probe_polynomial_self G w o hconn hw)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C] using h

private theorem probe_edge_eval [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (f : E) (hf : G.src f = o) (hconn : ∀ x y : V, Conn G Finset.univ x y)
    (hw : ∀ e, 0 < w e) (z : ℝ) :
    ForestGrade.weightedTreeSum G w *
        (WardPolynomial.N G w o Finset.univ (fun _ : Unit => G.dst f)).eval z =
      (ForestGrade.normalizedForestPolynomial G w).eval z +
        (WardComponents.strippedEdgeForestPolynomial G w f).eval z := by
  have h := congrArg (Polynomial.eval z)
    (WardAssembly.probe_polynomial_edge G w o f hf hconn hw)
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add] using h

private theorem M_eval_pos [Nonempty V] (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    0 < (WardPolynomial.M G w o Finset.univ).eval z := by
  have hT := ForestGrade.weightedTreeSum_pos G w hw hconn
  have hP := normalized_eval_pos G w hconn hw hz
  have hW := ward_eval G w o hconn hw z
  have hprod : 0 < ForestGrade.weightedTreeSum G w *
      (WardPolynomial.M G w o Finset.univ).eval z := by
    rw [hW]
    exact mul_pos (by linarith) hP
  exact pos_of_mul_pos_right hprod hT.le

omit [DecidableEq V] in
private theorem hasDerivAt_normalized_update [DecidableEq E] (G : Network V E)
    (w : E → ℝ) (f : E)
    (z : ℝ) :
    HasDerivAt
      (fun t : ℝ => (ForestGrade.normalizedForestPolynomial G
        (Function.update w f t)).eval z)
      ((WardComponents.strippedEdgeForestPolynomial G w f).eval z) (w f) := by
  have h := WardWeightVariation.hasDerivAt_normalizedForest_eval G w f z
  rw [WardDifferentiated.dualNormalized_eval_snd,
    normalizedWeightDerivative_eq_stripped] at h
  have h' : HasDerivAt
      (fun t : ℝ => (ForestGrade.normalizedForestPolynomial G
        (Function.update w f (w f + t))).eval z)
      ((WardComponents.strippedEdgeForestPolynomial G w f).eval z) (w f - w f) := by
    simpa using h
  have hshift := h'.comp_sub_const (w f) (w f)
  simpa [Function.comp_def, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hshift

omit [DecidableEq V] in
private theorem hasDerivAt_fugacityZ [DecidableEq E] [Nonempty V] (G : Network V E)
    (w : E → ℝ) (f : E) (z : ℝ) :
    HasDerivAt (fun t : ℝ => ForestReflection.fugacityZ G (Function.update w f t) z)
      (z * (WardComponents.strippedEdgeForestPolynomial G w f).eval z) (w f) := by
  simpa only [fugacityZ_eq_mul_normalized] using
    (hasDerivAt_normalized_update G w f z).const_mul z

omit [DecidableEq V] in
private theorem fugacityZ_pos [Nonempty V] (G : Network V E) (w : E → ℝ)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) : 0 < ForestReflection.fugacityZ G w z := by
  rw [fugacityZ_eq_mul_normalized]
  exact mul_pos hz (normalized_eval_pos G w hconn hw hz)

omit [DecidableEq V] in
private theorem hasDerivAt_log_fugacityZ [DecidableEq E] [Nonempty V]
    (G : Network V E) (w : E → ℝ)
    (f : E) (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ => Real.log (ForestReflection.fugacityZ G
      (Function.update w f t) z))
      ((WardComponents.strippedEdgeForestPolynomial G w f).eval z /
        (ForestGrade.normalizedForestPolynomial G w).eval z) (w f) := by
  have hP := normalized_eval_pos G w hconn hw hz
  have hlog := (hasDerivAt_fugacityZ G w f z).log (by
    simpa using (fugacityZ_pos G w hconn hw hz).ne')
  convert hlog using 1
  rw [fugacityZ_eq_mul_normalized]
  field_simp [hz.ne', hP.ne']
  rw [Function.update_eq_self]

/-- The analytic Ward identity `T M(z) = (1+z) Z(z)/z` from `eq:ward`. -/
theorem ward (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    ForestGrade.weightedTreeSum G w * (WardPolynomial.M G w o Finset.univ).eval z =
      (1 + z) * ForestReflection.fugacityZ G w z / z := by
  let _ : Nonempty V := ⟨o⟩
  rw [fugacityZ_eq_mul_normalized]
  calc
    ForestGrade.weightedTreeSum G w * (WardPolynomial.M G w o Finset.univ).eval z =
        (1 + z) * (ForestGrade.normalizedForestPolynomial G w).eval z :=
      ward_eval G w o hconn hw z
    _ = (1 + z) * (z * (ForestGrade.normalizedForestPolynomial G w).eval z) / z := by
      field_simp [hz.ne']

/-- The root probe at the pin, from `eq:ward`. -/
theorem root_probe_self (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {z : ℝ} (hz : 0 < z) :
    F G w o Finset.univ (fun _ : Unit => o) z = 1 / (1 + z) := by
  let _ : Nonempty V := ⟨o⟩
  have hT := ForestGrade.weightedTreeSum_pos G w hw hconn
  have hM := M_eval_pos G w o hconn hw hz
  have hW := ward_eval G w o hconn hw z
  have hN := probe_self_eval G w o hconn hw z
  have h1z : (1 + z) ≠ 0 := by linarith
  rw [F_eq_eval, div_eq_div_iff hM.ne' h1z]
  apply mul_left_cancel₀ hT.ne'
  linear_combination (1 + z) * hN - hW

/-- The edge probe `(1+z) F(v) = 1 + ∂_f log Z(z)` for `f=o v`, from `eq:probe`.
The derivative is taken in the weight coordinate `w f`. -/
theorem root_probe_edge [DecidableEq E] (G : Network V E) (w : E → ℝ) (o : V)
    (f : E) (hf : G.src f = o) (hconn : ∀ x y : V, Conn G Finset.univ x y)
    (hw : ∀ e, 0 < w e) {z : ℝ} (hz : 0 < z) :
    (1 + z) * F G w o Finset.univ (fun _ : Unit => G.dst f) z =
      1 + deriv (fun t : ℝ => Real.log (ForestReflection.fugacityZ G
        (Function.update w f t) z)) (w f) := by
  let _ : Nonempty V := ⟨o⟩
  have hT := ForestGrade.weightedTreeSum_pos G w hw hconn
  have hP := normalized_eval_pos G w hconn hw hz
  have hM := M_eval_pos G w o hconn hw hz
  have hW := ward_eval G w o hconn hw z
  have hN := probe_edge_eval G w o f hf hconn hw z
  rw [(hasDerivAt_log_fugacityZ G w f hconn hw hz).deriv]
  rw [F_eq_eval]
  field_simp [hM.ne', hP.ne']
  apply mul_left_cancel₀ hT.ne'
  linear_combination (1 + z) *
      (ForestGrade.normalizedForestPolynomial G w).eval z * hN -
    ((ForestGrade.normalizedForestPolynomial G w).eval z +
      (WardComponents.strippedEdgeForestPolynomial G w f).eval z) * hW


private theorem pinnedGreen_orientLabels (flip : E → Prop) (G : Network V E)
    (w : E → ℝ) (o : V) :
    Pinned.pinnedGreen (ForestCorrelations.orientLabels G flip) w o = Pinned.pinnedGreen G w o := by
  have hL : Pinned.weightedLaplacian (ForestCorrelations.orientLabels G flip) w =
      Pinned.weightedLaplacian G w := by
    unfold Pinned.weightedLaplacian
    apply Finset.sum_congr rfl
    intro e _he
    by_cases h : flip e
    · have hb : (Pinned.bipole (R := ℝ) (ForestCorrelations.orientLabels G flip) e) =
        -Pinned.bipole G e := by
        simp only [Pinned.bipole, ForestCorrelations.orientLabels, h, ite_true]
        abel
      rw [hb]
      ext x y
      simp [Matrix.vecMulVec]
    · have hb : (Pinned.bipole (R := ℝ) (ForestCorrelations.orientLabels G flip) e) =
        Pinned.bipole G e := by
        simp [Pinned.bipole, ForestCorrelations.orientLabels, h]
      rw [hb]
  simp only [Pinned.pinnedGreen, Pinned.pinnedLaplacian, hL]

private def flipIndexSlotEquiv (flip : E → Prop) :
    ∀ i : V ⊕ E, WardOperator.IndexSlot i ≃ WardOperator.IndexSlot i
  | Sum.inl _x => Equiv.refl Unit
  | Sum.inr e => if flip e then Equiv.swap false true else Equiv.refl Bool

private def flipSelectedSlotEquiv (flip : E → Prop) (J : Finset (V ⊕ E)) :
    WardOperator.SelectedSlot J ≃ WardOperator.SelectedSlot J :=
  Equiv.subtypeEquiv
    (Equiv.sigmaCongrRight (fun i : V ⊕ E => flipIndexSlotEquiv flip i)) (fun _q => Iff.rfl)

private def flipAppendSlotsEquiv (flip : E → Prop) (J : Finset (V ⊕ E)) :
    WardOperator.SelectedSlot J ⊕ ι ≃ WardOperator.SelectedSlot J ⊕ ι :=
  Equiv.sumCongr (flipSelectedSlotEquiv flip J) (Equiv.refl ι)

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem appendSlots_flip_inl
    (flip : E → Prop) (G : Network V E) (J : Finset (V ⊕ E)) (R : ι → V)
    (q : WardOperator.SelectedSlot J) :
    (WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R ∘
      flipAppendSlotsEquiv (ι := ι) flip J) (Sum.inl q) =
      WardOperator.slotVertex (ForestCorrelations.orientLabels G flip)
        (Equiv.sigmaCongrRight (fun i : V ⊕ E => flipIndexSlotEquiv flip i) q.1) := by
  rfl

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem appendSlots_orientLabels_comp
    (flip : E → Prop) (G : Network V E) (J : Finset (V ⊕ E)) (R : ι → V) :
    WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R ∘
      flipAppendSlotsEquiv (ι := ι) flip J = WardOperator.appendSlots G R := by
  funext q
  rcases q with q | r
  · rcases q with ⟨⟨x | e, b⟩, hJ⟩
    · rfl
    · rw [appendSlots_flip_inl flip G J R ⟨⟨Sum.inr e, b⟩, hJ⟩]
      simp only [Equiv.sigmaCongrRight_apply]
      by_cases h : flip e
      · cases b
        · have hb : (@flipIndexSlotEquiv V E flip (Sum.inr e)) false = true := by
            simp only [flipIndexSlotEquiv, h]
            exact Equiv.swap_apply_left (false : Bool) true
          rw [hb]
          simp [WardOperator.appendSlots, WardOperator.slotVertex,
            ForestCorrelations.orientLabels, h]
        · have hb : (@flipIndexSlotEquiv V E flip (Sum.inr e)) true = false := by
            simp only [flipIndexSlotEquiv, h]
            exact Equiv.swap_apply_right (false : Bool) true
          rw [hb]
          simp [WardOperator.appendSlots, WardOperator.slotVertex,
            ForestCorrelations.orientLabels, h]
      · have hb : (flipIndexSlotEquiv flip (Sum.inr e)) b = b := by
          simp only [flipIndexSlotEquiv, h]
          rfl
        rw [hb]
        cases b <;> simp [WardOperator.appendSlots, WardOperator.slotVertex,
          ForestCorrelations.orientLabels, h]
  · rfl

private theorem numerator_orientLabels [Fintype ι] [DecidableEq ι]
    (flip : E → Prop) (G : Network V E) (w : E → ℝ) (z : ℝ)
    (D : Finset (V ⊕ E)) (o : V) (R : ι → V) :
    WardOperator.numerator (ForestCorrelations.orientLabels G flip) w z D
        (Pinned.pinnedGreen (ForestCorrelations.orientLabels G flip) w o) R =
      WardOperator.numerator G w z D (Pinned.pinnedGreen G w o) R := by
  rw [pinnedGreen_orientLabels]
  unfold WardOperator.numerator
  apply Finset.sum_congr rfl
  intro J _hJ
  let e := flipAppendSlotsEquiv (ι := ι) flip J
  have hdet :
      ((Pinned.pinnedGreen G w o).submatrix
        (WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R)
        (WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R) :
          Matrix (WardOperator.SelectedSlot J ⊕ ι)
            (WardOperator.SelectedSlot J ⊕ ι) ℝ).det =
        ((Pinned.pinnedGreen G w o).submatrix
          (WardOperator.appendSlots G R) (WardOperator.appendSlots G R) :
            Matrix (WardOperator.SelectedSlot J ⊕ ι)
              (WardOperator.SelectedSlot J ⊕ ι) ℝ).det := by
    calc
      _ = (((Pinned.pinnedGreen G w o).submatrix
          (WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R)
          (WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R)).submatrix e e).det :=
        (Matrix.det_submatrix_equiv_self e _).symm
      _ = _ := by
        congr 1
        ext a b
        simp only [Matrix.submatrix_apply]
        change Pinned.pinnedGreen G w o
          ((WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R ∘ e) a)
          ((WardOperator.appendSlots (ForestCorrelations.orientLabels G flip) R ∘ e) b) = _
        rw [appendSlots_orientLabels_comp]
  rw [hdet]

private theorem F_orientLabels [Fintype ι] [DecidableEq ι]
    (flip : E → Prop) (G : Network V E) (w : E → ℝ) (o : V)
    (D : Finset (V ⊕ E)) (R : ι → V) (z : ℝ) :
    F (ForestCorrelations.orientLabels G flip) w o D R z = F G w o D R z := by
  simp only [F, WardOperator.constant, numerator_orientLabels]

omit [DecidableEq V] in
private theorem fugacityZ_orientLabels (flip : E → Prop) (G : Network V E)
    (w : E → ℝ) (z : ℝ) :
    ForestReflection.fugacityZ (ForestCorrelations.orientLabels G flip) w z =
      ForestReflection.fugacityZ G w z := by
  unfold ForestReflection.fugacityZ
  have hfilter : (Finset.univ : Finset E).powerset.filter
      (IsForest (ForestCorrelations.orientLabels G flip)) =
      (Finset.univ : Finset E).powerset.filter (IsForest G) := by
    ext F
    simp only [Finset.mem_filter, ForestCorrelations.isForest_orientLabels]
  rw [hfilter]
  apply Finset.sum_congr rfl
  intro F hF
  have hForest : IsForest G F := (Finset.mem_filter.mp hF).2
  have hcard : Fintype.card (Component (ForestCorrelations.orientLabels G flip) F) =
      Fintype.card (Component G F) := by
    apply Nat.add_right_cancel (m := F.card)
    exact (ForestGrade.card_components_add_card (ForestCorrelations.orientLabels G flip) F
      ((ForestCorrelations.isForest_orientLabels G flip F).mpr hForest)).trans
      (ForestGrade.card_components_add_card G F hForest).symm
  rw [hcard]

/-- The edge probe at either endpoint of an undirected edge, from `lem:euler`. -/
theorem root_probe_edge_link [DecidableEq E] (G : Network V E) (w : E → ℝ) {o v : V}
    (f : E) (hf : Link G f o v) (hconn : ∀ x y : V, Conn G Finset.univ x y)
    (hw : ∀ e, 0 < w e) {z : ℝ} (hz : 0 < z) :
    (1 + z) * F G w o Finset.univ (fun _ : Unit => v) z =
      1 + deriv (fun t : ℝ => Real.log (ForestReflection.fugacityZ G
        (Function.update w f t) z)) (w f) := by
  rcases hf with ⟨rfl, rfl⟩ | ⟨hsrc, hdst⟩
  · exact root_probe_edge G w (G.src f) f rfl hconn hw hz
  · let H := ForestCorrelations.orientLabels G (fun e => e = f)
    have hf' : H.src f = o := by
      simp [H, ForestCorrelations.orientLabels, hdst]
    have hv' : H.dst f = v := by
      simp [H, ForestCorrelations.orientLabels, hsrc]
    have hconn' : ∀ x y : V, Conn H Finset.univ x y := by
      simpa only [H, ForestCorrelations.conn_orientLabels] using hconn
    have h := root_probe_edge H w o f hf' hconn' hw hz
    rw [hv'] at h
    simpa only [H, F_orientLabels, fugacityZ_orientLabels] using h

end LargeFugacity.EulerReal

end
