module

public import LargeFugacity.ResponseExtension
public import LargeFugacity.WardWeightVariation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The root insertion correction

At the root list `(o)`, the root row and column of the pinned Green matrix
are constant.  The Schur complement at that root evaluates the determinant
correction for a vertex or edge insertion.  Dual numbers then give its first
variation under the inverse rank-one update from `eq:variation`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace LargeFugacity.ResponseRoot

open ForestCorrelations Matrix Pinned WardOperator WardSlots TrivSqZeroExt
open scoped Classical DualNumber

universe u v w a

variable {V : Type u} {E : Type v} {ι : Type w} {A : Type a}

/-- A principal exterior minor on a slot list. -/
def exteriorMinor [CommRing A] [Fintype ι] [DecidableEq ι]
    (K : Matrix V V A) (R : ι → V) : A :=
  (K.submatrix R R).det

/-- The exterior minor on the slots of an inserted index followed by `R`. -/
def indexMinor [CommRing A] [Fintype ι] [DecidableEq ι]
    (G : Network V E) (K : Matrix V V A) (j : V ⊕ E) (R : ι → V) : A :=
  exteriorMinor K (prependIndexSlots G j R)

/-- The determinant difference at the root list `R=(o)`. -/
def rootCorrection [CommRing A]
    (G : Network V E) (K : Matrix V V A) (j : V ⊕ E) (o : V) : A :=
  indexMinor G K j (fun _ : Unit => o) -
    exteriorMinor K (fun q : IndexSlot j => slotVertex G ⟨j, q⟩) * K o o

/-- Schur complement at the root.  Only the root column, root row and root
entry are used; no invertibility or symmetry hypothesis is needed. -/
theorem rootCorrection_eq_det_sub [CommRing A]
    (G : Network V E) (K : Matrix V V A) (j : V ⊕ E) (o : V)
    (hleft : ∀ q : IndexSlot j, K (slotVertex G ⟨j, q⟩) o = 1)
    (hright : ∀ q : IndexSlot j, K o (slotVertex G ⟨j, q⟩) = 1)
    (hroot : K o o = 1) :
    rootCorrection G K j o =
      ((K.submatrix (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
          (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)) -
        vecMulVec (fun _ : IndexSlot j => (1 : A))
          (fun _ : IndexSlot j => 1)).det -
      (K.submatrix (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
        (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)).det := by
  let P : Matrix (IndexSlot j) (IndexSlot j) A :=
    K.submatrix (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
      (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)
  have hmatrix :
      K.submatrix (prependIndexSlots G j (fun _ : Unit => o))
          (prependIndexSlots G j (fun _ : Unit => o)) =
        fromBlocks P
          (vecMulVec (fun _ : IndexSlot j => (1 : A)) (fun _ : Unit => 1))
          (vecMulVec (fun _ : Unit => (1 : A)) (fun _ : IndexSlot j => 1))
          (1 : Matrix Unit Unit A) := by
    ext q r
    rcases q with q | x
    · rcases r with r | y
      · rfl
      · simp [P, prependIndexSlots, vecMulVec_apply, hleft]
    · rcases r with r | y
      · simp [P, prependIndexSlots, vecMulVec_apply, hright]
      · cases x
        cases y
        change K o o = 1
        exact hroot
  have hproduct :
      vecMulVec (fun _ : IndexSlot j => (1 : A)) (fun _ : Unit => 1) *
          vecMulVec (fun _ : Unit => (1 : A)) (fun _ : IndexSlot j => 1) =
        vecMulVec (fun _ : IndexSlot j => (1 : A)) (fun _ : IndexSlot j => 1) := by
    ext q r
    simp [Matrix.mul_apply, vecMulVec_apply]
  unfold rootCorrection indexMinor exteriorMinor
  rw [hmatrix, det_fromBlocks_one₂₂, hproduct, hroot, mul_one]

/-- A vertex insertion has constant root correction `-1`. -/
theorem rootCorrection_vertex [CommRing A]
    (G : Network V E) (K : Matrix V V A) (x o : V)
    (hx : K x o = 1) (hox : K o x = 1) (hroot : K o o = 1) :
    rootCorrection G K (Sum.inl x) o = -1 := by
  rw [rootCorrection_eq_det_sub G K (Sum.inl x) o (fun _ => hx) (fun _ => hox) hroot]
  change ((K.submatrix (fun _ : Unit => x) (fun _ : Unit => x) -
    vecMulVec (fun _ : Unit => (1 : A)) (fun _ : Unit => 1)).det -
      (K.submatrix (fun _ : Unit => x) (fun _ : Unit => x)).det) = -1
  simp [Matrix.det_unique, vecMulVec_apply]

private theorem det_bool [CommRing A] (P : Matrix Bool Bool A) :
    P.det = P false false * P true true - P false true * P true false := by
  calc
    P.det = (P.submatrix finTwoEquiv finTwoEquiv).det :=
      (det_submatrix_equiv_self finTwoEquiv P).symm
    _ = P false false * P true true - P false true * P true false := by
      rw [Matrix.det_fin_two]
      rfl

private theorem bipole_quadratic [CommRing A] [Fintype V] [DecidableEq V]
    (G : Network V E) (K : Matrix V V A) (g : E) :
    bipole G g ⬝ᵥ K *ᵥ bipole G g =
      K (G.src g) (G.src g) + K (G.dst g) (G.dst g) -
        K (G.src g) (G.dst g) - K (G.dst g) (G.src g) := by
  have hentry (x y : V) : (K *ᵥ unitVector y (R := A)) x = K x y := by
    change (K *ᵥ Pi.single y 1) x = K x y
    rw [mulVec_single_one]
    rfl
  rw [bipole, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct]
  simp only [unitVector_dotProduct, hentry]
  ring

/-- An edge insertion has root correction `-b_gᵀKb_g`. -/
theorem rootCorrection_edge [CommRing A] [Fintype V] [DecidableEq V]
    (G : Network V E) (K : Matrix V V A) (g : E) (o : V)
    (hsrc : K (G.src g) o = 1) (hdst : K (G.dst g) o = 1)
    (hosrc : K o (G.src g) = 1) (hodst : K o (G.dst g) = 1)
    (hroot : K o o = 1) :
    rootCorrection G K (Sum.inr g) o = -(bipole G g ⬝ᵥ K *ᵥ bipole G g) := by
  have hleft : ∀ q : IndexSlot (Sum.inr g), K (slotVertex G ⟨Sum.inr g, q⟩) o = 1 := by
    intro q
    cases q
    · exact hsrc
    · exact hdst
  have hright : ∀ q : IndexSlot (Sum.inr g), K o (slotVertex G ⟨Sum.inr g, q⟩) = 1 := by
    intro q
    cases q
    · exact hosrc
    · exact hodst
  rw [rootCorrection_eq_det_sub G K (Sum.inr g) o hleft hright hroot]
  change ((K.submatrix (fun q : Bool => bif q then G.dst g else G.src g)
      (fun q : Bool => bif q then G.dst g else G.src g) -
    vecMulVec (fun _ : Bool => (1 : A)) (fun _ : Bool => 1)).det -
      (K.submatrix (fun q : Bool => bif q then G.dst g else G.src g)
        (fun q : Bool => bif q then G.dst g else G.src g)).det) = _
  rw [det_bool, det_bool, bipole_quadratic]
  simp [Matrix.sub_apply, Matrix.submatrix_apply, vecMulVec_apply]
  ring

private theorem dual_root_entry (K : Matrix V V ℝ) (p : V → ℝ)
    (x o : V) (hx : K x o = 1) (hpo : p o = 0) :
    (K.map (algebraMap ℝ ℝ[ε]) -
      (ε : ℝ[ε]) • vecMulVec
        (algebraMap ℝ ℝ[ε] ∘ p) (algebraMap ℝ ℝ[ε] ∘ p)) x o = 1 := by
  simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, hx, hpo, TrivSqZeroExt.algebraMap_eq_inl]

private theorem dual_root_entry_left (K : Matrix V V ℝ) (p : V → ℝ)
    (x o : V) (hx : K o x = 1) (hpo : p o = 0) :
    (K.map (algebraMap ℝ ℝ[ε]) -
      (ε : ℝ[ε]) • vecMulVec
        (algebraMap ℝ ℝ[ε] ∘ p) (algebraMap ℝ ℝ[ε] ∘ p)) o x = 1 := by
  simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, hx, hpo, TrivSqZeroExt.algebraMap_eq_inl]

/-- Under `K-εppᵀ`, the edge root correction has variation
`(p(y)-p(x))²`. -/
theorem rootCorrection_edge_snd [Fintype V] [DecidableEq V]
    (G : Network V E) (K : Matrix V V ℝ) (p : V → ℝ) (g : E) (o : V)
    (hpo : p o = 0)
    (hsrc : K (G.src g) o = 1) (hdst : K (G.dst g) o = 1)
    (hosrc : K o (G.src g) = 1) (hodst : K o (G.dst g) = 1)
    (hroot : K o o = 1) :
    let Kε := K.map (algebraMap ℝ ℝ[ε]) - (ε : ℝ[ε]) •
      vecMulVec (algebraMap ℝ ℝ[ε] ∘ p) (algebraMap ℝ ℝ[ε] ∘ p)
    (rootCorrection G Kε (Sum.inr g) o).snd = (p (G.dst g) - p (G.src g)) ^ 2 := by
  dsimp only
  rw [rootCorrection_edge G _ g o
    (dual_root_entry K p _ _ hsrc hpo) (dual_root_entry K p _ _ hdst hpo)
    (dual_root_entry_left K p _ _ hosrc hpo) (dual_root_entry_left K p _ _ hodst hpo)
    (dual_root_entry K p _ _ hroot hpo)]
  rw [bipole_quadratic]
  simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply,
    smul_eq_mul, snd_sub, snd_add, TrivSqZeroExt.algebraMap_eq_inl]
  ring

/-- The vertex correction is unchanged by the dual rank-one variation. -/
theorem rootCorrection_vertex_dual [DecidableEq V]
    (G : Network V E) (K : Matrix V V ℝ) (p : V → ℝ) (x o : V)
    (hpo : p o = 0) (hx : K x o = 1) (hox : K o x = 1) (hroot : K o o = 1) :
    let Kε := K.map (algebraMap ℝ ℝ[ε]) - (ε : ℝ[ε]) •
      vecMulVec (algebraMap ℝ ℝ[ε] ∘ p) (algebraMap ℝ ℝ[ε] ∘ p)
    rootCorrection G Kε (Sum.inl x) o = -1 := by
  dsimp only
  exact rootCorrection_vertex G _ x o
    (dual_root_entry K p _ _ hx hpo) (dual_root_entry_left K p _ _ hox hpo)
    (dual_root_entry K p _ _ hroot hpo)

private theorem pinnedGreen_root_column [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (x : V) :
    pinnedGreen G w o x o = 1 := by
  rw [(pinnedGreen_isSymm G w o hconn hw).apply]
  exact congrFun (pinnedGreen_row G w o hconn hw) x

private theorem pinnedGreen_potential_root [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E) :
    (pinnedGreen G w o *ᵥ bipole G e) o = 0 := by
  change pinnedGreen G w o o ⬝ᵥ bipole G e = 0
  rw [pinnedGreen_row G w o hconn hw]
  simp [dotProduct, bipole, unitVector, Finset.sum_sub_distrib]

/-- The edge root correction for the actual dual-weight pinned Green matrix.
The marked index may be arbitrary; only the Green matrix varies here. -/
theorem pinnedGreen_rootCorrection_edge_snd
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    (e g : E) :
    let p := pinnedGreen G w o *ᵥ bipole G e
    (rootCorrection G (pinnedGreen G
      (WardWeightVariation.dualWeights w e) o) (Sum.inr g) o).snd =
        (p (G.dst g) - p (G.src g)) ^ 2 := by
  dsimp only
  rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
  exact rootCorrection_edge_snd G _ _ g o
    (pinnedGreen_potential_root G w o hconn hw e)
    (pinnedGreen_root_column G w o hconn hw _)
    (pinnedGreen_root_column G w o hconn hw _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)

/-- The vertex correction at the actual dual-weight pinned Green matrix is
still the constant `-1`. -/
theorem pinnedGreen_rootCorrection_vertex_dual
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (o x : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) (e : E) :
    rootCorrection G (pinnedGreen G
      (WardWeightVariation.dualWeights w e) o) (Sum.inl x) o = -1 := by
  rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
  exact rootCorrection_vertex_dual G _ _ x o
    (pinnedGreen_potential_root G w o hconn hw e)
    (pinnedGreen_root_column G w o hconn hw _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)

/-- Keeping the explicit edge coefficient fixed gives `-w_g` times the
positive squared voltage difference.  This is the sign entering the root
insertion coefficient; no sign is absorbed into `b_g`. -/
theorem indexCoefficient_mul_rootCorrection_edge_snd
    [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (e g : E) (hg : g ≠ e)
    (K : Matrix V V ℝ) (p : V → ℝ) (o : V)
    (hpo : p o = 0)
    (hsrc : K (G.src g) o = 1) (hdst : K (G.dst g) o = 1)
    (hosrc : K o (G.src g) = 1) (hodst : K o (G.dst g) = 1)
    (hroot : K o o = 1) :
    let Kε := K.map (algebraMap ℝ ℝ[ε]) - (ε : ℝ[ε]) •
      vecMulVec (algebraMap ℝ ℝ[ε] ∘ p) (algebraMap ℝ ℝ[ε] ∘ p)
    (indexCoefficient (V := V) (WardWeightVariation.dualWeights w e) (Sum.inr g) *
      rootCorrection G Kε (Sum.inr g) o).snd =
        -(w g) * (p (G.dst g) - p (G.src g)) ^ 2 := by
  dsimp only
  rw [DualNumber.snd_mul, rootCorrection_edge_snd G K p g o hpo hsrc hdst hosrc hodst hroot]
  simp [indexCoefficient, WardWeightVariation.dualWeights, Function.update_of_ne hg,
    TrivSqZeroExt.algebraMap_eq_inl]

/-- The signed edge correction using both actual dual weights and the actual
pinned Green variation.  The exclusion `g ≠ e` keeps the explicit coefficient
fixed, as in the marked response calculation. -/
theorem indexCoefficient_mul_pinnedGreen_rootCorrection_edge_snd
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    (e g : E) (hg : g ≠ e) :
    let p := pinnedGreen G w o *ᵥ bipole G e
    (indexCoefficient (V := V) (WardWeightVariation.dualWeights w e) (Sum.inr g) *
      rootCorrection G (pinnedGreen G
        (WardWeightVariation.dualWeights w e) o) (Sum.inr g) o).snd =
          -(w g) * (p (G.dst g) - p (G.src g)) ^ 2 := by
  dsimp only
  rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
  exact indexCoefficient_mul_rootCorrection_edge_snd G w e g hg _ _ o
    (pinnedGreen_potential_root G w o hconn hw e)
    (pinnedGreen_root_column G w o hconn hw _)
    (pinnedGreen_root_column G w o hconn hw _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)
    (congrFun (pinnedGreen_row G w o hconn hw) _)

/-- Comparing with a vanishing full Ward root response reverses the insertion
correction.  With `a_g=-w_g`, the resulting old-index edge coefficient is
therefore the positive `w_g` times the squared voltage difference. -/
theorem old_root_response_of_full_eq_zero [Fintype V] [Fintype E] [CommRing A]
    (G : Network V E) (w : E → DualNumber A) (z : A)
    (D : Finset (V ⊕ E)) (K : Matrix V V (DualNumber A)) (g : E) (o : V) (c : A)
    (hfull : ResponseExtension.response G w z Finset.univ K (fun _ : Unit => o) = 0)
    (hcompare :
      ResponseExtension.response G w z Finset.univ K (fun _ : Unit => o) -
        ResponseExtension.response G w z D K (fun _ : Unit => o) =
          (indexCoefficient (V := V) w (Sum.inr g)).fst * c) :
    ResponseExtension.response G w z D K (fun _ : Unit => o) = (w g).fst * c := by
  rw [hfull] at hcompare
  change ResponseExtension.response G w z D K (fun _ : Unit => o) = (w g).fst * c
  change (0 : A) - ResponseExtension.response G w z D K (fun _ : Unit => o) =
    -(w g).fst * c at hcompare
  linear_combination -hcompare

/-- Actual pinned/Green form of the old-index coefficient.  The full Ward root
vanishing is an explicit hypothesis, so this inserts no unproved Ward identity.
The old response is `+w_g` times the squared voltage difference. -/
theorem old_pinned_root_response_of_full_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (w : E → ℝ) (o : V) (e g : E) (z : ℝ)
    (D : Finset (V ⊕ E)) :
    let p := pinnedGreen G w o *ᵥ bipole G e
    ResponseExtension.response G (WardWeightVariation.dualWeights w e)
        z Finset.univ
        (pinnedGreen G (WardWeightVariation.dualWeights w e) o) (fun _ : Unit => o) = 0 →
      ResponseExtension.response G (WardWeightVariation.dualWeights w e)
          z Finset.univ
          (pinnedGreen G (WardWeightVariation.dualWeights w e) o) (fun _ : Unit => o) -
        ResponseExtension.response G (WardWeightVariation.dualWeights w e)
          z D
          (pinnedGreen G (WardWeightVariation.dualWeights w e) o) (fun _ : Unit => o) =
        (indexCoefficient (V := V) (WardWeightVariation.dualWeights w e) (Sum.inr g)).fst *
          (p (G.dst g) - p (G.src g)) ^ 2 →
      ResponseExtension.response G (WardWeightVariation.dualWeights w e)
          z D
          (pinnedGreen G (WardWeightVariation.dualWeights w e) o) (fun _ : Unit => o) =
        w g * (p (G.dst g) - p (G.src g)) ^ 2 := by
  dsimp only
  intro hfull hcompare
  have h := old_root_response_of_full_eq_zero G (WardWeightVariation.dualWeights w e)
    z D (pinnedGreen G (WardWeightVariation.dualWeights w e) o) g o
    (((pinnedGreen G w o *ᵥ bipole G e) (G.dst g) -
      (pinnedGreen G w o *ᵥ bipole G e) (G.src g)) ^ 2) hfull hcompare
  by_cases hg : g = e
  · subst g
    simpa [WardWeightVariation.dualWeights, TrivSqZeroExt.algebraMap_eq_inl] using h
  · simpa [WardWeightVariation.dualWeights, Function.update_of_ne hg,
      TrivSqZeroExt.algebraMap_eq_inl] using h

end LargeFugacity.ResponseRoot

end
