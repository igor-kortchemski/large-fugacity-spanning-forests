module

public import LargeFugacity.ChargeSpan
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Tactic

/-!
# Completing the square for the updated charges

This file proves the coordinate calculation in Proposition 4.2.  The edge
charge is split into its unanchored part and its anchor correction.  The same
split identifies the residual response on an arbitrary finite vertex list.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.GreenSquare

open ForestCorrelations Matrix
open LargeFugacity.Pinned LargeFugacity.ChargeSpan

universe u v t

variable {V : Type u} {E : Type v} {ι : Type t}

/-- The potential drop used in the charge update, with the destination first. -/
def edgeDifference [DecidableEq V] (G : Network V E) (p : V → ℝ) (g : E) : ℝ :=
  p (G.dst g) - p (G.src g)

/-- The unanchored charged attached to an edge and a potential. -/
def unanchoredCharge [DecidableEq V] (G : Network V E) (p : V → ℝ) (g : E) : V → ℝ :=
  p (G.dst g) • unitVector (G.src g) - p (G.src g) • unitVector (G.dst g)

/-- The edge charge after subtracting its correction at the anchor `a`. -/
def anchoredCharge [DecidableEq V] (G : Network V E) (p : V → ℝ) (a : V) (g : E) : V → ℝ :=
  unanchoredCharge G p g - edgeDifference G p g • unitVector a

/-- `ChargeSpan.updatedCharge` is the anchored charge of the grounded potential. -/
theorem updatedCharge_eq_anchoredCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ) (g : E) :
    updatedCharge G w o a ξ g = anchoredCharge G (potential G w o ξ) a g := rfl

/-- The unanchored coordinate calculation, before using the Poisson equation. -/
theorem weighted_unanchoredCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p : V → ℝ) :
    (∑ g, (w g * edgeDifference G p g) • unanchoredCharge G p g) =
      p * (weightedLaplacian G w *ᵥ p) - weightedLaplacian G w *ᵥ (p * p) := by
  classical
  funext x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply]
  rw [ChargeSpan.weightedLaplacian_mulVec_apply,
    ChargeSpan.weightedLaplacian_mulVec_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g hg
  by_cases hxs : x = G.src g
  · subst x
    have hds : G.dst g ≠ G.src g := (G.loopless g).symm
    simp [unanchoredCharge, edgeDifference, bipole, unitVector, hds]
    ring
  · by_cases hxd : x = G.dst g
    · subst x
      have hsd : G.src g ≠ G.dst g := G.loopless g
      simp [unanchoredCharge, edgeDifference, bipole, unitVector, hxs]
      ring
    · simp [unanchoredCharge, edgeDifference, bipole, unitVector, hxs, hxd]

/-- The anchor corrections carry the quadratic energy of the potential. -/
theorem weighted_anchorCorrection [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p ξ : V → ℝ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (a : V) :
    (∑ g, (w g * edgeDifference G p g) •
        (edgeDifference G p g • unitVector (R := ℝ) a)) =
      (p ⬝ᵥ ξ) • unitVector a := by
  have henergy : p ⬝ᵥ ξ = ∑ g, w g * edgeDifference G p g ^ 2 := by
    rw [← hpoisson, Pinned.dotProduct_weightedLaplacian_mulVec]
    apply Finset.sum_congr rfl
    intro g hg
    simp only [edgeDifference]
    ring
  rw [henergy, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro g hg
  simp only [smul_smul]
  ring

/-- The exact coordinate identity for a potential satisfying `Lp = ξ`. -/
theorem weighted_anchoredCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p ξ : V → ℝ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (a : V) :
    (∑ g, (w g * edgeDifference G p g) • anchoredCharge G p a g) =
      p * ξ - (p ⬝ᵥ ξ) • unitVector a - weightedLaplacian G w *ᵥ (p * p) := by
  simp only [anchoredCharge, smul_sub, Finset.sum_sub_distrib]
  rw [weighted_unanchoredCharge, weighted_anchorCorrection G w p ξ hpoisson,
    hpoisson]
  abel

/-- The coordinate identity for the actual `ChargeSpan.updatedCharge`. -/
theorem weighted_updatedCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ)
    (hξ : ∑ x, ξ x = 0)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e) :
    (∑ g, (w g * edgeDifference G (potential G w o ξ) g) •
        updatedCharge G w o a ξ g) =
      potential G w o ξ * ξ - (potential G w o ξ ⬝ᵥ ξ) • unitVector a -
        weightedLaplacian G w *ᵥ (potential G w o ξ * potential G w o ξ) := by
  have hpoisson := (groundedPoisson_pinnedGreen G w o hconn hw ξ hξ).1
  simpa only [updatedCharge_eq_anchoredCharge] using
    weighted_anchoredCharge G w (potential G w o ξ) ξ hpoisson a

/-- The unanchored response at one external vertex. -/
def edgeResponse [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (p : V → ℝ) (g : E) (x : V) : ℝ :=
  potential G w o (unanchoredCharge G p g) x

/-- The anchor response at one external vertex. -/
def anchorResponse [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a x : V) : ℝ :=
  potential G w o (unitVector a) x

/-- On a vertex restriction, `v-dc` is the potential of the anchored charge. -/
theorem edgeResponse_sub_anchorResponse [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (p : V → ℝ) (a : V) (g : E) (x : V) :
    edgeResponse G w o p g x - edgeDifference G p g * anchorResponse G w o a x =
      potential G w o (anchoredCharge G p a g) x := by
  simp [edgeResponse, anchorResponse, potential, anchoredCharge, mulVec_sub,
    mulVec_smul]

/-- The weighted updated charge restricted to arbitrary external vertices. -/
theorem weighted_response_eq_potential [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (p ξ : V → ℝ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (a : V) (R : ι → V) (j : ι) :
    (∑ g, w g * edgeDifference G p g *
      (edgeResponse G w o p g (R j) - edgeDifference G p g * anchorResponse G w o a (R j))) =
      potential G w o
        (p * ξ - (p ⬝ᵥ ξ) • unitVector a - weightedLaplacian G w *ᵥ (p * p)) (R j) := by
  simp only [edgeResponse_sub_anchorResponse]
  change _ = (pinnedGreen G w o *ᵥ _) (R j)
  rw [← weighted_anchoredCharge G w p ξ hpoisson a]
  simp [potential, mulVec_sum, mulVec_smul, Finset.sum_apply, mul_assoc]

/-- The unanchored-minus-anchor charge belongs to `Dip U` when `ξ` does and the
anchor lies in `U`. -/
theorem potential_mul_sub_anchor_mem_Dip [Fintype V] [DecidableEq V]
    {U : Set V} {p ξ : V → ℝ} (hξ : ξ ∈ Dip U) {a : V} (ha : a ∈ U) :
    p * ξ - (p ⬝ᵥ ξ) • unitVector a ∈ Dip U := by
  classical
  rw [mem_Dip] at hξ ⊢
  constructor
  · intro x hx
    by_cases hξx : ξ x = 0
    · have hxa : x = a := by
        by_contra hxa
        apply hx
        simp [unitVector, hξx, hxa]
      simpa [hxa] using ha
    · exact hξ.1 hξx
  · simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ChargeSpan.sum_unitVector, mul_one]
    simp [dotProduct]

/-- The total charge in the weighted Laplacian has sum zero. -/
theorem sum_weightedLaplacian_mulVec [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (q : V → ℝ) :
    ∑ x, (weightedLaplacian G w *ᵥ q) x = 0 := by
  have h := (Pinned.weightedLaplacian_isSymm G w).dotProduct_mulVec_comm
    (x := fun _ : V => (1 : ℝ)) (y := q)
  rw [Pinned.weightedLaplacian_mulVec_one, dotProduct_zero] at h
  simpa [dotProduct] using h

section GroundedVanishing

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- The zero cross term on any vertex restriction on which every potential of
`Dip U` vanishes and on which `p` itself vanishes. -/
theorem weighted_response_cross_eq_zero
    (G : Network V E) (w : E → ℝ) (o : V) (p ξ : V → ℝ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (hpo : p o = 0)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {U : Set V} (hξ : ξ ∈ Dip U) {a : V} (ha : a ∈ U) {R : ι → V}
    (hDip : ∀ η ∈ Dip U, ∀ j, potential G w o η (R j) = 0)
    (hpR : ∀ j, p (R j) = 0) (j : ι) :
    (∑ g, w g * edgeDifference G p g *
      (edgeResponse G w o p g (R j) - edgeDifference G p g * anchorResponse G w o a (R j))) = 0 := by
  rw [weighted_response_eq_potential G w o p ξ hpoisson a R j]
  have hD : p * ξ - (p ⬝ᵥ ξ) • unitVector a ∈ Dip U :=
    potential_mul_sub_anchor_mem_Dip hξ ha
  have hsquare : potential G w o (weightedLaplacian G w *ᵥ (p * p)) = p * p := by
    apply groundedPoisson_unique G w o hconn hw
      (groundedPoisson_pinnedGreen G w o hconn hw _
        (sum_weightedLaplacian_mulVec G w (p * p))).1
      (groundedPoisson_pinnedGreen G w o hconn hw _
        (sum_weightedLaplacian_mulVec G w (p * p))).2 rfl
    simp [hpo]
  rw [show potential G w o
        (p * ξ - (p ⬝ᵥ ξ) • unitVector a - weightedLaplacian G w *ᵥ (p * p)) =
      potential G w o (p * ξ - (p ⬝ᵥ ξ) • unitVector a) -
        potential G w o (weightedLaplacian G w *ᵥ (p * p)) by
    simp [potential, mulVec_sub]]
  simp [hDip _ hD j, hsquare, hpR j]

end GroundedVanishing

/-- The exact sum of squares.  No positivity or invertibility of the external
matrix is needed: both cross terms vanish by bilinearity. -/
theorem weighted_difference_of_squares [Fintype E] [Fintype ι]
    (M : Matrix ι ι ℝ) (w : E → ℝ) (d : E → ℝ) (v : E → ι → ℝ) (c : ι → ℝ)
    (hcross : ∀ j, ∑ g, w g * d g * (v g j - d g * c j) = 0) :
    (∑ g, w g * (d g ^ 2 * (c ⬝ᵥ M *ᵥ c) - v g ⬝ᵥ M *ᵥ v g)) =
      -∑ g, w g * ((v g - d g • c) ⬝ᵥ M *ᵥ (v g - d g • c)) := by
  have hres : (∑ g, (w g * d g) • (v g - d g • c)) = 0 := by
    funext j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcross j
  have hleft : ∑ g, w g * d g * ((v g - d g • c) ⬝ᵥ M *ᵥ c) = 0 := by
    calc
      _ = (∑ g, (w g * d g) • (v g - d g • c)) ⬝ᵥ M *ᵥ c := by
        simp [sum_dotProduct]
      _ = 0 := by rw [hres, zero_dotProduct]
  have hright : ∑ g, w g * d g * (c ⬝ᵥ M *ᵥ (v g - d g • c)) = 0 := by
    calc
      _ = c ⬝ᵥ M *ᵥ (∑ g, (w g * d g) • (v g - d g • c)) := by
        simp [mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul]
      _ = 0 := by rw [hres, mulVec_zero, dotProduct_zero]
  calc
    _ = ∑ g, (-(w g * ((v g - d g • c) ⬝ᵥ M *ᵥ (v g - d g • c))) -
        w g * d g * ((v g - d g • c) ⬝ᵥ M *ᵥ c) -
        w g * d g * (c ⬝ᵥ M *ᵥ (v g - d g • c))) := by
      apply Finset.sum_congr rfl
      intro g hg
      simp only [mulVec_sub, mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul]
      ring
    _ = -∑ g, w g * ((v g - d g • c) ⬝ᵥ M *ᵥ (v g - d g • c)) -
        (∑ g, w g * d g * ((v g - d g • c) ⬝ᵥ M *ᵥ c)) -
        (∑ g, w g * d g * (c ⬝ᵥ M *ᵥ (v g - d g • c))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    _ = -∑ g, w g * ((v g - d g • c) ⬝ᵥ M *ᵥ (v g - d g • c)) := by
      rw [hleft, hright, sub_zero, sub_zero]


/-- Proposition 4.2's difference of squares on the actual Green responses. -/
theorem weighted_response_difference_of_squares [Fintype V] [Fintype E] [Fintype ι]
    [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (p ξ : V → ℝ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (hpo : p o = 0)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
    {U : Set V} (hξ : ξ ∈ Dip U) {a : V} (ha : a ∈ U) {R : ι → V}
    (hDip : ∀ η ∈ Dip U, ∀ j, potential G w o η (R j) = 0)
    (hpR : ∀ j, p (R j) = 0) (M : Matrix ι ι ℝ) :
    let d := edgeDifference G p
    let v := fun g j => edgeResponse G w o p g (R j)
    let c := fun j => anchorResponse G w o a (R j)
    (∑ g, w g * (d g ^ 2 * (c ⬝ᵥ M *ᵥ c) - v g ⬝ᵥ M *ᵥ v g)) =
      -∑ g, w g * ((v g - d g • c) ⬝ᵥ M *ᵥ (v g - d g • c)) := by
  dsimp only
  apply weighted_difference_of_squares
  intro j
  exact weighted_response_cross_eq_zero G w o p ξ hpoisson hpo hconn hw hξ ha hDip hpR j

end LargeFugacity.GreenSquare
