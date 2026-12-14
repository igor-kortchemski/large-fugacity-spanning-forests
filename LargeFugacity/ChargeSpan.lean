module

public import LargeFugacity.Pinned
public import Mathlib.LinearAlgebra.Dual.Lemmas

import Mathlib.Tactic

/-!
# Anchored charges and the first span step

This file implements the all-label charge update of `lem:span`.  Families are
lists, and an update retains the whole old list before appending one child for
every old charge and every edge label.  In particular, zero charges and
repeated charges are not discarded.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.ChargeSpan

open ForestCorrelations Matrix
open LargeFugacity.Pinned

universe u v

variable {V : Type u} {E : Type v}

/-- Zero-sum functions supported in `U`. -/
def Dip [Fintype V] (U : Set V) : Submodule ℝ (V → ℝ) where
  carrier := {ξ | Function.support ξ ⊆ U ∧ ∑ x, ξ x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro ξ η hξ hη
    constructor
    · intro x hx
      by_cases hξx : ξ x = 0
      · apply hη.1
        intro hηx
        exact hx (by simp [hξx, hηx])
      · exact hξ.1 hξx
    · simp only [Pi.add_apply, Finset.sum_add_distrib, hξ.2, hη.2, add_zero]
  smul_mem' := by
    intro c ξ hξ
    constructor
    · intro x hx
      apply hξ.1
      intro hξx
      exact hx (by simp [hξx])
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hξ.2, mul_zero]

@[simp] theorem mem_Dip [Fintype V] {U : Set V} {ξ : V → ℝ} :
    ξ ∈ Dip U ↔ Function.support ξ ⊆ U ∧ ∑ x, ξ x = 0 := Iff.rfl

/-- A charge together with its positive external weight. -/
abbrev WeightedCharge (V : Type u) := (V → ℝ) × ℝ

/-- Positively weighted charge families retain list multiplicities. -/
abbrev ChargeFamily (V : Type u) := List (WeightedCharge V)

/-- The charges occurring in a family, forgetting only their weights. -/
def chargeSet (ℒ : ChargeFamily V) : Set (V → ℝ) :=
  {ξ | ∃ α, (ξ, α) ∈ ℒ}

/-- The linear span of the charges in a family. -/
def familySpan (ℒ : ChargeFamily V) : Submodule ℝ (V → ℝ) :=
  Submodule.span ℝ (chargeSet ℒ)

/-- The grounded potential of a charge. -/
def potential [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (ξ : V → ℝ) : V → ℝ :=
  pinnedGreen G w o *ᵥ ξ

/-- The union of the supports of the potentials of a family. -/
def potentialSupport [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (ℒ : ChargeFamily V) : Set V :=
  {x | ∃ c ∈ ℒ, potential G w o c.1 x ≠ 0}

/-- A set together with both endpoints of all edge labels joining it to a
vertex. -/
def closedNeighborhood (G : Network V E) (A : Set V) : Set V :=
  {x | x ∈ A ∨ ∃ g : E,
    (G.src g = x ∧ G.dst g ∈ A) ∨ (G.dst g = x ∧ G.src g ∈ A)}

/-- The anchored update associated with one old charge and one edge label. -/
def updatedCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ) (g : E) : V → ℝ :=
  let p := potential G w o ξ
  p (G.dst g) • unitVector (G.src g) - p (G.src g) • unitVector (G.dst g) -
    (p (G.dst g) - p (G.src g)) • unitVector a

/-- Retain every parent, then append every edge-labelled child. -/
def updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ℒ : ChargeFamily V) : ChargeFamily V :=
  ℒ ++ ℒ.flatMap fun c => Finset.univ.toList.map fun g =>
    (updatedCharge G w o a c.1 g, c.2 * w g)

theorem closedNeighborhood_mono (G : Network V E) {A B : Set V} (hAB : A ⊆ B) :
    closedNeighborhood G A ⊆ closedNeighborhood G B := by
  rintro x (hx | ⟨g, hx | hx⟩)
  · exact Or.inl (hAB hx)
  · exact Or.inr ⟨g, Or.inl ⟨hx.1, hAB hx.2⟩⟩
  · exact Or.inr ⟨g, Or.inr ⟨hx.1, hAB hx.2⟩⟩

/-- The initial positively weighted bipole. -/
def initialFamily [DecidableEq V] (G : Network V E) (e : E) : ChargeFamily V :=
  [(bipole G e, 1)]

/-- Positivity of every external family weight. -/
def PositiveWeights (ℒ : ChargeFamily V) : Prop := ∀ c ∈ ℒ, 0 < c.2

@[simp] theorem sum_unitVector [Fintype V] [DecidableEq V] (x : V) :
    ∑ y, unitVector (R := ℝ) x y = 1 := by
  classical
  simp [unitVector]

@[simp] theorem sum_mul_unitVector [Fintype V] [DecidableEq V] (ξ : V → ℝ) (a : V) :
    ∑ x, ξ x * unitVector a x = ξ a := by
  classical
  simp [unitVector, Pi.single_apply]

@[simp] theorem sum_unitVector_mul [Fintype V] [DecidableEq V] (h : V → ℝ) (a : V) :
    ∑ x, unitVector a x * h x = h a := by
  classical
  simp [unitVector, Pi.single_apply]

@[simp] theorem sum_mul_unitVector_mul [Fintype V] [DecidableEq V]
    (c : ℝ) (h : V → ℝ) (a : V) :
    ∑ x, c * unitVector a x * h x = c * h a := by
  calc
    _ = ∑ x, c * (unitVector a x * h x) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [mul_assoc]
    _ = c * ∑ x, unitVector a x * h x := (Finset.mul_sum _ _ _).symm
    _ = c * h a := by rw [sum_unitVector_mul]

/-- Every anchored update is zero-sum. -/
theorem sum_updatedCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ) (g : E) :
    ∑ x, updatedCharge G w o a ξ g x = 0 := by
  classical
  simp [updatedCharge, ← Finset.mul_sum]

theorem mem_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} {c : WeightedCharge V} :
    c ∈ updatedFamily G w o a ℒ ↔ c ∈ ℒ ∨ ∃ d ∈ ℒ, ∃ g : E,
      c = (updatedCharge G w o a d.1 g, d.2 * w g) := by
  classical
  simp only [updatedFamily, List.mem_append, List.mem_flatMap, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨d, hd, g, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, g, rfl⟩
  · rintro (h | ⟨d, hd, g, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨d, hd, g, rfl⟩

theorem parent_mem_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V}
    {c : WeightedCharge V} (hc : c ∈ ℒ) : c ∈ updatedFamily G w o a ℒ :=
  (mem_updatedFamily G w o a).2 (Or.inl hc)

theorem child_mem_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V}
    {c : WeightedCharge V} (hc : c ∈ ℒ) (g : E) :
    (updatedCharge G w o a c.1 g, c.2 * w g) ∈ updatedFamily G w o a ℒ :=
  (mem_updatedFamily G w o a).2 (Or.inr ⟨c, hc, g, rfl⟩)

theorem chargeSet_subset_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} :
    chargeSet ℒ ⊆ chargeSet (updatedFamily G w o a ℒ) := by
  rintro ξ ⟨α, hξ⟩
  exact ⟨α, parent_mem_updatedFamily G w o a hξ⟩

theorem familySpan_le_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} :
    familySpan ℒ ≤ familySpan (updatedFamily G w o a ℒ) :=
  Submodule.span_mono (chargeSet_subset_updatedFamily G w o a)

theorem potentialSupport_subset_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} :
    potentialSupport G w o ℒ ⊆ potentialSupport G w o (updatedFamily G w o a ℒ) := by
  rintro x ⟨c, hc, hx⟩
  exact ⟨c, parent_mem_updatedFamily G w o a hc, hx⟩

theorem closedNeighborhood_potentialSupport_le_updatedFamily
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} :
    closedNeighborhood G (potentialSupport G w o ℒ) ⊆
      closedNeighborhood G (potentialSupport G w o (updatedFamily G w o a ℒ)) :=
  closedNeighborhood_mono G (potentialSupport_subset_updatedFamily G w o a)

theorem positiveWeights_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V}
    (hℒ : PositiveWeights ℒ) (hw : ∀ g, 0 < w g) :
    PositiveWeights (updatedFamily G w o a ℒ) := by
  intro c hc
  rcases (mem_updatedFamily G w o a).1 hc with hc | ⟨d, hd, g, rfl⟩
  · exact hℒ c hc
  · exact mul_pos (hℒ d hd) (hw g)

/-- A linear functional on finite functions is its finite unit-vector
expansion. -/
theorem linearMap_apply_eq_sum [Fintype V] [DecidableEq V]
    (F : (V → ℝ) →ₗ[ℝ] ℝ) (ξ : V → ℝ) :
    F ξ = ∑ x, ξ x * F (unitVector x) := by
  classical
  have hrepr : ξ = ∑ x, ξ x • unitVector x := by
    funext y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVector]
    simp [Pi.single_apply]
  conv_lhs => rw [hrepr]
  simp [map_sum, map_smul]

/-- Subtracting the value at `a` does not change the pairing with a zero-sum
charge. -/
theorem linearMap_apply_eq_sum_sub [Fintype V] [DecidableEq V]
    (F : (V → ℝ) →ₗ[ℝ] ℝ) (ξ : V → ℝ) (a : V) (hξ : ∑ x, ξ x = 0) :
    F ξ = ∑ x, ξ x * (F (unitVector x) - F (unitVector a)) := by
  rw [linearMap_apply_eq_sum]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hξ, zero_mul, sub_zero]

/-- The pairing responsible for the anchored edge relation. -/
theorem sum_updatedCharge_mul [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ) (g : E) (h : V → ℝ) :
    (∑ x, updatedCharge G w o a ξ g x * h x) =
      potential G w o ξ (G.dst g) * h (G.src g) -
        potential G w o ξ (G.src g) * h (G.dst g) -
          (potential G w o ξ (G.dst g) - potential G w o ξ (G.src g)) * h a := by
  classical
  simp [updatedCharge, sub_mul]

/-- Every child charge is supported in the closed neighbourhood of the old
potential support. -/
theorem updatedCharge_support [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V}
    {c : WeightedCharge V} (hc : c ∈ ℒ) (g : E)
    (ha : a ∈ closedNeighborhood G (potentialSupport G w o ℒ)) :
    Function.support (updatedCharge G w o a c.1 g) ⊆
      closedNeighborhood G (potentialSupport G w o ℒ) := by
  classical
  intro x hx
  by_contra hxN
  apply hx
  have hxa : x ≠ a := fun h => hxN (h ▸ ha)
  have hzero_of_mem {y : V} (hxy : x = y) (hy : potential G w o c.1 y ≠ 0) : False :=
    hxN (hxy ▸ Or.inl ⟨c, hc, hy⟩)
  have hsrc_of (hxy : x = G.src g) : potential G w o c.1 (G.src g) = 0 := by
    by_contra hp
    exact hzero_of_mem hxy hp
  have hdst_of (hxy : x = G.dst g) : potential G w o c.1 (G.dst g) = 0 := by
    by_contra hp
    exact hzero_of_mem hxy hp
  by_cases hxs : x = G.src g
  · have hpd : potential G w o c.1 (G.dst g) = 0 := by
      by_contra hp
      exact hxN (Or.inr ⟨g, Or.inl ⟨hxs.symm, ⟨c, hc, hp⟩⟩⟩)
    simp [updatedCharge, unitVector, hxs, hsrc_of hxs, hpd]
  · by_cases hxd : x = G.dst g
    · have hps : potential G w o c.1 (G.src g) = 0 := by
        by_contra hp
        exact hxN (Or.inr ⟨g, Or.inr ⟨hxd.symm, ⟨c, hc, hp⟩⟩⟩)
      simp [updatedCharge, unitVector, hxd, hdst_of hxd, hps]
    · simp [updatedCharge, unitVector, hxa, hxs, hxd]

/-- The whole enlarged family lies in the next dipole submodule if the old
family lies in `Dip U`. -/
theorem updatedFamily_mem_Dip [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V} {U : Set V}
    (hℒ : ∀ c ∈ ℒ, c.1 ∈ Dip U)
    (hUN : U ⊆ closedNeighborhood G (potentialSupport G w o ℒ))
    (ha : a ∈ closedNeighborhood G (potentialSupport G w o ℒ)) :
    ∀ c ∈ updatedFamily G w o a ℒ,
      c.1 ∈ Dip (closedNeighborhood G (potentialSupport G w o ℒ)) := by
  intro c hc
  rcases (mem_updatedFamily G w o a).1 hc with hc | ⟨d, hd, g, rfl⟩
  · exact ⟨(mem_Dip.1 (hℒ c hc)).1.trans hUN, (mem_Dip.1 (hℒ c hc)).2⟩
  · exact ⟨updatedCharge_support G w o a hd g ha, sum_updatedCharge G w o a d.1 g⟩

/-- The truncation of `h` to the support of `p`. -/
def truncate (p h : V → ℝ) : V → ℝ := fun x => if p x = 0 then 0 else h x

@[simp] theorem truncate_apply_of_eq_zero {p h : V → ℝ} {x : V} (hx : p x = 0) :
    truncate p h x = 0 := by simp [truncate, hx]

@[simp] theorem truncate_apply_of_ne_zero {p h : V → ℝ} {x : V} (hx : p x ≠ 0) :
    truncate p h x = h x := by simp [truncate, hx]

/-- Entrywise formula for the weighted Laplacian. -/
theorem weightedLaplacian_mulVec_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (q : V → ℝ) (x : V) :
    (weightedLaplacian G w *ᵥ q) x =
      ∑ g, w g * (bipole G g x * (q (G.src g) - q (G.dst g))) := by
  simp [weightedLaplacian, sum_mulVec, smul_mulVec, vecMulVec_mulVec, bipole, Finset.sum_apply]

/-- The pointwise edge identity behind the truncated energy calculation. -/
theorem potential_mul_laplacian_truncate [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p h : V → ℝ)
    (hrel : ∀ g, p (G.dst g) * h (G.src g) = p (G.src g) * h (G.dst g)) {x : V}
    (hx : p x ≠ 0) :
    p x * (weightedLaplacian G w *ᵥ truncate p h) x =
      truncate p h x * (weightedLaplacian G w *ᵥ p) x := by
  rw [weightedLaplacian_mulVec_apply, weightedLaplacian_mulVec_apply,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hxs : x = G.src g
  · subst x
    have hds : G.dst g ≠ G.src g := (G.loopless g).symm
    by_cases hpd : p (G.dst g) = 0
    · simp [bipole, unitVector, hds, hpd, hx]
      ring
    · simp [bipole, unitVector, hds, hpd, hx]
      linear_combination w g * hrel g
  · by_cases hxd : x = G.dst g
    · subst x
      have hsd : G.src g ≠ G.dst g := G.loopless g
      by_cases hps : p (G.src g) = 0
      · simp [bipole, unitVector, hsd, hps, hx]
        ring
      · simp [bipole, unitVector, hsd, hps, hx]
        linear_combination -w g * hrel g
    · simp [bipole, unitVector, hxs, hxd]

/-- Pinned positivity for the truncated annihilator. -/
theorem eq_zero_on_potential_support [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {ξ p h : V → ℝ} (_hp : p = potential G w o ξ)
    (hpoisson : weightedLaplacian G w *ᵥ p = ξ) (hpo : p o = 0)
    {U : Set V} (hsupp : Function.support ξ ⊆ U) (hhU : ∀ x ∈ U, h x = 0)
    (hrel : ∀ g, p (G.dst g) * h (G.src g) = p (G.src g) * h (G.dst g)) :
    ∀ x, p x ≠ 0 → h x = 0 := by
  let q := truncate p h
  have hpoint : ∀ x, q x * (weightedLaplacian G w *ᵥ q) x = 0 := by
    intro x
    by_cases hpx : p x = 0
    · simp [q, hpx]
    · have hid := potential_mul_laplacian_truncate G w p h hrel hpx
      rw [hpoisson] at hid
      have hqξ : q x * ξ x = 0 := by
        by_cases hξx : ξ x = 0
        · simp [hξx]
        · have hxU := hsupp hξx
          simp [q, hpx, hhU x hxU]
      have hL : (weightedLaplacian G w *ᵥ q) x = 0 := by
        apply (mul_eq_zero.mp (hid.trans hqξ)).resolve_left hpx
      simp [hL]
  have henergy : q ⬝ᵥ (weightedLaplacian G w *ᵥ q) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    exact hpoint x
  have hqo : q o = 0 := by simp [q, hpo]
  intro x hpx
  have hq : q x = 0 := by
    rw [eq_of_weightedLaplacian_energy_eq_zero G w hconn hw henergy x o, hqo]
  exact (show h x = q x from by simp [q, hpx]).trans hq

/-- One all-label update enlarges the span from `Dip U` to the dipoles on the
closed neighbourhood of the old potential support. -/
theorem dip_closedNeighborhood_le_updatedFamily_span
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {ℒ : ChargeFamily V} {U : Set V}
    (hprev : Dip U ≤ familySpan ℒ) (hsupp : ∀ c ∈ ℒ, c.1 ∈ Dip U)
    (haU : a ∈ U)
    (_hUN : U ⊆ closedNeighborhood G (potentialSupport G w o ℒ)) :
    Dip (closedNeighborhood G (potentialSupport G w o ℒ)) ≤
      familySpan (updatedFamily G w o a ℒ) := by
  classical
  let W := familySpan (updatedFamily G w o a ℒ)
  intro ξ hξ
  rw [← Submodule.Quotient.mk_eq_zero W]
  apply (Module.forall_dual_apply_eq_zero_iff ℝ (W.mkQ ξ)).1
  intro f
  let F : (V → ℝ) →ₗ[ℝ] ℝ := f.comp W.mkQ
  have hFW : ∀ η, η ∈ W → F η = 0 := by
    intro η hη
    change f (W.mkQ η) = 0
    rw [show W.mkQ η = 0 from (Submodule.Quotient.mk_eq_zero W).2 hη, map_zero]
  let h : V → ℝ := fun x => F (unitVector x) - F (unitVector a)
  have hhU : ∀ x ∈ U, h x = 0 := by
    intro x hxU
    have hb : unitVector (R := ℝ) x - unitVector a ∈ Dip U := by
      constructor
      · intro y hy
        by_cases hyx : y = x
        · exact hyx ▸ hxU
        · have hya : y = a := by
            by_contra hya
            exact hy (by simp [unitVector, hyx, hya])
          exact hya ▸ haU
      · simp [Finset.sum_sub_distrib]
    have hbW := hprev hb
    have hbF : F (unitVector (R := ℝ) x - unitVector a) = 0 := by
      apply hFW
      exact familySpan_le_updatedFamily G w o a hbW
    simpa [h] using hbF
  have hrel : ∀ c ∈ ℒ, ∀ g : E,
      potential G w o c.1 (G.dst g) * h (G.src g) =
        potential G w o c.1 (G.src g) * h (G.dst g) := by
    intro c hc g
    have hcF : F (updatedCharge G w o a c.1 g) = 0 := by
      apply hFW
      apply Submodule.subset_span
      exact ⟨c.2 * w g, child_mem_updatedFamily G w o a hc g⟩
    rw [linearMap_apply_eq_sum_sub F _ a (sum_updatedCharge G w o a c.1 g),
      sum_updatedCharge_mul] at hcF
    apply sub_eq_zero.1
    simpa [h] using hcF
  have hhA : ∀ x ∈ potentialSupport G w o ℒ, h x = 0 := by
    rintro x ⟨c, hc, hx⟩
    have hcD := mem_Dip.1 (hsupp c hc)
    have hpoisson := groundedPoisson_pinnedGreen G w o hconn hw c.1 hcD.2
    exact eq_zero_on_potential_support G w o hconn hw rfl hpoisson.1 hpoisson.2
      hcD.1 hhU (hrel c hc) x hx
  have hhN : ∀ x ∈ closedNeighborhood G (potentialSupport G w o ℒ), h x = 0 := by
    intro x hx
    rcases hx with hx | ⟨g, hx | hx⟩
    · exact hhA x hx
    · rcases hx with ⟨rfl, hA⟩
      obtain ⟨c, hc, hpc⟩ := hA
      have hzero := hhA (G.dst g) ⟨c, hc, hpc⟩
      have hr := hrel c hc g
      rw [hzero, mul_zero] at hr
      exact ((mul_eq_zero.mp hr).resolve_left hpc)
    · rcases hx with ⟨rfl, hA⟩
      obtain ⟨c, hc, hpc⟩ := hA
      have hzero := hhA (G.src g) ⟨c, hc, hpc⟩
      have hr := hrel c hc g
      rw [hzero, mul_zero] at hr
      exact ((mul_eq_zero.mp hr.symm).resolve_left hpc)
  change F ξ = 0
  rw [linearMap_apply_eq_sum_sub F ξ a (mem_Dip.1 hξ).2]
  apply Finset.sum_eq_zero
  intro x hx
  have hxN := (mem_Dip.1 hξ).1
  by_cases hξx : ξ x = 0
  · simp [hξx]
  · have hxU := hxN hξx
    have hh := hhN x hxU
    exact mul_eq_zero_of_right _ hh

/-- The potential of every charge in the family span is supported on the
union of the potential supports of its generators. -/
theorem potential_support_of_mem_familySpan [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) {ℒ : ChargeFamily V}
    {ξ : V → ℝ} (hξ : ξ ∈ familySpan ℒ) :
    Function.support (potential G w o ξ) ⊆ potentialSupport G w o ℒ := by
  change ξ ∈ Submodule.span ℝ (chargeSet ℒ) at hξ
  induction hξ using Submodule.span_induction with
  | mem ξ hξ =>
      obtain ⟨α, hξ⟩ := hξ
      exact fun x hx => ⟨(ξ, α), hξ, hx⟩
  | zero => simp [potential]
  | add ξ η hξ hη ihξ ihη =>
      intro x hx
      change (pinnedGreen G w o *ᵥ (ξ + η)) x ≠ 0 at hx
      have hadd : potential G w o ξ x + potential G w o η x ≠ 0 := by
        simpa only [potential, mulVec_add, Pi.add_apply] using hx
      by_cases hxξ : potential G w o ξ x = 0
      · exact ihη (by simpa [hxξ] using hadd)
      · exact ihξ hxξ
  | smul c ξ hξ ih =>
      intro x hx
      apply ih
      intro hzero
      change (pinnedGreen G w o *ᵥ ξ) x = 0 at hzero
      apply hx
      change (pinnedGreen G w o *ᵥ (c • ξ)) x = 0
      rw [mulVec_smul]
      change c * (pinnedGreen G w o *ᵥ ξ) x = 0
      rw [hzero, mul_zero]

/-- The support consequence in `lem:span`, in exact single-step form. -/
theorem dip_potentialSupport [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) {ℒ : ChargeFamily V} {U : Set V}
    (hprev : Dip U ≤ familySpan ℒ) {ξ : V → ℝ} (hξ : ξ ∈ Dip U) :
    Function.support (potential G w o ξ) ⊆ potentialSupport G w o ℒ :=
  potential_support_of_mem_familySpan G w o (hprev hξ)

theorem positiveWeights_initialFamily [DecidableEq V] (G : Network V E) (e : E) :
    PositiveWeights (initialFamily G e) := by
  intro c hc
  simp [initialFamily] at hc
  subst c
  exact zero_lt_one

theorem initialFamily_mem_Dip [Fintype V] [DecidableEq V] (G : Network V E) (e : E) :
    ∀ c ∈ initialFamily G e, c.1 ∈ Dip {G.src e, G.dst e} := by
  intro c hc
  simp [initialFamily] at hc
  subst c
  constructor
  · intro x hx
    by_cases hxs : x = G.src e
    · subst x
      simp
    · by_cases hxd : x = G.dst e
      · subst x
        simp
      · exact False.elim (hx (by simp [bipole, unitVector, hxs, hxd]))
  · simp [bipole, Finset.sum_sub_distrib]

/-- The initial family spans the dipoles on the two endpoints. -/
theorem dip_pair_le_initialFamily_span [Fintype V] [DecidableEq V]
    (G : Network V E) (e : E) :
    Dip {G.src e, G.dst e} ≤ familySpan (initialFamily G e) := by
  classical
  intro ξ hξ
  rcases mem_Dip.1 hξ with ⟨hsupp, hsum⟩
  rw [familySpan]
  have hb : bipole (R := ℝ) G e ∈ chargeSet (initialFamily G e) := ⟨1, by simp [initialFamily]⟩
  have hmem : bipole (R := ℝ) G e ∈ Submodule.span ℝ (chargeSet (initialFamily G e)) :=
    Submodule.subset_span hb
  have hscalar := Submodule.smul_mem (Submodule.span ℝ (chargeSet (initialFamily G e))) (ξ (G.src e)) hmem
  · convert hscalar using 1
    funext x
    by_cases hxs : x = G.src e
    · subst x
      simp [bipole, unitVector, G.loopless e]
    · by_cases hxd : x = G.dst e
      · subst x
        have hsum_pair : ξ (G.src e) + ξ (G.dst e) = 0 := by
          have hs : ∑ x, ξ x = ∑ x ∈ ({G.src e, G.dst e} : Finset V), ξ x := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro x hxuniv hxpair
            by_contra hξx
            exact hxpair (by simpa using hsupp hξx)
          have hs0 : (∑ x ∈ ({G.src e, G.dst e} : Finset V), ξ x) = 0 := hs ▸ hsum
          simpa [G.loopless e] using hs0
        simp [bipole, unitVector, G.loopless e]
        linarith
      · have hzero : ξ x = 0 := by
          by_contra hξx
          have := hsupp hξx
          simp [hxs, hxd] at this
        simp [bipole, unitVector, hxs, hxd, hzero]

end LargeFugacity.ChargeSpan

end
