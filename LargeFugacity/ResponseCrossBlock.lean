module

public import LargeFugacity.ChargeRecursion
public import LargeFugacity.WardWeightVariation

/-!
# The constant cross block in Proposition 4.2

The dipole span makes all old vertices equivalent as Green sources at an
exterior vertex. The initial dipole has zero exterior potential, so varying
its marked edge leaves the exterior columns unchanged to first order.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.ResponseCrossBlock

open Matrix ForestCorrelations Pinned ChargeSpan ChargeRecursion WardOperator
open scoped Classical DualNumber

universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Network V E) (w : E → ℝ) (o : V) (e : E)

/-- Every vertex appearing in an old index belongs to the dipole support. -/
theorem slotVertex_mem_U (r : ℕ) (q : Slot V E) (hq : q.1 ∈ D G w o e r) :
    slotVertex G q ∈ U G w o e r := by
  cases r with
  | zero =>
      have h : q.1 = Sum.inr e := hq
      obtain ⟨i, s⟩ := q
      change i = Sum.inr e at h
      subst i
      cases s <;> simp [slotVertex]
  | succ r =>
      change q.1 ∈ Sum.inl '' A G w o e (r + 1) ∪
        Sum.inr '' {g : E | G.src g ∈ A G w o e (r + 1) ∨ G.dst g ∈ A G w o e (r + 1)} at hq
      obtain ⟨i, s⟩ := q
      rcases hq with ⟨x, hx, hi⟩ | ⟨g, hg, hi⟩
      · change Sum.inl x = i at hi
        subst i
        exact Or.inl hx
      · change Sum.inr g = i at hi
        subst i
        cases s
        · rcases hg with h | h
          · exact Or.inl h
          · exact Or.inr ⟨g, Or.inl ⟨rfl, h⟩⟩
        · rcases hg with h | h
          · exact Or.inr ⟨g, Or.inr ⟨rfl, h⟩⟩
          · exact Or.inl h

private theorem unit_sub_unit_mem_Dip {S : Set V} {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    unitVector x - unitVector y ∈ Dip S := by
  apply mem_Dip.mpr
  constructor
  · intro j hj
    by_cases hjx : j = x
    · exact hjx ▸ hx
    by_cases hjy : j = y
    · exact hjy ▸ hy
    exact False.elim (hj (by simp [unitVector, Pi.single_eq_of_ne hjx, Pi.single_eq_of_ne hjy]))
  · simp [Pi.sub_apply, Finset.sum_sub_distrib, unitVector]

/-- At an exterior vertex the columns of the old Green block agree. -/
theorem green_eq_on_U (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {r : ℕ} {v x y : V} (hv : v ∉ A G w o e (r + 1))
    (hx : x ∈ U G w o e r) (hy : y ∈ U G w o e r) :
    pinnedGreen G w o v x = pinnedGreen G w o v y := by
  let ξ : V → ℝ := unitVector x - unitVector y
  have hξ : ξ ∈ Dip (U G w o e r) := unit_sub_unit_mem_Dip hx hy
  have hs := dip_potential_support G w o e hconn hw r hξ
  have hzero : (pinnedGreen G w o *ᵥ ξ) v = 0 := by
    by_contra hn
    exact hv (hs hn)
  dsimp only [ξ] at hzero
  rw [Matrix.mulVec_sub] at hzero
  change ((pinnedGreen G w o *ᵥ Pi.single x 1) -
    (pinnedGreen G w o *ᵥ Pi.single y 1)) v = 0 at hzero
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at hzero
  exact sub_eq_zero.mp hzero

/-- The marked bipole is retained throughout the recursion. -/
theorem initial_bipole_mem_families (r : ℕ) :
    (bipole G e, (1 : ℝ)) ∈ families G w o e r := by
  induction r with
  | zero => simp [families, initialFamily]
  | succ r ih => exact parent_mem_updatedFamily G w o (G.src e) ih

/-- At an exterior vertex the marked bipole potential is zero. -/
theorem marked_potential_eq_zero {r : ℕ} {v : V} (hv : v ∉ A G w o e (r + 1)) :
    (pinnedGreen G w o *ᵥ bipole G e) v = 0 := by
  by_contra hn
  exact hv ⟨(bipole G e, 1), initial_bipole_mem_families G w o e r, hn⟩

/-- The real Green column at an exterior vertex has zero marked variation. -/
theorem dualGreen_eq_inl_of_exterior_column
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {r : ℕ} {v : V} (hv : v ∉ A G w o e (r + 1)) (x : V) :
    pinnedGreen G (WardWeightVariation.dualWeights w e) o x v =
      algebraMap ℝ ℝ[ε] (pinnedGreen G w o x v) := by
  rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
  simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    marked_potential_eq_zero G w o e hv]

/-- The real Green cross block between old slots and exterior columns is
constant in its old-slot index, with zero variation in the marked direction. -/
theorem dualGreen_old_slot_eq
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {r : ℕ} {v : V} (hv : v ∉ A G w o e (r + 1))
    (q : Slot V E) (hq : q.1 ∈ D G w o e r) :
    pinnedGreen G (WardWeightVariation.dualWeights w e) o (slotVertex G q) v =
      algebraMap ℝ ℝ[ε] (pinnedGreen G w o v (G.src e)) := by
  rw [dualGreen_eq_inl_of_exterior_column G w o e hconn hw hv]
  have hs := (pinnedGreen_isSymm G w o hconn hw).apply (slotVertex G q) v
  rw [← hs]
  apply congrArg (algebraMap ℝ ℝ[ε])
  apply green_eq_on_U G w o e hconn hw hv (slotVertex_mem_U G w o e r q hq)
  exact U_mono G w o e hconn hw (Nat.zero_le r) (by simp)

end LargeFugacity.ResponseCrossBlock
