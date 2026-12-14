module

public import LargeFugacity.ChargeRecursion

/-!
# The charge span for either choice of anchor

This module removes the fixed choice `G.src e` from the recursion in
`lem:span`.  The anchor is an additional argument, constrained only to be an
endpoint of the marked edge.  Charges, multiplicities, weights, and support
sets are exactly those of `LargeFugacity.ChargeRecursion` when the anchor is
`G.src e`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.AnchorChoice

open ForestCorrelations
open LargeFugacity.ChargeSpan

universe u v

variable {V : Type u} {E : Type v}

/-- The retained and enlarged list of weighted charges, with an arbitrary
anchor.  Every parent is retained and every edge-labelled child has weight
`c.2 * w g`. -/
def families [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V) : ℕ → ChargeFamily V
  | 0 => initialFamily G e
  | r + 1 => updatedFamily G w o a (families G w o e a r)

/-- The potential-support sets for the arbitrarily anchored recursion. -/
def A [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V) : ℕ → Set V
  | 0 => ∅
  | r + 1 => potentialSupport G w o (families G w o e a r)

/-- The charge-support sets, with the marked edge's exact endpoint pair at
stage zero and `N[A_(r+1)]` thereafter. -/
def U [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V) : ℕ → Set V
  | 0 => {G.src e, G.dst e}
  | r + 1 => closedNeighborhood G (A G w o e a (r + 1))

/-- Choosing the source recovers the integrated family on the nose. -/
theorem families_src [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    families G w o e (G.src e) = ChargeRecursion.families G w o e := by
  funext r
  induction r with
  | zero => rfl
  | succ r ih => simp only [families, ChargeRecursion.families, ih]

/-- Choosing the source recovers the integrated potential supports. -/
theorem A_src [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    A G w o e (G.src e) = ChargeRecursion.A G w o e := by
  funext r
  cases r <;> simp only [A, ChargeRecursion.A, families_src]

/-- Choosing the source recovers the integrated charge supports. -/
theorem U_src [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    U G w o e (G.src e) = ChargeRecursion.U G w o e := by
  funext r
  cases r <;> simp only [U, ChargeRecursion.U, A_src]

/-- Retention makes the potential-support sets grow at every step. -/
theorem A_mono_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V) (r : ℕ) :
    A G w o e a r ⊆ A G w o e a (r + 1) := by
  cases r with
  | zero => simp [A]
  | succ r => exact potentialSupport_subset_updatedFamily G w o a

/-- Retention makes the potential-support sets monotone. -/
theorem A_mono [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V) :
    Monotone (A G w o e a) :=
  monotone_nat_of_le_succ (A_mono_succ G w o e a)

/-- The support inclusion from one stage to the next.  At stage one this is
the same initial-potential inclusion as in the source-anchored recursion. -/
theorem U_mono_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    U G w o e a r ⊆ U G w o e a (r + 1) := by
  cases r with
  | zero => exact ChargeRecursion.U_zero_subset_U_one G w o e hconn hw
  | succ r => exact closedNeighborhood_mono G (A_mono_succ G w o e a (r + 1))

/-- The charge-support sets are monotone. -/
theorem U_mono [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    Monotone (U G w o e a) :=
  monotone_nat_of_le_succ (U_mono_succ G w o e a hconn hw)

/-- The span assertion of `lem:span` for either endpoint of the marked edge.
No orientation of the marked edge or preferred anchor is used. -/
theorem familySpan_eq_dip [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) {a : V}
    (ha : a ∈ ({G.src e, G.dst e} : Set V))
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    familySpan (families G w o e a r) = Dip (U G w o e a r) := by
  induction r with
  | zero =>
      apply le_antisymm
      · rw [familySpan]
        apply Submodule.span_le.2
        rintro ξ ⟨α, hξ⟩
        exact initialFamily_mem_Dip G e (ξ, α) hξ
      · exact dip_pair_le_initialFamily_span G e
  | succ r ih =>
      have hfamily : ∀ c ∈ families G w o e a r, c.1 ∈ Dip (U G w o e a r) := by
        intro c hc
        rw [← ih]
        exact Submodule.subset_span ⟨c.2, hc⟩
      have haU : a ∈ U G w o e a r := by
        apply U_mono G w o e a hconn hw (Nat.zero_le r)
        exact ha
      have haN : a ∈ closedNeighborhood G (A G w o e a (r + 1)) := by
        exact U_mono_succ G w o e a hconn hw r haU
      have hnew := updatedFamily_mem_Dip G w o a hfamily
        (U_mono_succ G w o e a hconn hw r) haN
      have hspan := dip_closedNeighborhood_le_updatedFamily_span G w o a
        hconn hw ih.ge hfamily haU (U_mono_succ G w o e a hconn hw r)
      apply le_antisymm _ hspan
      rw [familySpan]
      apply Submodule.span_le.2
      rintro ξ ⟨α, hξ⟩
      exact hnew (ξ, α) hξ

/-- The potential-support consequence of `lem:span`, with the manuscript's
`A_(r+1)`, for either orientation of the marked edge. -/
theorem dip_potential_support [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) {a : V}
    (ha : a ∈ ({G.src e, G.dst e} : Set V))
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ)
    {ξ : V → ℝ} (hξ : ξ ∈ Dip (U G w o e a r)) :
    Function.support (potential G w o ξ) ⊆ A G w o e a (r + 1) :=
  potential_support_of_mem_familySpan G w o
    ((familySpan_eq_dip G w o e ha hconn hw r).ge hξ)

/-- The recursively defined list retains the manuscript's positive weight
rule for every orientation and every repetition. -/
theorem positiveWeights_families [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (a : V)
    (hw : ∀ g, 0 < w g) (r : ℕ) :
    PositiveWeights (families G w o e a r) := by
  induction r with
  | zero => exact positiveWeights_initialFamily G e
  | succ r ih => exact positiveWeights_updatedFamily G w o a ih hw

/-- The source-anchored generic theorem is exactly the integrated theorem. -/
theorem familySpan_eq_dip_src [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    familySpan (families G w o e (G.src e) r) =
      Dip (U G w o e (G.src e) r) := by
  rw [families_src, U_src]
  exact ChargeRecursion.familySpan_eq_dip G w o e hconn hw r

end LargeFugacity.AnchorChoice

end
