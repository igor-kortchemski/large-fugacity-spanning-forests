module

public import LargeFugacity.CubicCuts
import Mathlib.Tactic

/-!
# Vertex connectivity from edge cuts in a cubic graph

This module completes the passage in `large_fugacity.tex`, lines 1043--1049,
from the absence of small separating shores to connectivity of the graph
obtained by deleting at most two vertices.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CubicVertexBridge

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A nonempty simple cubic graph has at least four vertices. -/
theorem four_le_card (G : SimpleGraph V) [Nonempty V]
    (hg : CubicCuts.IsCubic G) : 4 ≤ Fintype.card V := by
  classical
  let v : V := Classical.choice (inferInstance : Nonempty V)
  have hv : v ∉ G.neighborFinset v := by simp
  have hcard : (insert v (G.neighborFinset v)).card = 4 := by
    rw [Finset.card_insert_of_notMem hv, hg v]
  calc
    4 = (insert v (G.neighborFinset v)).card := hcard.symm
    _ ≤ (Finset.univ : Finset V).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := rfl

/-- Deleting at most two vertices from a nonempty finite simple cubic graph
whose proper nonempty edge cuts have size at least three leaves a connected
graph. -/
theorem connected_induce_compl_of_card_le_two (G : SimpleGraph V) [Nonempty V]
    (hg : CubicCuts.IsCubic G) (hc : CubicCuts.HasThreeEdgeCuts G)
    {D : Finset V} (hD : D.card ≤ 2) :
    (G.induce {v | v ∉ D}).Connected := by
  classical
  have hcompl : 0 < Dᶜ.card := by
    rw [Finset.card_compl]
    have hfour := four_le_card G hg
    omega
  have hnonempty : Nonempty {v // v ∉ D} := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hcompl
    exact ⟨⟨v, Finset.mem_compl.mp hv⟩⟩
  refine { preconnected := ?_, nonempty := hnonempty }
  by_contra hpre
  simp only [SimpleGraph.Preconnected, not_forall] at hpre
  obtain ⟨c, r, hcr⟩ := hpre
  let C : Finset V := Finset.univ.filter fun v =>
    ∃ hv : v ∉ D, (G.induce {v | v ∉ D}).Reachable c ⟨v, hv⟩
  let R : Finset V := Dᶜ \ C
  have mem_C {v : V} (hv : v ∉ D) :
      v ∈ C ↔ (G.induce {v | v ∉ D}).Reachable c ⟨v, hv⟩ := by
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hv', hreach⟩
      exact hreach
    · exact fun hreach => ⟨hv, hreach⟩
  have mem_R {v : V} (hv : v ∉ D) :
      v ∈ R ↔ ¬(G.induce {v | v ∉ D}).Reachable c ⟨v, hv⟩ := by
    simp only [R, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · intro h hreach
      exact h.2 ((mem_C hv).2 hreach)
    · intro h
      exact ⟨hv, fun hvC => h ((mem_C hv).1 hvC)⟩
  have hC : C.Nonempty := by
    exact ⟨c, (mem_C c.property).2 Reachable.rfl⟩
  have hR : R.Nonempty := by
    exact ⟨r, (mem_R r.property).2 hcr⟩
  have hCR : Disjoint C R := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvR
    exact (Finset.mem_sdiff.mp hvR).2 hvC
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro v hvC hvD
    obtain ⟨hv, _⟩ := (Finset.mem_filter.mp hvC).2
    exact hv hvD
  have hRD : Disjoint R D := by
    apply Finset.disjoint_left.mpr
    intro v hvR hvD
    exact Finset.mem_compl.mp (Finset.mem_sdiff.mp hvR).1 hvD
  have hcover : C ∪ R ∪ D = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro v
    by_cases hvD : v ∈ D
    · exact Finset.mem_union_right _ hvD
    by_cases hreach : (G.induce {v | v ∉ D}).Reachable c ⟨v, hvD⟩
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ ((mem_C hvD).2 hreach))
    · exact Finset.mem_union_left _
        (Finset.mem_union_right _ ((mem_R hvD).2 hreach))
  have hsep : ∀ c₀ ∈ C, ∀ r₀ ∈ R, ¬G.Adj c₀ r₀ := by
    intro c₀ hc₀ r₀ hr₀ hadj
    have hc₀D : c₀ ∉ D := by
      obtain ⟨hv, _⟩ := (Finset.mem_filter.mp hc₀).2
      exact hv
    have hr₀D : r₀ ∉ D := Finset.mem_compl.mp (Finset.mem_sdiff.mp hr₀).1
    have hreach : (G.induce {v | v ∉ D}).Reachable c ⟨c₀, hc₀D⟩ :=
      (mem_C hc₀D).1 hc₀
    have hnreach : ¬(G.induce {v | v ∉ D}).Reachable c ⟨r₀, hr₀D⟩ :=
      (mem_R hr₀D).1 hr₀
    have hadj' : (G.induce {v | v ∉ D}).Adj ⟨c₀, hc₀D⟩ ⟨r₀, hr₀D⟩ := hadj
    exact hnreach (hreach.trans hadj'.reachable)
  exact CubicCuts.no_separation_of_card_le_two G hg hc hD hCR hCD hRD
    hcover hC hR hsep

end LargeFugacity.CubicVertexBridge

