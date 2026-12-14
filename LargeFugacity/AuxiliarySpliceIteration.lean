module

public import LargeFugacity.CayleyGirth
public import LargeFugacity.CayleyCuts
public import LargeFugacity.CubicSplice
import Mathlib.Tactic

/-!
# Iterated splicing and punctured two-edge cuts

This is the iteration in `large_fugacity.tex`, lines 960--969.  A step deletes
its selected vertex `x` and attaches a fresh copy of the seed.  The old
distinguished vertex `o` survives on the left, while the right terminal matched
to `o` becomes the new selected vertex.  The local construction of a two-edge
cut, and its preservation theorem, are interfaces of `OneStep`.  The iteration
itself proves the history, cardinality, and edge-disjointness conclusions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.AuxiliarySpliceIteration

open SimpleGraph
open scoped Classical

universe u v

/-- A finite edge set of cardinality two which is the boundary of a shore in
`G` after deleting `o`. -/
def IsPuncturedTwoEdgeCut {V : Type u} (G : SimpleGraph V) (o : V)
    (C : Finset (Sym2 V)) : Prop :=
  C.card = 2 ∧
    ∃ s : Set V, o ∉ s ∧
      (C : Set (Sym2 V)) =
        {e | e ∈ G.edgeSet ∧ o ∉ e ∧
          ((∃ a b, e = s(a, b) ∧ a ∈ s ∧ b ∉ s) ∨
            (∃ a b, e = s(a, b) ∧ a ∉ s ∧ b ∈ s))}

/-- No edge of `C` is incident to `v`. -/
def Avoids {V : Type u} (v : V) (C : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ C, v ∉ e

/-- The data changing at an iteration step, including its cut history. -/
structure SpliceState where
  VertexType : Type u
  graph : SimpleGraph VertexType
  o : VertexType
  x : VertexType
  o_ne_x : o ≠ x
  x_adj_o : graph.Adj x o
  cuts : List (Finset (Sym2 VertexType))

namespace SpliceState

variable (S : SpliceState)

/-- Every recorded cut is a punctured two-edge cut and avoids the vertex which
will be deleted at the next step. -/
def CutsValid : Prop :=
  ∀ C ∈ S.cuts, IsPuncturedTwoEdgeCut S.graph S.o C ∧ Avoids S.x C

/-- The recorded cuts are pairwise edge-disjoint. -/
def CutsDisjoint : Prop := S.cuts.Pairwise Disjoint

/-- The complete induction invariant. -/
def Valid : Prop := S.CutsValid ∧ S.CutsDisjoint

end SpliceState

/-- The terminal of the fresh copy which replaces the old selected vertex. -/
def newSelected {W : Type v} (H : SimpleGraph W) {w : W} (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) : CubicSplice.Vertex S.x w :=
  Sum.inr (CubicSplice.matchedRight S.graph H e S.o S.x_adj_o)

/-- The old distinguished vertex after insertion. -/
def newOrigin {W : Type v} {w : W} (S : SpliceState) : CubicSplice.Vertex S.x w :=
  Sum.inl ⟨S.o, S.o_ne_x⟩

/-- Replace `x` by its matched fresh terminal and leave every other old vertex
on the left of the splice. -/
def replacedVertex {W : Type v} (H : SimpleGraph W) {w : W} (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (a : S.VertexType) :
    CubicSplice.Vertex S.x w :=
  if ha : a = S.x then newSelected H S e else Sum.inl ⟨a, ha⟩

@[simp] theorem replacedVertex_selected {W : Type v} (H : SimpleGraph W) {w : W}
    (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    replacedVertex H S e S.x = newSelected H S e := by
  simp [replacedVertex]

@[simp] theorem replacedVertex_origin {W : Type v} (H : SimpleGraph W) {w : W}
    (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    replacedVertex H S e S.o = newOrigin S := by
  simp [replacedVertex, S.o_ne_x, newOrigin]

@[simp] theorem replacedVertex_of_ne {W : Type v} (H : SimpleGraph W) {w : W}
    (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    {a : S.VertexType} (ha : a ≠ S.x) :
    replacedVertex H S e a = Sum.inl ⟨a, ha⟩ := by
  simp [replacedVertex, ha]

/-- Transport an old edge set through replacement of `x`. -/
def transportedCut {W : Type v} (H : SimpleGraph W) {w : W} (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (C : Finset (Sym2 S.VertexType)) :
    Finset (Sym2 (CubicSplice.Vertex S.x w)) :=
  C.image (Sym2.map (replacedVertex H S e))

/-- The two terminals on the inserted side other than the selected terminal.
These are stable under later left embeddings. -/
def otherTerminals {W : Type v} (H : SimpleGraph W) {w : W} (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    Set (CubicSplice.Vertex S.x w) :=
  {z | (∃ b, z = Sum.inr b) ∧ z ≠ newSelected H S e}

/-- A local splice interface.  `newCut_right` says that every new cut edge
meets the inserted copy.  `preserve` is precisely the old-cut preservation
statement; no girth or cut-count argument is hidden in the iteration. -/
structure OneStep {W : Type v} (H : SimpleGraph W) (w : W) (S : SpliceState) where
  matching : S.graph.neighborSet S.x ≃ H.neighborSet w
  newCut : Finset (Sym2 (CubicSplice.Vertex S.x w))
  newCut_spec :
    IsPuncturedTwoEdgeCut (CubicSplice.splice S.graph H S.x w matching) (newOrigin S) newCut
  newCut_avoids_selected : Avoids (newSelected H S matching) newCut
  newCut_right : ∀ e ∈ newCut, ∃ z, z ∈ e ∧ ∃ b, z = Sum.inr b
  preserve : ∀ C : Finset (Sym2 S.VertexType),
    IsPuncturedTwoEdgeCut S.graph S.o C → Avoids S.x C →
      IsPuncturedTwoEdgeCut (CubicSplice.splice S.graph H S.x w matching) (newOrigin S)
        (transportedCut H S matching C)

variable {W : Type v} {H : SimpleGraph W} {w : W} {S : SpliceState}

/-- The graph resulting from one insertion. -/
abbrev OneStepGraph (D : OneStep H w S) : SimpleGraph (CubicSplice.Vertex S.x w) :=
  CubicSplice.splice S.graph H S.x w D.matching

/-- Insert one fresh copy, prepend its cut, and transport all earlier cuts. -/
def insert (D : OneStep H w S) : SpliceState where
  VertexType := CubicSplice.Vertex S.x w
  graph := OneStepGraph D
  o := newOrigin S
  x := newSelected H S D.matching
  o_ne_x := by
    simp [newOrigin, newSelected]
  x_adj_o := by
    apply SimpleGraph.Adj.symm
    change (CubicSplice.splice S.graph H S.x w D.matching).Adj
      (Sum.inl ⟨S.o, S.o_ne_x⟩)
      (Sum.inr (CubicSplice.matchedRight S.graph H D.matching S.o S.x_adj_o))
    exact ⟨S.x_adj_o, rfl⟩
  cuts := D.newCut :: S.cuts.map (transportedCut H S D.matching)

@[simp] theorem insert_cuts (D : OneStep H w S) :
    (insert D).cuts = D.newCut :: S.cuts.map (transportedCut H S D.matching) := rfl

@[simp] theorem insert_o (D : OneStep H w S) : (insert D).o = newOrigin S := rfl

@[simp] theorem insert_x (D : OneStep H w S) :
    (insert D).x = newSelected H S D.matching := rfl

@[simp] theorem insert_graph (D : OneStep H w S) :
    (insert D).graph = OneStepGraph D := rfl

/-- Exact one-step insertion and old-cut preservation. -/
theorem insert_preserve_cut (D : OneStep H w S) {C : Finset (Sym2 S.VertexType)}
    (hC : IsPuncturedTwoEdgeCut S.graph S.o C) (hx : Avoids S.x C) :
    IsPuncturedTwoEdgeCut (insert D).graph (insert D).o
      (transportedCut H S D.matching C) := by
  exact D.preserve C hC hx

/-- Every endpoint of a transported old cut which avoids `x` is on the old
(left) side. -/
theorem transportedCut_left (D : OneStep H w S) {C : Finset (Sym2 S.VertexType)}
    (hx : Avoids S.x C) {e : Sym2 (CubicSplice.Vertex S.x w)}
    (he : e ∈ transportedCut H S D.matching C) {z : CubicSplice.Vertex S.x w}
    (hz : z ∈ e) : ∃ a, z = Sum.inl a := by
  rw [transportedCut, Finset.mem_image] at he
  obtain ⟨e₀, he₀, rfl⟩ := he
  rw [Sym2.mem_map] at hz
  obtain ⟨a, ha, rfl⟩ := hz
  have hax : a ≠ S.x := by
    intro h
    subst a
    exact hx e₀ he₀ ha
  exact ⟨⟨a, hax⟩, replacedVertex_of_ne H S D.matching hax⟩

/-- A new cut is disjoint from every transported old cut: their edges meet the
inserted and old sides respectively. -/
theorem disjoint_newCut_transportedCut (D : OneStep H w S)
    {C : Finset (Sym2 S.VertexType)} (hx : Avoids S.x C) :
    Disjoint D.newCut (transportedCut H S D.matching C) := by
  apply Finset.disjoint_left.mpr
  intro e he_new he_old
  obtain ⟨z, hze, b, rfl⟩ := D.newCut_right e he_new
  obtain ⟨a, ha⟩ := transportedCut_left D hx he_old hze
  cases ha

/-- Transported old cuts avoid the new selected vertex. -/
theorem transportedCut_avoids_selected (D : OneStep H w S)
    {C : Finset (Sym2 S.VertexType)} (hx : Avoids S.x C) :
    Avoids (newSelected H S D.matching) (transportedCut H S D.matching C) := by
  intro e he hselected
  obtain ⟨a, ha⟩ := transportedCut_left D hx he hselected
  simp [newSelected] at ha

private theorem replacedVertex_inj_of_ne {a b : S.VertexType}
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (ha : a ≠ S.x) (hb : b ≠ S.x)
    (h : replacedVertex H S e a = replacedVertex H S e b) : a = b := by
  rw [replacedVertex_of_ne H S e ha, replacedVertex_of_ne H S e hb] at h
  exact congrArg Subtype.val (Sum.inl.inj h)

private theorem transported_pair_injective (D : OneStep H w S)
    {a b c d : S.VertexType} (ha : a ≠ S.x) (hb : b ≠ S.x)
    (hc : c ≠ S.x) (hd : d ≠ S.x)
    (h : Sym2.map (replacedVertex H S D.matching) s(a, b) =
      Sym2.map (replacedVertex H S D.matching) s(c, d)) : s(a, b) = s(c, d) := by
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with hac | had
  · exact Or.inl ⟨replacedVertex_inj_of_ne D.matching ha hc hac.1,
      replacedVertex_inj_of_ne D.matching hb hd hac.2⟩
  · exact Or.inr ⟨replacedVertex_inj_of_ne D.matching ha hd had.1,
      replacedVertex_inj_of_ne D.matching hb hc had.2⟩

/-- Inserted endpoints of the new cut are precisely among the other (that is,
nonselected) fresh terminals. -/
theorem newCut_right_mem_otherTerminals (D : OneStep H w S)
    {e : Sym2 (CubicSplice.Vertex S.x w)} (he : e ∈ D.newCut)
    {z : CubicSplice.Vertex S.x w} (hz : z ∈ e) {b : {y : W // y ≠ w}}
    (hzb : z = Sum.inr b) : z ∈ otherTerminals H S D.matching := by
  refine ⟨⟨b, hzb⟩, ?_⟩
  intro hselected
  exact D.newCut_avoids_selected e he (hselected ▸ hz)

/-- Replacement is injective on edges of cuts which avoid the deleted vertex.
Consequently it preserves pairwise edge-disjointness. -/
theorem transportedCut_injective_of_avoids (D : OneStep H w S)
    {C₁ C₂ : Finset (Sym2 S.VertexType)}
    (h₁ : Avoids S.x C₁) (h₂ : Avoids S.x C₂)
    {e₁ e₂ : Sym2 S.VertexType} (he₁ : e₁ ∈ C₁) (he₂ : e₂ ∈ C₂)
    (h : Sym2.map (replacedVertex H S D.matching) e₁ =
      Sym2.map (replacedVertex H S D.matching) e₂) : e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      apply transported_pair_injective D
      · intro hax
        exact h₁ _ he₁ (by simp [hax])
      · intro hbx
        exact h₁ _ he₁ (by simp [hbx])
      · intro hcx
        exact h₂ _ he₂ (by simp [hcx])
      · intro hdx
        exact h₂ _ he₂ (by simp [hdx])
      · exact h

/-- One insertion preserves the full cut invariant. -/
theorem insert_valid (D : OneStep H w S) (hS : S.Valid) : (insert D).Valid := by
  rcases hS with ⟨hvalid, hdisjoint⟩
  constructor
  · refine fun (C : Finset (Sym2 (CubicSplice.Vertex S.x w))) hC => ?_
    dsimp only [insert] at hC ⊢
    have hC' : C = D.newCut ∨ C ∈ S.cuts.map (transportedCut H S D.matching) :=
      List.mem_cons.mp hC
    rw [List.mem_map] at hC'
    rcases hC' with rfl | ⟨C₀, hC₀, rfl⟩
    · exact ⟨D.newCut_spec, D.newCut_avoids_selected⟩
    · obtain ⟨hC₀spec, hC₀x⟩ := hvalid C₀ hC₀
      exact ⟨insert_preserve_cut D hC₀spec hC₀x,
        transportedCut_avoids_selected D hC₀x⟩
  · dsimp only [SpliceState.CutsDisjoint, insert]
    apply List.Pairwise.cons
    · intro C hC
      rw [List.mem_map] at hC
      obtain ⟨C₀, hC₀, rfl⟩ := hC
      exact disjoint_newCut_transportedCut D (hvalid C₀ hC₀).2
    · rw [List.pairwise_map]
      apply List.Pairwise.imp_of_mem _ hdisjoint
      intro C₁ C₂ hC₁ hC₂ hC₁₂
      apply Finset.disjoint_left.mpr
      intro e he₁ he₂
      rw [transportedCut, Finset.mem_image] at he₁ he₂
      obtain ⟨e₁, he₁C, rfl⟩ := he₁
      obtain ⟨e₂, he₂C, heq⟩ := he₂
      have he : e₁ = e₂ := transportedCut_injective_of_avoids D
        (hvalid C₁ hC₁).2 (hvalid C₂ hC₂).2 he₁C he₂C heq.symm
      subst e₂
      exact Finset.disjoint_left.mp hC₁₂ he₁C he₂C

/-- Attach `h` fresh copies of the same seed.  The sum in each recursive state
is a genuinely fresh copy of the seed vertices. -/
def iterate (step : ∀ S : SpliceState, OneStep H w S) : ℕ → SpliceState → SpliceState
  | 0, S => S
  | n + 1, S => insert (step (iterate step n S))

@[simp] theorem iterate_zero (step : ∀ S : SpliceState, OneStep H w S) (S : SpliceState) :
    iterate step 0 S = S := rfl

@[simp] theorem iterate_succ (step : ∀ S : SpliceState, OneStep H w S) (n : ℕ)
    (S : SpliceState) : iterate step (n + 1) S = insert (step (iterate step n S)) := rfl

/-- The iteration preserves the origin, replacement invariant, and all cut
properties for any number of attached copies. -/
theorem iterate_valid (step : ∀ S : SpliceState, OneStep H w S) (S : SpliceState)
    (hS : S.Valid) : ∀ n : ℕ, (iterate step n S).Valid := by
  intro n
  induction n generalizing S with
  | zero => exact hS
  | succ n ih => exact insert_valid (step (iterate step n S)) (ih S hS)

@[simp] theorem iterate_cuts_length (step : ∀ S : SpliceState, OneStep H w S)
    (S : SpliceState) : ∀ n : ℕ, (iterate step n S).cuts.length = S.cuts.length + n := by
  intro n
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ]
    simp only [insert, List.length_cons, List.length_map, ih]
    omega

/-- Attaching `h` copies adds exactly `h` pairwise edge-disjoint punctured
two-edge cuts. -/
theorem iterate_new_cuts_spec (step : ∀ S : SpliceState, OneStep H w S)
    (S : SpliceState) (hS : S.Valid) (h : ℕ) :
    (iterate step h S).cuts.length = S.cuts.length + h ∧
      (∀ C ∈ (iterate step h S).cuts,
        IsPuncturedTwoEdgeCut (iterate step h S).graph (iterate step h S).o C) ∧
      (iterate step h S).CutsDisjoint := by
  have hv := iterate_valid step S hS h
  exact ⟨iterate_cuts_length step S h, fun C hC => (hv.1 C hC).1, hv.2⟩

/-- In the cut-free initial state the history has exactly `h` cuts. -/
theorem iterate_from_empty_cuts_length (step : ∀ S : SpliceState, OneStep H w S)
    (S : SpliceState) (hempty : S.cuts = []) (h : ℕ) :
    (iterate step h S).cuts.length = h := by
  rw [iterate_cuts_length, hempty, List.length_nil, Nat.zero_add]

/-- The complete iteration conclusion from an initially empty cut history. -/
theorem iterate_from_empty (step : ∀ S : SpliceState, OneStep H w S)
    (S : SpliceState) (hvalid : S.CutsValid) (hempty : S.cuts = []) (h : ℕ) :
    (iterate step h S).cuts.length = h ∧
      (∀ C ∈ (iterate step h S).cuts,
        IsPuncturedTwoEdgeCut (iterate step h S).graph (iterate step h S).o C) ∧
      (iterate step h S).CutsDisjoint := by
  have hS : S.Valid := ⟨hvalid, by rw [SpliceState.CutsDisjoint, hempty]; exact List.Pairwise.nil⟩
  obtain ⟨_, hspec, hdisjoint⟩ := iterate_new_cuts_spec step S hS h
  exact ⟨iterate_from_empty_cuts_length step S hempty h, hspec, hdisjoint⟩

end LargeFugacity.AuxiliarySpliceIteration
