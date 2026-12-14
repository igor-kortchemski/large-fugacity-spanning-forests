module

public import LargeFugacity.CompletionRing
public import LargeFugacity.RatioSectors
public import LargeFugacity.SimpleNetwork
public import ForestCorrelations.Forest.MassInsertion
public import ForestCorrelations.Kernel.Choices.Embedding
import Mathlib.Tactic

/-!
# Balancing free places by attaching leaves

This is the leaf-attachment step in the construction in Lemma `lem:complete`.
A single leaf is attached at a time.  Its new vertex is `none`, so no finset
of new vertex colours or coercion between vertex embeddings is needed.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.LeafBalance

open ForestCorrelations SimpleGraph
open scoped Classical

open CompletionRing

variable {V : Type} [Fintype V]

/-- Add one leaf at `v`; the new vertex is `none`. -/
def attachLeaf (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | some a, some b => G.Adj a b
    | some a, none => a = v
    | none, some b => v = b
    | none, none => False
  symm := ⟨by
    intro x y h
    cases x with
    | some a =>
        cases y with
        | some b => exact h.symm
        | none => exact h.symm
    | none =>
        cases y with
        | some b => exact h.symm
        | none => exact h.elim⟩
  loopless := ⟨by
    intro x h
    cases x with
    | some a => exact G.loopless.irrefl a h
    | none => exact h.elim⟩

/-- The inclusion of old vertices is a graph homomorphism. -/
def attachLeafHom (G : SimpleGraph V) (v : V) : G →g attachLeaf G v where
  toFun := some
  map_rel' h := h

omit [Fintype V] in
@[simp] theorem attachLeaf_adj_some_some {G : SimpleGraph V} {v a b : V} :
    (attachLeaf G v).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

omit [Fintype V] in
@[simp] theorem attachLeaf_adj_some_none {G : SimpleGraph V} {v a : V} :
    (attachLeaf G v).Adj (some a) none ↔ a = v := Iff.rfl

omit [Fintype V] in
@[simp] theorem attachLeaf_adj_none_some {G : SimpleGraph V} {v b : V} :
    (attachLeaf G v).Adj none (some b) ↔ v = b := Iff.rfl

omit [Fintype V] in
/-- Attaching a leaf to a preconnected graph keeps it preconnected. -/
theorem preconnected_attachLeaf {G : SimpleGraph V} (v : V)
    (hG : G.Preconnected) : (attachLeaf G v).Preconnected := by
  have old (a b : V) : (attachLeaf G v).Reachable (some a) (some b) :=
    (hG a b).map (attachLeafHom G v)
  intro x y
  cases x with
  | some a =>
      cases y with
      | some b => exact old a b
      | none => exact (old a v).trans (SimpleGraph.Adj.reachable (by simp))
  | none =>
      cases y with
      | some b => exact (SimpleGraph.Adj.reachable (by simp)).trans (old v b)
      | none => exact SimpleGraph.Reachable.refl none

omit [Fintype V] in
/-- Attaching a leaf to a connected graph keeps it connected. -/
theorem connected_attachLeaf {G : SimpleGraph V} (v : V)
    (hG : G.Connected) : (attachLeaf G v).Connected where
  preconnected := preconnected_attachLeaf v hG.preconnected
  nonempty := inferInstance

/-- The neighbours of an old vertex after attaching one leaf. -/
theorem neighborFinset_attachLeaf_some {G : SimpleGraph V} (v x : V) :
    (attachLeaf G v).neighborFinset (some x) =
      (G.neighborFinset x).image some ∪ if x = v then {none} else ∅ := by
  classical
  ext y
  cases y <;> by_cases h : x = v <;>
    simp [SimpleGraph.mem_neighborFinset, h]

/-- The new leaf has exactly one neighbour. -/
theorem neighborFinset_attachLeaf_none {G : SimpleGraph V} (v : V) :
    (attachLeaf G v).neighborFinset none = {some v} := by
  classical
  ext y
  cases y <;> simp [SimpleGraph.mem_neighborFinset, eq_comm]

/-- Degrees of old vertices change only at the attachment vertex. -/
theorem degree_attachLeaf_some {G : SimpleGraph V} (v x : V) :
    (attachLeaf G v).degree (some x) = G.degree x + if x = v then 1 else 0 := by
  classical
  rw [← (attachLeaf G v).card_neighborFinset_eq_degree,
    neighborFinset_attachLeaf_some]
  by_cases h : x = v
  · simp [h, Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree]
  · simp [h, Finset.card_image_of_injective _ (Option.some_injective V),
      SimpleGraph.card_neighborFinset_eq_degree]

/-- The new vertex has degree one. -/
@[simp] theorem degree_attachLeaf_none {G : SimpleGraph V} (v : V) :
    (attachLeaf G v).degree none = 1 := by
  classical
  rw [← (attachLeaf G v).card_neighborFinset_eq_degree,
    neighborFinset_attachLeaf_none]
  simp

/-- Maximum degree three is preserved at a genuinely free attachment place. -/
theorem degree_attachLeaf_le_three {G : SimpleGraph V} (v : V)
    (hdeg : ∀ x, G.degree x ≤ 3) (hv : G.degree v < 3) :
    ∀ x, (attachLeaf G v).degree x ≤ 3 := by
  intro x
  cases x with
  | some a =>
      rw [degree_attachLeaf_some]
      by_cases h : a = v
      · subst a
        simp [hv]
      · simp [h, hdeg a]
  | none => simp

/-- Extend a Boolean colouring by giving the new leaf the opposite colour. -/
def attachLeafColor {G : SimpleGraph V} (c : G.Coloring Bool) (v : V) :
    Option V → Bool
  | some x => c x
  | none => !(c v)

/-- The extended colouring is proper. -/
def attachLeafColoring {G : SimpleGraph V} (c : G.Coloring Bool) (v : V) :
    (attachLeaf G v).Coloring Bool := by
  refine SimpleGraph.Coloring.mk (attachLeafColor c v) ?_
  intro x y h
  cases x with
  | some a =>
      cases y with
      | some b => exact c.valid h
      | none =>
          change a = v at h
          subst a
          cases hcv : c v <;> simp [attachLeafColor, hcv]
  | none =>
      cases y with
      | some b =>
          change v = b at h
          subst b
          cases hcv : c v <;> simp [attachLeafColor, hcv]
      | none => exact h.elim

/-- The old vertices belonging to a shore after one leaf attachment. -/
def oldSide (s : Finset (Option V)) : Finset V :=
  Finset.univ.filter fun x => some x ∈ s

@[simp] theorem mem_oldSide {s : Finset (Option V)} {x : V} :
    x ∈ oldSide s ↔ some x ∈ s := by simp [oldSide]

/-- The possible directed boundary arcs using the new leaf edge. -/
private def leafArcs (v : V) (s : Finset (Option V)) :
    Finset (Option V × Option V) :=
  (if v ∈ oldSide s ∧ none ∉ s then {(some v, none)} else ∅) ∪
    (if none ∈ s ∧ v ∉ oldSide s then {(none, some v)} else ∅)

/-- The boundary after attaching a leaf is the old boundary plus at most one
of the two orientations of the new leaf edge. -/
private theorem arcBoundary_attachLeaf {G : SimpleGraph V} (v : V)
    (s : Finset (Option V)) :
    arcBoundary (attachLeaf G v) s =
      (arcBoundary G (oldSide s)).image (fun e => (some e.1, some e.2)) ∪
        leafArcs v s := by
  classical
  ext e
  rcases e with ⟨a, b⟩
  by_cases hv : some v ∈ s <;> by_cases hn : none ∈ s
  all_goals
    cases a <;> cases b <;>
      simp [arcBoundary, leafArcs, attachLeaf, oldSide, hv, hn, eq_comm]
  all_goals grind

/-- The exact change in the directed cut size. -/
theorem cutCard_attachLeaf {G : SimpleGraph V} (v : V)
    (s : Finset (Option V)) :
    cutCard (attachLeaf G v) s = cutCard G (oldSide s) +
      (if v ∈ oldSide s ∧ none ∉ s then 1 else 0) +
      (if none ∈ s ∧ v ∉ oldSide s then 1 else 0) := by
  classical
  rw [cutCard, arcBoundary_attachLeaf]
  have hdisjoint : Disjoint
      ((arcBoundary G (oldSide s)).image (fun e => (some e.1, some e.2)))
      (leafArcs v s) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨a, b⟩ hab hleaf
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hab
    have ha : some e.1 = a := congrArg Prod.fst heq
    have hb : some e.2 = b := congrArg Prod.snd heq
    rw [← ha, ← hb] at hleaf
    by_cases hv : some v ∈ s <;> by_cases hn : none ∈ s <;>
      simp [leafArcs, oldSide, hv, hn] at hleaf
  rw [Finset.card_union_of_disjoint hdisjoint,
    Finset.card_image_of_injective _ (by
      intro a b h
      exact Prod.ext (Option.some.inj (congrArg Prod.fst h))
        (Option.some.inj (congrArg Prod.snd h)))]
  · unfold cutCard
    by_cases hv : some v ∈ s <;> by_cases hn : none ∈ s <;>
      simp [leafArcs, oldSide, hv, hn]

/-- The number of free places changes by `-1` at the attachment vertex and by
`+2` at the new leaf.  The addition on the left avoids truncated subtraction. -/
theorem missingCount_attachLeaf {G : SimpleGraph V} (v : V)
    (_hdeg : ∀ x, G.degree x ≤ 3) (hv : G.degree v < 3)
    (s : Finset (Option V)) :
    missingCount (attachLeaf G v) s +
        (if v ∈ oldSide s then 1 else 0) =
      missingCount G (oldSide s) + if none ∈ s then 2 else 0 := by
  classical
  have hsum : ∀ (f : Option V → ℕ), (∑ x ∈ s, f x) =
      (∑ x ∈ oldSide s, f (some x)) + if none ∈ s then f none else 0 := by
    intro f
    have hs : s = (oldSide s).image some ∪ if none ∈ s then {none} else ∅ := by
      ext x
      cases x <;> by_cases h : none ∈ s <;> simp [oldSide, h]
    conv_lhs => rw [hs]
    rw [Finset.sum_union]
    · by_cases h : none ∈ s <;> simp [h]
    · apply Finset.disjoint_left.mpr
      intro x hx hxn
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      by_cases h : none ∈ s <;> simp [h] at hxn
  unfold missingCount
  rw [hsum]
  have hold : (∑ x ∈ oldSide s, missingPlaces (attachLeaf G v) (some x)) +
      (if v ∈ oldSide s then 1 else 0) =
        ∑ x ∈ oldSide s, missingPlaces G x := by
    by_cases hmem : v ∈ oldSide s
    · simp only [hmem, ite_true]
      rw [← Finset.sum_erase_add _ _ hmem]
      have herase : (∑ x ∈ (oldSide s).erase v,
          missingPlaces (attachLeaf G v) (some x)) =
          ∑ x ∈ (oldSide s).erase v, missingPlaces G x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        simp [missingPlaces, degree_attachLeaf_some, hxv]
      have hself : missingPlaces (attachLeaf G v) (some v) + 1 =
          missingPlaces G v := by
        have hd := degree_attachLeaf_some (G := G) v v
        simp only [ite_true] at hd
        unfold missingPlaces
        omega
      rw [herase, ← Finset.sum_erase_add _ _ hmem]
      omega
    · simp only [hmem, ite_false, add_zero]
      apply Finset.sum_congr rfl
      intro x hx
      have hxv : x ≠ v := by
        intro h
        subst x
        exact hmem hx
      simp [missingPlaces, degree_attachLeaf_some, hxv]
  have hnone : missingPlaces (attachLeaf G v) none = 2 := by
    simp [missingPlaces]
  rw [hnone]
  calc
    _ = ((∑ x ∈ oldSide s, missingPlaces (attachLeaf G v) (some x)) +
        (if v ∈ oldSide s then 1 else 0)) + if none ∈ s then 2 else 0 := by
      omega
    _ = _ := by rw [hold]

/-- A nonempty shore retains the deficit inequality after one leaf is
attached.  In particular, this proof does not assume that the cycle condition
used to derive the original inequality survives the degree increase. -/
theorem three_le_cut_add_missing_attachLeaf {G : SimpleGraph V} (v : V)
    (hdeg : ∀ x, G.degree x ≤ 3) (hv : G.degree v < 3)
    (hdef : ∀ t : Finset V, t.Nonempty → 3 ≤ cutCard G t + missingCount G t)
    (s : Finset (Option V)) (hs : s.Nonempty) :
    3 ≤ cutCard (attachLeaf G v) s + missingCount (attachLeaf G v) s := by
  classical
  have hc := cutCard_attachLeaf (G := G) v s
  have hm := missingCount_attachLeaf v hdeg hv s
  by_cases ht : (oldSide s).Nonempty
  · have hd := hdef (oldSide s) ht
    by_cases hn : none ∈ s <;> by_cases hv' : v ∈ oldSide s <;>
      simp [hn, hv'] at hc hm <;> omega
  · have ht' : oldSide s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => ht ⟨x, hx⟩)
    have hn : none ∈ s := by
      obtain ⟨x, hx⟩ := hs
      cases x with
      | some a => exact (ht ⟨a, (mem_oldSide.mpr hx)⟩).elim
      | none => exact hx
    have hv' : v ∉ oldSide s := by simp [ht']
    have hc0 : cutCard G (∅ : Finset V) = 0 := by simp [cutCard, arcBoundary]
    have hm0 : missingCount G (∅ : Finset V) = 0 := by simp [missingCount]
    simp [ht', hn, hc0, hm0] at hc hm
    omega


/-- The vertices of one Boolean colour. -/
def colourClass (c : V → Bool) (b : Bool) : Finset V :=
  Finset.univ.filter fun x => c x = b

/-- The free stubs carried by vertices of one Boolean colour. -/
def colourStubs (G : SimpleGraph V) (c : V → Bool) (b : Bool) : Finset (FreeStub G) :=
  Finset.univ.filter fun p => c (stubVertex p) = b

/-- The number of free stubs of a colour. -/
def colourStubCount (G : SimpleGraph V) (c : V → Bool) (b : Bool) : ℕ :=
  (colourStubs G c b).card

/-- Filtered stub counting agrees with the vertex-sum interface from
`CompletionRing`. -/
theorem card_colourStubs (G : SimpleGraph V) (c : V → Bool) (b : Bool) :
    colourStubCount G c b = missingCount G (colourClass c b) := by
  classical
  unfold colourStubCount colourStubs colourClass missingCount FreeStub stubVertex
  rw [Finset.card_filter, Fintype.sum_sigma]
  calc
    (∑ x, ∑ _, if c x = b then 1 else 0) =
        ∑ x, if c x = b then missingPlaces G x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : c x = b <;> simp [hx]
    _ = _ := by rw [← Finset.sum_filter]

private theorem oldSide_colourClass_attachLeaf {G : SimpleGraph V}
    (c : G.Coloring Bool) (v : V) (b : Bool) :
    oldSide (colourClass (attachLeafColor c v) b) = colourClass c b := by
  ext x
  rw [mem_oldSide, colourClass, Finset.mem_filter, colourClass, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

/-- One attachment consumes one stub of its own colour. -/
theorem colourStubCount_attachLeaf_same {G : SimpleGraph V} (c : G.Coloring Bool)
    (v : V) (hdeg : ∀ x, G.degree x ≤ 3) (hv : G.degree v < 3) :
    colourStubCount (attachLeaf G v) (attachLeafColor c v) (c v) + 1 =
      colourStubCount G c (c v) := by
  have hm := missingCount_attachLeaf v hdeg hv
    (colourClass (attachLeafColor c v) (c v))
  rw [oldSide_colourClass_attachLeaf] at hm
  have hn : none ∉ colourClass (attachLeafColor c v) (c v) := by
    rw [colourClass, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact (c v).not_ne_self
  have hv' : v ∈ colourClass c (c v) := by
    rw [colourClass, Finset.mem_filter]
    simp
  simp only [hn, hv', ite_true, ite_false, add_zero] at hm
  rw [card_colourStubs, card_colourStubs]
  exact hm

/-- One attachment creates two free stubs of the opposite colour. -/
theorem colourStubCount_attachLeaf_opposite {G : SimpleGraph V} (c : G.Coloring Bool)
    (v : V) (hdeg : ∀ x, G.degree x ≤ 3) (hv : G.degree v < 3) :
    colourStubCount (attachLeaf G v) (attachLeafColor c v) (!(c v)) =
      colourStubCount G c (!(c v)) + 2 := by
  have hm := missingCount_attachLeaf v hdeg hv
    (colourClass (attachLeafColor c v) (!(c v)))
  rw [oldSide_colourClass_attachLeaf] at hm
  have hn : none ∈ colourClass (attachLeafColor c v) (!(c v)) := by
    rw [colourClass, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    rfl
  have hv' : v ∉ colourClass c (!(c v)) := by
    rw [colourClass, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact (c v).not_ne_self.symm
  simp only [hn, hv', ite_true, ite_false, add_zero] at hm
  rw [card_colourStubs, card_colourStubs]
  exact hm

private theorem sum_degree_add_missing (G : SimpleGraph V) (s : Finset V)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    (∑ v ∈ s, G.degree v) + missingCount G s = 3 * s.card := by
  unfold missingCount missingPlaces
  rw [← Finset.sum_add_distrib]
  have hs : ∀ v, G.degree v + (3 - G.degree v) = 3 := by
    intro v
    have hd := hdeg v
    omega
  simp_rw [hs]
  simp [Nat.mul_comm]

private theorem coloring_isBipartiteWith {G : SimpleGraph V} (c : G.Coloring Bool) :
    G.IsBipartiteWith (↑(colourClass c false) : Set V) (↑(colourClass c true) : Set V) where
  disjoint := by
    apply Set.disjoint_left.mpr
    intro x hx hf
    simp only [colourClass, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx hf
    rw [hx] at hf
    exact Bool.noConfusion hf
  mem_of_adj := by
    intro x y hxy
    have hc := c.valid hxy
    cases hx : c x <;> cases hy : c y <;> simp_all [colourClass]

/-- A difference of `d` between the vertex colour classes gives exactly `3*d`
more free stubs on the larger side. -/
theorem colourStubCount_eq_add_three_mul {G : SimpleGraph V} (c : G.Coloring Bool)
    (hdeg : ∀ v, G.degree v ≤ 3) (d : ℕ)
    (hcard : (colourClass c true).card = (colourClass c false).card + d) :
    colourStubCount G c true = colourStubCount G c false + 3 * d := by
  have hbip := coloring_isBipartiteWith c
  have hfalse := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges hbip
  have htrue := SimpleGraph.isBipartiteWith_sum_degrees_eq_card_edges' hbip
  have hsum : (∑ x ∈ colourClass c false, G.degree x) =
      ∑ x ∈ colourClass c true, G.degree x := hfalse.trans htrue.symm
  have hmfalse := sum_degree_add_missing G (colourClass c false) hdeg
  have hmtrue := sum_degree_add_missing G (colourClass c true) hdeg
  rw [card_colourStubs, card_colourStubs]
  omega

variable {E : Type}

/-- Adjoin one labelled bridge from an old vertex `v` to `none`. -/
def leafNetwork (G : Network V E) (v : V) : Network (Option V) (E ⊕ Unit) where
  src := Sum.elim (fun e => some (G.src e)) (fun _ => some v)
  dst := Sum.elim (fun e => some (G.dst e)) (fun _ => none)
  loopless := by
    rintro (e | u) h
    · exact G.loopless e (Option.some_injective _ h)
    · cases h

/-- The old network embedded in its one-leaf extension. -/
def leafNetworkEmbedding (G : Network V E) (v : V) :
    NetworkEmbedding G (leafNetwork G v) where
  vertex := Function.Embedding.some
  label := ⟨Sum.inl, Sum.inl_injective⟩
  source _ := rfl
  target _ := rfl

/-- Extend edge weights by `t` on the new leaf edge. -/
def leafWeights (w : E → ℝ) (t : ℝ) : E ⊕ Unit → ℝ :=
  Sum.elim w (fun _ => t)

/-- The old labels available in the extended network. -/
private def oldLeafLabels [Fintype E] : Finset (E ⊕ Unit) :=
  Finset.univ.image Sum.inl

/-- Forget the new label in a subset of the extended label type. -/
def oldLeafPart [Fintype E] (F : Finset (E ⊕ Unit)) : Finset E :=
  Finset.univ.filter fun e => Sum.inl e ∈ F

private theorem oldLeafPart_image [Fintype E] (F : Finset E) :
    oldLeafPart (F.image Sum.inl) = F := by
  ext e
  simp [oldLeafPart]

private theorem new_not_mem_oldLeafLabels [Fintype E] :
    Sum.inr () ∉ (oldLeafLabels : Finset (E ⊕ Unit)) := by
  simp [oldLeafLabels]

private theorem univ_leafLabels [Fintype E] :
    (Finset.univ : Finset (E ⊕ Unit)) =
      insert (Sum.inr ()) oldLeafLabels := by
  ext e
  cases e <;> simp [oldLeafLabels]

omit [Fintype V] in
private theorem isForest_oldLeafLabels (G : Network V E) (v : V) (F : Finset E) :
    IsForest (leafNetwork G v) (F.image Sum.inl) ↔ IsForest G F := by
  simpa only [Finset.map_eq_image, leafNetworkEmbedding, Function.Embedding.coeFn_mk] using
    (leafNetworkEmbedding G v).isForest_map_iff F

omit [Fintype V] in
private theorem massOn_oldLeafLabels [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (A : Finset E → Prop) :
    massOn (leafNetwork G v) (leafWeights w t) oldLeafLabels
        (fun F => A (oldLeafPart F)) = mass G w A := by
  classical
  rw [← massOn_univ]
  unfold massOn
  rw [oldLeafLabels, Finset.powerset_image]
  have hinj : Set.InjOn (fun F : Finset E => F.image (Sum.inl : E → E ⊕ Unit))
      ((Finset.univ : Finset E).powerset : Set (Finset E)) :=
    (Finset.image_injective Sum.inl_injective).injOn
  rw [Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro F _
  have hforest := isForest_oldLeafLabels G v F
  have hprod : (∏ e ∈ F.image Sum.inl, leafWeights w t e) = ∏ e ∈ F, w e := by
    rw [Finset.prod_image]
    · rfl
    · intro a _ b _ h
      exact Sum.inl_injective h
  simp only [hforest, oldLeafPart_image, hprod]

omit [Fintype V] in
private theorem not_conn_none_of_oldLeafLabels [Fintype E] (G : Network V E)
    (v : V) {F : Finset (E ⊕ Unit)} (hF : F ⊆ oldLeafLabels) :
    ¬ Conn (leafNetwork G v) F (some v) none := by
  intro hc
  have hp : F ∈ oldLeafLabels.powerset := Finset.mem_powerset.mpr hF
  rw [oldLeafLabels, Finset.powerset_image] at hp
  obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hp
  have hc' : Conn (leafNetwork G v) (A.map (leafNetworkEmbedding G v).label)
      ((leafNetworkEmbedding G v).vertex v) none := by
    simpa only [Finset.map_eq_image, leafNetworkEmbedding, Function.Embedding.coeFn_mk,
      Function.Embedding.some] using hc
  rcases (leafNetworkEmbedding G v).conn_map_eq_or_inRange A hc' with h | ⟨_, hnone⟩
  · change (some v : Option V) = none at h
    cases h
  · obtain ⟨x, hx⟩ := hnone
    change (some x : Option V) = none at hx
    cases hx

omit [Fintype V] in
/-- Forest mass after adding a bridge is `1+t` times the old mass. -/
theorem mass_leafNetwork [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (A : Finset E → Prop) :
    mass (leafNetwork G v) (leafWeights w t) (fun F => A (oldLeafPart F)) =
      (1 + t) * mass G w A := by
  classical
  rw [← massOn_univ]
  have huniv : (Finset.univ : Finset (E ⊕ Unit)) =
      @insert (E ⊕ Unit) (Finset (E ⊕ Unit))
        (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b)))
        (Sum.inr ()) oldLeafLabels := by
    ext e
    cases e <;> simp [oldLeafLabels]
  rw [huniv]
  have hsecond :
      massOn (leafNetwork G v) (leafWeights w t) oldLeafLabels
        (fun F => ¬ Conn (leafNetwork G v) F (some v) none ∧
          A (oldLeafPart (@insert (E ⊕ Unit) (Finset (E ⊕ Unit))
            (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b)))
            (Sum.inr ()) F))) =
      massOn (leafNetwork G v) (leafWeights w t) oldLeafLabels
        (fun F => A (oldLeafPart F)) := by
    unfold massOn
    apply Finset.sum_congr rfl
    intro F hF
    have hn := not_conn_none_of_oldLeafLabels G v (Finset.mem_powerset.mp hF)
    have hp : oldLeafPart (@insert (E ⊕ Unit) (Finset (E ⊕ Unit))
        (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b)))
        (Sum.inr ()) F) = oldLeafPart F := by
      ext e
      simp [oldLeafPart]
    simp [hn, hp]
  calc
    _ = massOn (leafNetwork G v) (leafWeights w t) oldLeafLabels
        (fun F => A (oldLeafPart F)) +
        t * massOn (leafNetwork G v) (leafWeights w t) oldLeafLabels
        (fun F => ¬ Conn (leafNetwork G v) F (some v) none ∧
          A (oldLeafPart (@insert (E ⊕ Unit) (Finset (E ⊕ Unit))
            (@Finset.instInsert _ (fun a b => Classical.propDecidable (a = b)))
            (Sum.inr ()) F))) := by
      simpa only [leafNetwork, leafWeights, Sum.elim_inr] using
        massOn_insert (leafNetwork G v) (leafWeights w t) oldLeafLabels
          (Sum.inr ()) new_not_mem_oldLeafLabels (fun F => A (oldLeafPart F))
    _ = (1 + t) * mass G w A := by
      rw [hsecond, massOn_oldLeafLabels]
      ring

private theorem strippedWeights_leafWeights [Fintype E] (w : E → ℝ)
    (t : ℝ) (e f : E) :
    RatioSectors.strippedWeights (leafWeights w t) (Sum.inl e) (Sum.inl f) =
      leafWeights (RatioSectors.strippedWeights w e f) t := by
  funext g
  cases g <;> simp only [RatioSectors.strippedWeights, Function.update_apply,
    leafWeights, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, ite_false]

open RatioSectors in
omit [Fintype V] in
theorem sectorA_leafNetwork [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (e f : E) :
    sectorA (leafNetwork G v) (leafWeights w t) (Sum.inl e) (Sum.inl f) =
      (1 + t) * sectorA G w e f := by
  unfold sectorA
  rw [strippedWeights_leafWeights]
  simpa [oldLeafPart] using mass_leafNetwork G v (strippedWeights w e f) t
    (fun F => e ∉ F ∧ f ∉ F)

open RatioSectors in
omit [Fintype V] in
theorem sectorB_leafNetwork [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (e f : E) :
    sectorB (leafNetwork G v) (leafWeights w t) (Sum.inl e) (Sum.inl f) =
      (1 + t) * sectorB G w e f := by
  unfold sectorB
  rw [strippedWeights_leafWeights]
  simpa [oldLeafPart] using mass_leafNetwork G v (strippedWeights w e f) t
    (fun F => e ∈ F ∧ f ∉ F)

open RatioSectors in
omit [Fintype V] in
theorem sectorC_leafNetwork [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (e f : E) :
    sectorC (leafNetwork G v) (leafWeights w t) (Sum.inl e) (Sum.inl f) =
      (1 + t) * sectorC G w e f := by
  unfold sectorC
  rw [strippedWeights_leafWeights]
  simpa [oldLeafPart] using mass_leafNetwork G v (strippedWeights w e f) t
    (fun F => e ∉ F ∧ f ∈ F)

open RatioSectors in
omit [Fintype V] in
theorem sectorD_leafNetwork [Fintype E] (G : Network V E) (v : V)
    (w : E → ℝ) (t : ℝ) (e f : E) :
    sectorD (leafNetwork G v) (leafWeights w t) (Sum.inl e) (Sum.inl f) =
      (1 + t) * sectorD G w e f := by
  unfold sectorD
  rw [strippedWeights_leafWeights]
  simpa [oldLeafPart] using mass_leafNetwork G v (strippedWeights w e f) t
    (fun F => e ∈ F ∧ f ∈ F)


/-- The data which vary during iterated leaf attachment. -/
structure LeafState where
  Vertex : Type
  Label : Type
  [vertexFintype : Fintype Vertex]
  [labelFintype : Fintype Label]
  graph : SimpleGraph Vertex
  coloring : graph.Coloring Bool
  network : Network Vertex Label
  weights : Label → ℝ
  left : Label
  right : Label
  leafWeight : ℝ

namespace LeafState

/-- These wrappers keep all typeclass search local to the state. -/
def DegreeBound (M : LeafState) : Prop :=
  letI := M.vertexFintype
  ∀ x, M.graph.degree x ≤ 3

/-- The direct deficit condition, not the stronger cycle condition from which
it was originally derived. -/
def Deficit (M : LeafState) : Prop :=
  letI := M.vertexFintype
  ∀ s : Finset M.Vertex, s.Nonempty →
    3 ≤ cutCard M.graph s + missingCount M.graph s

/-- Number of free stubs of colour `true`. -/
def trueStubs (M : LeafState) : ℕ :=
  letI := M.vertexFintype
  colourStubCount M.graph M.coloring true

/-- Number of free stubs of colour `false`. -/
def falseStubs (M : LeafState) : ℕ :=
  letI := M.vertexFintype
  colourStubCount M.graph M.coloring false

/-- The four sector masses, with the finite-label instance made local. -/
def sectorA (M : LeafState) : ℝ :=
  letI := M.labelFintype
  RatioSectors.sectorA M.network M.weights M.left M.right

/-- Sector `B`. -/
def sectorB (M : LeafState) : ℝ :=
  letI := M.labelFintype
  RatioSectors.sectorB M.network M.weights M.left M.right

/-- Sector `C`. -/
def sectorC (M : LeafState) : ℝ :=
  letI := M.labelFintype
  RatioSectors.sectorC M.network M.weights M.left M.right

/-- Sector `D`. -/
def sectorD (M : LeafState) : ℝ :=
  letI := M.labelFintype
  RatioSectors.sectorD M.network M.weights M.left M.right

/-- Add one leaf to every component of the state. -/
def step (M : LeafState) (v : M.Vertex) : LeafState :=
  letI := M.vertexFintype
  letI := M.labelFintype
  { Vertex := Option M.Vertex
    Label := M.Label ⊕ Unit
    graph := attachLeaf M.graph v
    coloring := attachLeafColoring M.coloring v
    network := leafNetwork M.network v
    weights := leafWeights M.weights M.leafWeight
    left := Sum.inl M.left
    right := Sum.inl M.right
    leafWeight := M.leafWeight }

/-- The attachment vertex has a free degree-three place. -/
def FreeVertex (M : LeafState) (v : M.Vertex) : Prop :=
  letI := M.vertexFintype
  M.graph.degree v < 3

end LeafState

/-- The common sector factor and the injections of old vertices and labels. -/
structure LeafScaling (M N : LeafState) (d : ℕ) where
  vertex : M.Vertex → N.Vertex
  vertex_injective : Function.Injective vertex
  adj_iff : ∀ x y, N.graph.Adj (vertex x) (vertex y) ↔ M.graph.Adj x y
  label : M.Label → N.Label
  label_injective : Function.Injective label
  map_left : label M.left = N.left
  map_right : label M.right = N.right
  weight : ∀ e, N.weights (label e) = M.weights e
  leafWeight_eq : N.leafWeight = M.leafWeight
  sectorA_eq : N.sectorA = (1 + M.leafWeight) ^ d * M.sectorA
  sectorB_eq : N.sectorB = (1 + M.leafWeight) ^ d * M.sectorB
  sectorC_eq : N.sectorC = (1 + M.leafWeight) ^ d * M.sectorC
  sectorD_eq : N.sectorD = (1 + M.leafWeight) ^ d * M.sectorD

namespace LeafScaling

/-- The zero-step scaling. -/
def refl (M : LeafState) : LeafScaling M M 0 where
  vertex := id
  vertex_injective := Function.injective_id
  adj_iff _ _ := Iff.rfl
  label := id
  label_injective := Function.injective_id
  map_left := rfl
  map_right := rfl
  weight _ := rfl
  leafWeight_eq := rfl
  sectorA_eq := by simp [LeafState.sectorA]
  sectorB_eq := by simp [LeafState.sectorB]
  sectorC_eq := by simp [LeafState.sectorC]
  sectorD_eq := by simp [LeafState.sectorD]

/-- Compose two finite scalings. -/
def trans {M K N : LeafState} {d e : ℕ}
    (s : LeafScaling M K d) (r : LeafScaling K N e) : LeafScaling M N (d + e) where
  vertex := r.vertex ∘ s.vertex
  vertex_injective := r.vertex_injective.comp s.vertex_injective
  adj_iff x y := (r.adj_iff (s.vertex x) (s.vertex y)).trans (s.adj_iff x y)
  label := r.label ∘ s.label
  label_injective := r.label_injective.comp s.label_injective
  map_left := by dsimp; rw [s.map_left, r.map_left]
  map_right := by dsimp; rw [s.map_right, r.map_right]
  weight e := (r.weight (s.label e)).trans (s.weight e)
  leafWeight_eq := r.leafWeight_eq.trans s.leafWeight_eq
  sectorA_eq := by
    rw [r.sectorA_eq, s.leafWeight_eq, s.sectorA_eq, pow_add]
    ring
  sectorB_eq := by
    rw [r.sectorB_eq, s.leafWeight_eq, s.sectorB_eq, pow_add]
    ring
  sectorC_eq := by
    rw [r.sectorC_eq, s.leafWeight_eq, s.sectorC_eq, pow_add]
    ring
  sectorD_eq := by
    rw [r.sectorD_eq, s.leafWeight_eq, s.sectorD_eq, pow_add]
    ring

/-- The exact scaling by one leaf. -/
def step (M : LeafState) (v : M.Vertex) : LeafScaling M (M.step v) 1 where
  vertex := some
  vertex_injective := Option.some_injective _
  adj_iff _ _ := Iff.rfl
  label := Sum.inl
  label_injective := Sum.inl_injective
  map_left := rfl
  map_right := rfl
  weight _ := rfl
  leafWeight_eq := rfl
  sectorA_eq := by
    let _ := M.labelFintype
    change RatioSectors.sectorA (leafNetwork M.network v)
      (leafWeights M.weights M.leafWeight) (Sum.inl M.left) (Sum.inl M.right) =
        (1 + M.leafWeight) ^ 1 * M.sectorA
    simpa [pow_one, LeafState.sectorA] using
      sectorA_leafNetwork M.network v M.weights M.leafWeight M.left M.right
  sectorB_eq := by
    let _ := M.labelFintype
    change RatioSectors.sectorB (leafNetwork M.network v)
      (leafWeights M.weights M.leafWeight) (Sum.inl M.left) (Sum.inl M.right) =
        (1 + M.leafWeight) ^ 1 * M.sectorB
    simpa [pow_one, LeafState.sectorB] using
      sectorB_leafNetwork M.network v M.weights M.leafWeight M.left M.right
  sectorC_eq := by
    let _ := M.labelFintype
    change RatioSectors.sectorC (leafNetwork M.network v)
      (leafWeights M.weights M.leafWeight) (Sum.inl M.left) (Sum.inl M.right) =
        (1 + M.leafWeight) ^ 1 * M.sectorC
    simpa [pow_one, LeafState.sectorC] using
      sectorC_leafNetwork M.network v M.weights M.leafWeight M.left M.right
  sectorD_eq := by
    let _ := M.labelFintype
    change RatioSectors.sectorD (leafNetwork M.network v)
      (leafWeights M.weights M.leafWeight) (Sum.inl M.left) (Sum.inl M.right) =
        (1 + M.leafWeight) ^ 1 * M.sectorD
    simpa [pow_one, LeafState.sectorD] using
      sectorD_leafNetwork M.network v M.weights M.leafWeight M.left M.right

end LeafScaling

namespace LeafState

/-- One step consumes one `true` stub. -/
theorem step_trueStubs (M : LeafState) (v : M.Vertex)
    (hdeg : M.DegreeBound) (hv : M.FreeVertex v)
    (hcv : M.coloring v = true) : (M.step v).trueStubs + 1 = M.trueStubs := by
  let _ := M.vertexFintype
  change colourStubCount (attachLeaf M.graph v) (attachLeafColor M.coloring v) true + 1 =
    colourStubCount M.graph M.coloring true
  simpa [hcv] using colourStubCount_attachLeaf_same M.coloring v hdeg hv

/-- One step creates two `false` stubs. -/
theorem step_falseStubs (M : LeafState) (v : M.Vertex)
    (hdeg : M.DegreeBound) (hv : M.FreeVertex v)
    (hcv : M.coloring v = true) : (M.step v).falseStubs = M.falseStubs + 2 := by
  let _ := M.vertexFintype
  change colourStubCount (attachLeaf M.graph v) (attachLeafColor M.coloring v) false =
    colourStubCount M.graph M.coloring false + 2
  simpa [hcv] using colourStubCount_attachLeaf_opposite M.coloring v hdeg hv

end LeafState

/-- Balance the free stubs by induction on `d`, with all graph hypotheses
explicit at each step. -/
theorem exists_balanced (M : LeafState) (d : ℕ)
    (hstubs : M.trueStubs = M.falseStubs + 3 * d)
    (hconn : M.graph.Connected) (hdeg : M.DegreeBound) (hdef : M.Deficit) :
    ∃ N : LeafState, N.trueStubs = N.falseStubs ∧ N.graph.Connected ∧
      N.DegreeBound ∧ N.Deficit ∧ Nonempty (LeafScaling M N d) := by
  induction d generalizing M with
  | zero => exact ⟨M, by omega, hconn, hdeg, hdef, ⟨LeafScaling.refl M⟩⟩
  | succ d ih =>
      let _ := M.vertexFintype
      have hpos : 0 < M.trueStubs := by omega
      have hnon : (colourStubs M.graph M.coloring true).Nonempty :=
        Finset.card_pos.mp hpos
      let p : FreeStub M.graph := hnon.choose
      have hp := Finset.mem_filter.mp hnon.choose_spec
      let v : M.Vertex := stubVertex p
      have hcv : M.coloring v = true := hp.2
      have hpv : 0 < missingPlaces M.graph v :=
        Nat.zero_lt_of_lt p.2.isLt
      have hv : M.FreeVertex v := by
        change M.graph.degree v < 3
        have hd := hdeg v
        unfold missingPlaces at hpv
        omega
      have ht := M.step_trueStubs v hdeg hv hcv
      have hf := M.step_falseStubs v hdeg hv hcv
      have hnstubs : (M.step v).trueStubs = (M.step v).falseStubs + 3 * d := by
        omega
      have hnconn : (M.step v).graph.Connected := by
        change (attachLeaf M.graph v).Connected
        exact connected_attachLeaf v hconn
      have hndeg : (M.step v).DegreeBound := by
        exact degree_attachLeaf_le_three v hdeg hv
      have hndef : (M.step v).Deficit := by
        exact three_le_cut_add_missing_attachLeaf v hdeg hv hdef
      obtain ⟨N, hb, hc, hd, hdf, ⟨r⟩⟩ := ih (M.step v) hnstubs hnconn hndeg hndef
      refine ⟨N, hb, hc, hd, hdf, ?_⟩
      exact ⟨by simpa [Nat.add_comm] using (LeafScaling.step M v).trans r⟩

/-- Package a simple graph, its marked edges, and their forest weights. -/
def initialState {V : Type} [Fintype V] (G : SimpleGraph V) (c : G.Coloring Bool)
    (w : G.edgeSet → ℝ) (e f : G.edgeSet) (t : ℝ) : LeafState where
  Vertex := V
  Label := G.edgeSet
  graph := G
  coloring := c
  network := SimpleNetwork.toNetwork G
  weights := w
  left := e
  right := f
  leafWeight := t

/-- The leaf-balancing construction in Lemma `lem:complete`: `d` leaves
balance the stubs, preserve all graph requirements, and multiply every sector
by the positive factor `(1+t)^d`. -/
theorem exists_balanced_leaf_extension {V : Type} [Fintype V]
    (G : SimpleGraph V) (c : G.Coloring Bool) (w : G.edgeSet → ℝ)
    (e f : G.edgeSet) (t : ℝ) (d : ℕ)
    (hconn : G.Connected) (hdeg : ∀ x, G.degree x ≤ 3)
    (hcycle : HasThreeDegreeTwoOnCycles G) (ht : 0 < t)
    (hcard : (colourClass c true).card = (colourClass c false).card + d) :
    ∃ N : LeafState, N.trueStubs = N.falseStubs ∧ N.graph.Connected ∧
      N.DegreeBound ∧ N.Deficit ∧
      Nonempty (LeafScaling (initialState G c w e f t) N d) ∧
      0 < (1 + t) ^ d := by
  let M := initialState G c w e f t
  have hstubs : M.trueStubs = M.falseStubs + 3 * d := by
    exact colourStubCount_eq_add_three_mul c hdeg d hcard
  have hdef : M.Deficit := by
    intro s hs
    exact three_le_cut_add_missing G s hs hdeg hcycle
  obtain ⟨N, hb, hc, hd, hdf, hscale⟩ :=
    exists_balanced M d hstubs hconn hdeg hdef
  exact ⟨N, hb, hc, hd, hdf, hscale, pow_pos (by linarith) d⟩
end LargeFugacity.LeafBalance
