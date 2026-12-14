module

public import LargeFugacity.AuxiliarySpliceIteration
public import LargeFugacity.CubicSplice
public import LargeFugacity.SpliceCuts
public import LargeFugacity.CayleyCuts
public import LargeFugacity.CayleyGirth
public import LargeFugacity.ReducedWords
public import LargeFugacity.CubicCuts
import Mathlib.Tactic

/-!
# The local step in the auxiliary splice iteration

The current graph and the seed are finite and cubic.  Their three-element
neighbor sets at the deleted vertices can therefore be matched.  The new cut
consists of the two matching edges which do not meet the new selected vertex.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.SpliceOneStep

open SimpleGraph
open scoped Classical

open LargeFugacity.AuxiliarySpliceIteration
open LargeFugacity.CubicCuts

universe u v

variable {W : Type v} {H : SimpleGraph W} {w : W}

/-- Cubicity supplies the matching required by the splice. -/
def neighborEquiv (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (hS : IsCubic S.graph) (hH : IsCubic H) :
    S.graph.neighborSet S.x ≃ H.neighborSet w := by
  apply Fintype.equivOfCardEq
  calc
    Fintype.card (S.graph.neighborSet S.x) = S.graph.degree S.x :=
      SimpleGraph.card_neighborSet_eq_degree S.graph S.x
    _ = 3 := hS S.x
    _ = H.degree w := (hH w).symm
    _ = Fintype.card (H.neighborSet w) :=
      (SimpleGraph.card_neighborSet_eq_degree H w).symm

/-- The matching edge corresponding to a neighbor of the deleted seed vertex. -/
def crossEdge (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (b : H.neighborSet w) : Sym2 (CubicSplice.Vertex S.x w) :=
  s(Sum.inl (CubicSplice.matchedLeft S.graph H e b.1 b.2),
    Sum.inr ⟨b.1, b.2.ne'⟩)

/-- The two matching edges not incident to the selected fresh terminal. -/
def newCut (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    Finset (Sym2 (CubicSplice.Vertex S.x w)) :=
  (Finset.univ.erase (e ⟨S.o, S.x_adj_o⟩)).image (crossEdge S e)

lemma crossEdge_adj (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (b : H.neighborSet w) :
    (CubicSplice.splice S.graph H S.x w e).Adj
      (Sum.inl (CubicSplice.matchedLeft S.graph H e b.1 b.2))
      (Sum.inr ⟨b.1, b.2.ne'⟩) := by
  refine ⟨(e.symm b).2, ?_⟩
  change b.1 = (e ⟨((e.symm b) : S.graph.neighborSet S.x).1, (e.symm b).2⟩).1
  rw [e.apply_symm_apply]

lemma adj_inl_inr_iff (S : SpliceState) (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (a : {x : S.VertexType // x ≠ S.x}) (b : H.neighborSet w) :
    (CubicSplice.splice S.graph H S.x w e).Adj (Sum.inl a)
        (Sum.inr ⟨b.1, b.2.ne'⟩) ↔
      a = CubicSplice.matchedLeft S.graph H e b.1 b.2 := by
  constructor
  · intro hab
    exact CubicSplice.matched_left_unique S.graph H e ⟨b.1, b.2.ne'⟩ hab
      (crossEdge_adj S e b)
  · rintro rfl
    exact crossEdge_adj S e b

lemma crossEdge_injective (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    Function.Injective (crossEdge S e) := by
  intro b c h
  simp only [crossEdge, Sym2.eq_iff] at h
  rcases h with h | h
  · have hbc : (⟨b.1, b.2.ne'⟩ : {y : W // y ≠ w}) = ⟨c.1, c.2.ne'⟩ :=
      Sum.inr.inj h.2
    exact Subtype.ext (congrArg (fun z : {y : W // y ≠ w} => z.1) hbc)
  · cases h.1

lemma newCut_card (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (hH : IsCubic H) :
    (newCut S e).card = 2 := by
  rw [newCut, Finset.card_image_of_injective _ (crossEdge_injective S e),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hc : Fintype.card (H.neighborSet w) = 3 := by
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hH w
  omega

lemma mem_newCut_iff (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    {d : Sym2 (CubicSplice.Vertex S.x w)} :
    d ∈ newCut S e ↔ ∃ b : H.neighborSet w,
      b ≠ e ⟨S.o, S.x_adj_o⟩ ∧ d = crossEdge S e b := by
  simp only [newCut, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor <;> rintro ⟨b, hb, rfl⟩ <;> exact ⟨b, hb, rfl⟩

lemma matchedLeft_selected (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    CubicSplice.matchedLeft S.graph H e (e ⟨S.o, S.x_adj_o⟩).1
        (e ⟨S.o, S.x_adj_o⟩).2 = ⟨S.o, S.o_ne_x⟩ := by
  apply Subtype.ext
  change (e.symm (e ⟨S.o, S.x_adj_o⟩)).1 = S.o
  rw [e.symm_apply_apply]

lemma newCut_avoids_selected (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    Avoids (newSelected H S e) (newCut S e) := by
  intro d hd
  rw [mem_newCut_iff] at hd
  obtain ⟨b, hb, rfl⟩ := hd
  simp only [crossEdge, newSelected, Sym2.mem_iff]
  rintro (h | h)
  · cases h
  · have hbe : b = e ⟨S.o, S.x_adj_o⟩ := by
      apply Subtype.ext
      exact (congrArg (fun z : {y : W // y ≠ w} => z.1) (Sum.inr.inj h)).symm
    exact hb hbe

lemma newCut_right (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    ∀ d ∈ newCut S e, ∃ z, z ∈ d ∧ ∃ b, z = Sum.inr b := by
  intro d hd
  rw [mem_newCut_iff] at hd
  obtain ⟨b, hb, rfl⟩ := hd
  exact ⟨Sum.inr ⟨b.1, b.2.ne'⟩, by simp [crossEdge], ⟨_, rfl⟩⟩

/-- Membership in the punctured boundary for an edge directed from left to right. -/
lemma pair_inl_inr_boundary (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (a : {x : S.VertexType // x ≠ S.x}) (c : {y : W // y ≠ w}) :
    s(Sum.inl a, Sum.inr c) ∈
        {d | d ∈ (CubicSplice.splice S.graph H S.x w e).edgeSet ∧ newOrigin S ∉ d ∧
          ((∃ x y, d = s(x, y) ∧ x ∈ {z | ∃ b, z = Sum.inr b} ∧
              y ∉ {z | ∃ b, z = Sum.inr b}) ∨
            (∃ x y, d = s(x, y) ∧ x ∉ {z | ∃ b, z = Sum.inr b} ∧
              y ∈ {z | ∃ b, z = Sum.inr b}))} ↔
      (CubicSplice.splice S.graph H S.x w e).Adj (Sum.inl a) (Sum.inr c) ∧
        newOrigin S ∉ s(Sum.inl a, Sum.inr c) := by
  constructor
  · rintro ⟨had, ho, _⟩
    exact ⟨had, ho⟩
  · rintro ⟨had, ho⟩
    refine ⟨had, ho, Or.inr ⟨Sum.inl a, Sum.inr c, rfl, ?_, ⟨c, rfl⟩⟩⟩
    rintro ⟨b, hb⟩
    cases hb

lemma not_pair_inl_inl_boundary (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (a c : {x : S.VertexType // x ≠ S.x}) :
    s(Sum.inl a, Sum.inl c) ∉
        {d | d ∈ (CubicSplice.splice S.graph H S.x w e).edgeSet ∧ newOrigin S ∉ d ∧
          ((∃ x y, d = s(x, y) ∧ x ∈ {z | ∃ b, z = Sum.inr b} ∧
              y ∉ {z | ∃ b, z = Sum.inr b}) ∨
            (∃ x y, d = s(x, y) ∧ x ∉ {z | ∃ b, z = Sum.inr b} ∧
              y ∈ {z | ∃ b, z = Sum.inr b}))} := by
  rintro ⟨had, ho, hcross | hcross⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ := hcross
    have hxmem : x ∈ s(Sum.inl a, Sum.inl c) := by rw [hxy]; simp
    simp only [Sym2.mem_iff] at hxmem
    rcases hxmem with rfl | rfl
    · obtain ⟨b, hb⟩ := hx
      cases hb
    · obtain ⟨b, hb⟩ := hx
      cases hb
  · obtain ⟨x, y, hxy, hx, hy⟩ := hcross
    have hymem : y ∈ s(Sum.inl a, Sum.inl c) := by rw [hxy]; simp
    simp only [Sym2.mem_iff] at hymem
    rcases hymem with rfl | rfl
    · obtain ⟨b, hb⟩ := hy
      cases hb
    · obtain ⟨b, hb⟩ := hy
      cases hb

lemma not_pair_inr_inr_boundary (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (a c : {y : W // y ≠ w}) :
    s(Sum.inr a, Sum.inr c) ∉
        {d | d ∈ (CubicSplice.splice S.graph H S.x w e).edgeSet ∧ newOrigin S ∉ d ∧
          ((∃ x y, d = s(x, y) ∧ x ∈ {z | ∃ b, z = Sum.inr b} ∧
              y ∉ {z | ∃ b, z = Sum.inr b}) ∨
            (∃ x y, d = s(x, y) ∧ x ∉ {z | ∃ b, z = Sum.inr b} ∧
              y ∈ {z | ∃ b, z = Sum.inr b}))} := by
  rintro ⟨had, ho, hcross | hcross⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ := hcross
    have hymem : y ∈ s(Sum.inr a, Sum.inr c) := by rw [hxy]; simp
    simp only [Sym2.mem_iff] at hymem
    rcases hymem with rfl | rfl
    · exact hy ⟨a, rfl⟩
    · exact hy ⟨c, rfl⟩
  · obtain ⟨x, y, hxy, hx, hy⟩ := hcross
    have hxmem : x ∈ s(Sum.inr a, Sum.inr c) := by rw [hxy]; simp
    simp only [Sym2.mem_iff] at hxmem
    rcases hxmem with rfl | rfl
    · exact hx ⟨a, rfl⟩
    · exact hx ⟨c, rfl⟩

lemma mem_newCut_inl_inr (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    (a : {x : S.VertexType // x ≠ S.x}) (c : {y : W // y ≠ w}) :
    s(Sum.inl a, Sum.inr c) ∈ newCut S e ↔
      ∃ hc : H.Adj w c.1,
        a = CubicSplice.matchedLeft S.graph H e c.1 hc ∧
          (⟨c.1, hc⟩ : H.neighborSet w) ≠ e ⟨S.o, S.x_adj_o⟩ := by
  rw [mem_newCut_iff]
  constructor
  · rintro ⟨b, hb, hpair⟩
    have hright : (⟨c.1, c.2⟩ : {y : W // y ≠ w}) = ⟨b.1, b.2.ne'⟩ := by
      simp only [crossEdge, Sym2.eq_iff] at hpair
      rcases hpair with h | h
      · exact Sum.inr.inj h.2
      · cases h.1
    have hcb : c = ⟨b.1, b.2.ne'⟩ := Subtype.ext (congrArg Subtype.val hright)
    subst c
    refine ⟨b.2, ?_, hb⟩
    simp only [crossEdge, Sym2.eq_iff] at hpair
    rcases hpair with h | h
    · exact Sum.inl.inj h.1
    · cases h.2
  · rintro ⟨hc, ha, hne⟩
    refine ⟨⟨c.1, hc⟩, hne, ?_⟩
    simp only [crossEdge, ha]

/-- A prescribed shore for a punctured edge cut. -/
def CutOnShore {V : Type*} (G : SimpleGraph V) (o : V) (s : Set V)
    (C : Finset (Sym2 V)) : Prop :=
  o ∉ s ∧ (C : Set (Sym2 V)) =
    {e | e ∈ G.edgeSet ∧ o ∉ e ∧
      ((∃ a b, e = s(a, b) ∧ a ∈ s ∧ b ∉ s) ∨
        (∃ a b, e = s(a, b) ∧ a ∉ s ∧ b ∈ s))}

lemma newCut_on_right (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) :
    CutOnShore (CubicSplice.splice S.graph H S.x w e) (newOrigin S)
      {z | ∃ b, z = Sum.inr b} (newCut S e) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨b, h⟩
    cases h
  · ext d
    change d ∈ newCut S e ↔ _
    induction d using Sym2.ind with
    | _ a c =>
      cases a with
      | inl a =>
        cases c with
        | inl c =>
          constructor
          · intro hd
            rw [mem_newCut_iff] at hd
            obtain ⟨b, hb, hbc⟩ := hd
            simp [crossEdge] at hbc
          · intro hd
            exact (not_pair_inl_inl_boundary S e a c hd).elim
        | inr c =>
          rw [pair_inl_inr_boundary, mem_newCut_inl_inr]
          constructor
          · rintro ⟨hc, ha, hne⟩
            have hadj : (CubicSplice.splice S.graph H S.x w e).Adj (Sum.inl a) (Sum.inr c) := by
              rw [(adj_inl_inr_iff S e a ⟨c.1, hc⟩)]
              exact ha
            refine ⟨hadj, ?_⟩
            simp only [newOrigin, Sym2.mem_iff]
            rintro (h | h)
            · apply hne
              have horigin : a = ⟨S.o, S.o_ne_x⟩ := (Sum.inl.inj h).symm
              apply e.symm.injective
              apply Subtype.ext
              change (CubicSplice.matchedLeft S.graph H e c.1 hc).1 =
                (CubicSplice.matchedLeft S.graph H e (e ⟨S.o, S.x_adj_o⟩).1
                  (e ⟨S.o, S.x_adj_o⟩).2).1
              rw [← ha, horigin, matchedLeft_selected]
            · cases h
          · rintro ⟨hadj, ho⟩
            have hc : H.Adj w c.1 := by
              rcases hadj with ⟨ha, hac⟩
              rw [hac]
              exact (e ⟨a.1, ha⟩).2
            have ha : a = CubicSplice.matchedLeft S.graph H e c.1 hc :=
              (adj_inl_inr_iff S e a ⟨c.1, hc⟩).mp hadj
            refine ⟨hc, ha, ?_⟩
            intro hselected
            apply ho
            have hml := congrArg
              (fun b : H.neighborSet w => CubicSplice.matchedLeft S.graph H e b.1 b.2)
              hselected
            have horigin : a = ⟨S.o, S.o_ne_x⟩ := by
              rw [ha]
              exact hml.trans (matchedLeft_selected S e)
            simp [newOrigin, horigin]
      | inr a =>
        cases c with
        | inl c =>
          rw [Sym2.eq_swap, pair_inl_inr_boundary, mem_newCut_inl_inr]
          constructor
          · rintro ⟨hc, hmatch, hne⟩
            have hadj : (CubicSplice.splice S.graph H S.x w e).Adj (Sum.inl c) (Sum.inr a) :=
              (adj_inl_inr_iff S e c ⟨a.1, hc⟩).mpr hmatch
            refine ⟨hadj, ?_⟩
            simp only [newOrigin, Sym2.mem_iff]
            rintro (h | h)
            · apply hne
              have horigin : c = ⟨S.o, S.o_ne_x⟩ := (Sum.inl.inj h).symm
              apply e.symm.injective
              apply Subtype.ext
              change (CubicSplice.matchedLeft S.graph H e a.1 hc).1 =
                (CubicSplice.matchedLeft S.graph H e (e ⟨S.o, S.x_adj_o⟩).1
                  (e ⟨S.o, S.x_adj_o⟩).2).1
              rw [← hmatch, horigin, matchedLeft_selected]
            · cases h
          · rintro ⟨hadj, ho⟩
            have hc : H.Adj w a.1 := by
              rcases hadj with ⟨ha, hac⟩
              rw [hac]
              exact (e ⟨c.1, ha⟩).2
            have hmatch : c = CubicSplice.matchedLeft S.graph H e a.1 hc :=
              (adj_inl_inr_iff S e c ⟨a.1, hc⟩).mp hadj
            refine ⟨hc, hmatch, ?_⟩
            intro hselected
            apply ho
            have hml := congrArg
              (fun b : H.neighborSet w => CubicSplice.matchedLeft S.graph H e b.1 b.2)
              hselected
            have horigin : c = ⟨S.o, S.o_ne_x⟩ := by
              rw [hmatch]
              exact hml.trans (matchedLeft_selected S e)
            simp [newOrigin, horigin]
        | inr c =>
          constructor
          · intro hd
            rw [mem_newCut_iff] at hd
            obtain ⟨b, hb, hbc⟩ := hd
            simp [crossEdge] at hbc
          · intro hd
            exact (not_pair_inr_inr_boundary S e a c hd).elim

lemma newCut_spec (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (hH : IsCubic H) :
    IsPuncturedTwoEdgeCut (CubicSplice.splice S.graph H S.x w e) (newOrigin S)
      (newCut S e) := by
  exact ⟨newCut_card S e hH, _, (newCut_on_right S e).1, (newCut_on_right S e).2⟩

/-- The old shore after the splice.  The whole inserted side is included
exactly when the deleted old vertex was in the shore. -/
def liftedShore (S : SpliceState) (w : W) (s : Set S.VertexType) :
    Set (CubicSplice.Vertex S.x w) :=
  {z | (∃ a, z = Sum.inl a ∧ a.1 ∈ s) ∨ (S.x ∈ s ∧ ∃ b, z = Sum.inr b)}

lemma pair_cross_iff {V : Type*} (s : Set V) (a b : V) :
    ((∃ x y, s(a, b) = s(x, y) ∧ x ∈ s ∧ y ∉ s) ∨
      (∃ x y, s(a, b) = s(x, y) ∧ x ∉ s ∧ y ∈ s)) ↔
      ((a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s)) := by
  constructor
  · rintro (⟨x, y, hxy, hx, hy⟩ | ⟨x, y, hxy, hx, hy⟩) <;>
      rcases Sym2.eq_iff.mp hxy with h | h
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨hx, hy⟩
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨hy, hx⟩
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inr ⟨hx, hy⟩
    · rcases h with ⟨rfl, rfl⟩
      exact Or.inl ⟨hy, hx⟩
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact Or.inl ⟨a, b, rfl, ha, hb⟩
    · exact Or.inr ⟨a, b, rfl, ha, hb⟩

lemma replacedVertex_inj_of_ne (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w)
    {a b : S.VertexType} (ha : a ≠ S.x) (hb : b ≠ S.x)
    (h : replacedVertex H S e a = replacedVertex H S e b) : a = b := by
  rw [replacedVertex_of_ne H S e ha, replacedVertex_of_ne H S e hb] at h
  exact congrArg Subtype.val (Sum.inl.inj h)

lemma mem_transportedCut_iff (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) {C : Finset (Sym2 S.VertexType)}
    (hx : Avoids S.x C) {d : Sym2 (CubicSplice.Vertex S.x w)} :
    d ∈ transportedCut H S e C ↔ ∃ a b : {v : S.VertexType // v ≠ S.x},
      s(a.1, b.1) ∈ C ∧ d = s(Sum.inl a, Sum.inl b) := by
  constructor
  · intro hd
    rw [transportedCut, Finset.mem_image] at hd
    obtain ⟨f, hf, rfl⟩ := hd
    induction f using Sym2.ind with
    | _ a b =>
      have ha : a ≠ S.x := by
        intro hax
        subst a
        exact hx _ hf (by simp)
      have hb : b ≠ S.x := by
        intro hbx
        subst b
        exact hx _ hf (by simp)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hf, by
        simp [replacedVertex_of_ne H S e ha, replacedVertex_of_ne H S e hb]⟩
  · rintro ⟨a, b, hab, rfl⟩
    rw [transportedCut, Finset.mem_image]
    refine ⟨s(a.1, b.1), hab, ?_⟩
    simp [replacedVertex_of_ne H S e a.2, replacedVertex_of_ne H S e b.2]

lemma mem_transportedCut_pair (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) {C : Finset (Sym2 S.VertexType)}
    (hx : Avoids S.x C) (a b : {v : S.VertexType // v ≠ S.x}) :
    s(Sum.inl a, Sum.inl b) ∈ transportedCut H S e C ↔ s(a.1, b.1) ∈ C := by
  rw [mem_transportedCut_iff S e hx]
  constructor
  · rintro ⟨c, d, hcd, heq⟩
    simp only [Sym2.eq_iff] at heq
    rcases heq with heq | heq
    · have hac : a = c := Sum.inl.inj heq.1
      have hbd : b = d := Sum.inl.inj heq.2
      simpa [hac, hbd] using hcd
    · have had : a = d := Sum.inl.inj heq.1
      have hbc : b = c := Sum.inl.inj heq.2
      rw [had, hbc, Sym2.eq_swap]
      exact hcd
  · intro hab
    exact ⟨a, b, hab, rfl⟩

lemma transportedCut_card (S : SpliceState)
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) {C : Finset (Sym2 S.VertexType)}
    (hx : Avoids S.x C) : (transportedCut H S e C).card = C.card := by
  rw [transportedCut, Finset.card_image_iff]
  intro d hd f hf hdf
  induction d using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      have ha : a ≠ S.x := by
        intro hax
        subst a
        exact hx _ hd (by simp)
      have hb : b ≠ S.x := by
        intro hbx
        subst b
        exact hx _ hd (by simp)
      have hc : c ≠ S.x := by
        intro hcx
        subst c
        exact hx _ hf (by simp)
      have hd' : d ≠ S.x := by
        intro hdx
        subst d
        exact hx _ hf (by simp)
      simp only [Sym2.map_mk, Sym2.eq_iff] at hdf ⊢
      rcases hdf with hac | had
      · exact Or.inl ⟨replacedVertex_inj_of_ne S e ha hc hac.1,
          replacedVertex_inj_of_ne S e hb hd' hac.2⟩
      · exact Or.inr ⟨replacedVertex_inj_of_ne S e ha hd' had.1,
          replacedVertex_inj_of_ne S e hb hc had.2⟩

@[simp] lemma mem_liftedShore (S : SpliceState) (s : Set S.VertexType)
    (a : {v : S.VertexType // v ≠ S.x}) :
    Sum.inl a ∈ liftedShore S w s ↔ a.1 ∈ s := by
  constructor
  · rintro (⟨b, hb, hbs⟩ | ⟨hx, b, hb⟩)
    · have hab : b = a := (Sum.inl.inj hb).symm
      simpa [hab] using hbs
    · cases hb
  · intro ha
    exact Or.inl ⟨a, rfl, ha⟩

@[simp] lemma mem_liftedShore_inr (S : SpliceState) (s : Set S.VertexType)
    (b : {y : W // y ≠ w}) : Sum.inr b ∈ liftedShore S w s ↔ S.x ∈ s := by
  constructor
  · rintro (⟨a, ha, has⟩ | ⟨hx, c, hc⟩)
    · cases ha
    · exact hx
  · intro hx
    exact Or.inr ⟨hx, b, rfl⟩

lemma newOrigin_mem_pair_iff (S : SpliceState) (w : W)
    (a b : {v : S.VertexType // v ≠ S.x}) :
    newOrigin (w := w) S ∈
        (s(Sum.inl a, Sum.inl b) : Sym2 (CubicSplice.Vertex S.x w)) ↔
      S.o ∈ s(a.1, b.1) := by
  constructor
  · intro h
    simp only [Sym2.mem_iff] at h ⊢
    rcases h with h | h
    · exact Or.inl (congrArg Subtype.val (Sum.inl.inj h))
    · exact Or.inr (congrArg Subtype.val (Sum.inl.inj h))
  · intro h
    simp only [Sym2.mem_iff] at h ⊢
    rcases h with h | h
    · refine Or.inl ?_
      change Sum.inl (⟨S.o, S.o_ne_x⟩ : {v : S.VertexType // v ≠ S.x}) = Sum.inl a
      exact congrArg Sum.inl (Subtype.ext h)
    · refine Or.inr ?_
      change Sum.inl (⟨S.o, S.o_ne_x⟩ : {v : S.VertexType // v ≠ S.x}) = Sum.inl b
      exact congrArg Sum.inl (Subtype.ext h)

/-- The old shore determines the shore of a transported cut. -/
lemma transportedCut_on_liftedShore (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (C : Finset (Sym2 S.VertexType))
    (s : Set S.VertexType) (hs : S.o ∉ s)
    (hC : (C : Set (Sym2 S.VertexType)) =
      {e | e ∈ S.graph.edgeSet ∧ S.o ∉ e ∧
        ((∃ a b, e = s(a, b) ∧ a ∈ s ∧ b ∉ s) ∨
          (∃ a b, e = s(a, b) ∧ a ∉ s ∧ b ∈ s))})
    (hx : Avoids S.x C) :
    CutOnShore (CubicSplice.splice S.graph H S.x w e) (newOrigin S)
      (liftedShore S w s) (transportedCut H S e C) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨a, ha, has⟩ | ⟨hxs, b, hb⟩)
    · have hoa : a = ⟨S.o, S.o_ne_x⟩ := (Sum.inl.inj ha).symm
      exact hs (by simpa [hoa] using has)
    · cases hb
  · ext d
    change d ∈ transportedCut H S e C ↔ _
    induction d using Sym2.ind with
    | _ a b =>
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          rw [mem_transportedCut_pair S e hx]
          change s(a.1, b.1) ∈ (C : Set (Sym2 S.VertexType)) ↔ _
          rw [hC]
          constructor
          · rintro ⟨had, ho, hcross⟩
            refine ⟨had, ?_, (pair_cross_iff (liftedShore S w s)
              (Sum.inl a) (Sum.inl b)).mpr ?_⟩
            · exact (not_congr (newOrigin_mem_pair_iff S w a b)).mpr ho
            · simpa only [mem_liftedShore] using
                (pair_cross_iff s a.1 b.1).mp hcross
          · rintro ⟨had, ho, hcross⟩
            refine ⟨had, ?_, (pair_cross_iff s a.1 b.1).mpr ?_⟩
            · exact (not_congr (newOrigin_mem_pair_iff S w a b)).mp ho
            · simpa only [mem_liftedShore] using
                (pair_cross_iff (liftedShore S w s) (Sum.inl a) (Sum.inl b)).mp hcross
        | inr b =>
          constructor
          · intro hd
            rw [mem_transportedCut_iff S e hx] at hd
            obtain ⟨c, d, hcd, heq⟩ := hd
            simp at heq
          · rintro ⟨had, ho, hcross⟩
            obtain ⟨hax, -⟩ := had
            have hsides := (pair_cross_iff (liftedShore S w s)
              (Sum.inl a) (Sum.inr b)).mp hcross
            simp only [mem_liftedShore, mem_liftedShore_inr] at hsides
            have hold : s(a.1, S.x) ∈ C := by
              change s(a.1, S.x) ∈ (C : Set (Sym2 S.VertexType))
              rw [hC]
              refine ⟨hax.symm, ?_, (pair_cross_iff s a.1 S.x).mpr hsides⟩
              have hao : S.o ≠ a.1 := by
                intro hao
                apply ho
                simp [newOrigin, hao]
              simp [Sym2.mem_iff, hao, S.o_ne_x]
            exact (hx _ hold (by simp)).elim
      | inr a =>
        cases b with
        | inl b =>
          rw [Sym2.eq_swap]
          constructor
          · intro hd
            rw [mem_transportedCut_iff S e hx] at hd
            obtain ⟨c, d, hcd, heq⟩ := hd
            simp at heq
          · rintro ⟨had, ho, hcross⟩
            obtain ⟨hbx, -⟩ := had
            have hsides := (pair_cross_iff (liftedShore S w s)
              (Sum.inl b) (Sum.inr a)).mp hcross
            simp only [mem_liftedShore, mem_liftedShore_inr] at hsides
            have hold : s(b.1, S.x) ∈ C := by
              change s(b.1, S.x) ∈ (C : Set (Sym2 S.VertexType))
              rw [hC]
              refine ⟨hbx.symm, ?_, (pair_cross_iff s b.1 S.x).mpr hsides⟩
              have hbo : S.o ≠ b.1 := by
                intro hbo
                apply ho
                simp [newOrigin, hbo]
              simp [Sym2.mem_iff, hbo, S.o_ne_x]
            exact (hx _ hold (by simp)).elim
        | inr b =>
          constructor
          · intro hd
            rw [mem_transportedCut_iff S e hx] at hd
            obtain ⟨c, d, hcd, heq⟩ := hd
            simp at heq
          · rintro ⟨had, ho, hcross⟩
            have hsides := (pair_cross_iff (liftedShore S w s)
              (Sum.inr a) (Sum.inr b)).mp hcross
            simp only [mem_liftedShore_inr] at hsides
            exact (hsides.elim (fun h => h.2 h.1) (fun h => h.1 h.2)).elim

/-- Punctured two-edge cuts avoiding the deleted vertex are unchanged by the splice. -/
lemma preserve (S : SpliceState) [Fintype W]
    (e : S.graph.neighborSet S.x ≃ H.neighborSet w) (C : Finset (Sym2 S.VertexType))
    (hc : IsPuncturedTwoEdgeCut S.graph S.o C) (hx : Avoids S.x C) :
    IsPuncturedTwoEdgeCut (CubicSplice.splice S.graph H S.x w e) (newOrigin S)
      (transportedCut H S e C) := by
  obtain ⟨hcard, s, hs, hC⟩ := hc
  have hb := transportedCut_on_liftedShore S e C s hs hC hx
  exact ⟨(transportedCut_card S e hx).trans hcard, _, hb.1, hb.2⟩

/-- Construct the local iteration step for finite cubic graphs. -/
def oneStep (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (hS : IsCubic S.graph) (hH : IsCubic H) : OneStep H w S where
  matching := neighborEquiv S hS hH
  newCut := newCut S (neighborEquiv S hS hH)
  newCut_spec := newCut_spec S (neighborEquiv S hS hH) hH
  newCut_avoids_selected := newCut_avoids_selected S (neighborEquiv S hS hH)
  newCut_right := newCut_right S (neighborEquiv S hS hH)
  preserve := preserve S (neighborEquiv S hS hH)

/-- A cut shore which contains the selected terminal and none of the other
neighbours of the fixed origin. -/
def SeparatesSelected (S : SpliceState) (C : Finset (Sym2 S.VertexType)) : Prop :=
  ∃ s : Set S.VertexType, S.x ∈ s ∧
    (∀ z, S.graph.Adj S.o z → z ≠ S.x → z ∉ s) ∧ CutOnShore S.graph S.o s C

lemma newCut_separates (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (hS : IsCubic S.graph) (hH : IsCubic H) :
    SeparatesSelected (AuxiliarySpliceIteration.insert (oneStep (w := w) S hS hH))
      (newCut S (neighborEquiv (w := w) S hS hH)) := by
  refine ⟨{z | ∃ b, z = Sum.inr b}, ?_, ?_, newCut_on_right S (neighborEquiv (w := w) S hS hH)⟩
  · exact ⟨_, rfl⟩
  · intro z had hne hz
    obtain ⟨b, rfl⟩ := hz
    apply hne
    rcases had with ⟨ha, hb⟩
    exact congrArg Sum.inr (Subtype.ext hb)

lemma transportedCut_separates (S : SpliceState) [Fintype S.VertexType] [Fintype W]
    (hS : IsCubic S.graph) (hH : IsCubic H) {C : Finset (Sym2 S.VertexType)}
    (hc : SeparatesSelected S C) (hx : Avoids S.x C) :
    SeparatesSelected (AuxiliarySpliceIteration.insert (oneStep (w := w) S hS hH))
      (transportedCut H S (neighborEquiv (w := w) S hS hH) C) := by
  obtain ⟨s, hxs, hother, hs, hC⟩ := hc
  refine ⟨liftedShore S w s, ?_, ?_,
    transportedCut_on_liftedShore S (neighborEquiv (w := w) S hS hH) C s hs hC hx⟩
  · exact Or.inr ⟨hxs, _, rfl⟩
  · intro z had hne hz
    cases z with
    | inl a =>
      have haold : S.graph.Adj S.o a.1 := had
      have ha : a.1 ∉ s := hother a.1 haold a.2
      exact ha ((mem_liftedShore S s a).mp hz)
    | inr b =>
      apply hne
      rcases had with ⟨ha, hb⟩
      exact congrArg Sum.inr (Subtype.ext hb)

/-- Cubicity expressed independently of a chosen `Fintype` instance. -/
def CubicByNcard {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v, (G.neighborSet v).ncard = 3

lemma isCubic_iff_cubicByNcard {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsCubic G ↔ CubicByNcard G := by
  constructor
  · intro h v
    have hv := h v
    rw [SimpleGraph.neighborFinset_def, ← Set.ncard_eq_toFinset_card'] at hv
    exact hv
  · intro h v
    rw [SimpleGraph.neighborFinset_def, ← Set.ncard_eq_toFinset_card']
    exact h v

/-- The invariants needed by the restricted iteration, all living in `Prop`. -/
structure Good (S : SpliceState) : Prop where
  finite : Finite S.VertexType
  cubic : CubicByNcard S.graph
  cutsValid : S.CutsValid
  cutsDisjoint : S.CutsDisjoint
  cutsSeparate : ∀ C ∈ S.cuts, SeparatesSelected S C

lemma Good.valid {S : SpliceState} (g : Good S) : S.Valid :=
  ⟨g.cutsValid, g.cutsDisjoint⟩

/-- The one-step construction specialized to a `Good` state. -/
def oneStepGood (S : SpliceState) (g : Good S) [Finite W]
    (hH : CubicByNcard H) : OneStep H w S := by
  let _ : Finite S.VertexType := g.finite
  letI : Fintype S.VertexType := Fintype.ofFinite S.VertexType
  letI : Fintype W := Fintype.ofFinite W
  exact oneStep S ((isCubic_iff_cubicByNcard S.graph).mpr g.cubic)
    ((isCubic_iff_cubicByNcard H).mpr hH)

lemma oneStepGood_newCut_separates (S : SpliceState) (g : Good S) [Finite W]
    (hH : CubicByNcard H) :
    SeparatesSelected (AuxiliarySpliceIteration.insert (oneStepGood (w := w) S g hH))
      (oneStepGood (w := w) S g hH).newCut := by
  let _ : Finite S.VertexType := g.finite
  let _ : Fintype S.VertexType := Fintype.ofFinite S.VertexType
  let _ : Fintype W := Fintype.ofFinite W
  exact newCut_separates (w := w) S ((isCubic_iff_cubicByNcard S.graph).mpr g.cubic)
    ((isCubic_iff_cubicByNcard H).mpr hH)

lemma oneStepGood_transportedCut_separates (S : SpliceState) (g : Good S) [Finite W]
    (hH : CubicByNcard H) {C : Finset (Sym2 S.VertexType)}
    (hc : SeparatesSelected S C) (hx : Avoids S.x C) :
    SeparatesSelected (AuxiliarySpliceIteration.insert (oneStepGood (w := w) S g hH))
      (transportedCut H S (oneStepGood (w := w) S g hH).matching C) := by
  let _ : Finite S.VertexType := g.finite
  let _ : Fintype S.VertexType := Fintype.ofFinite S.VertexType
  let _ : Fintype W := Fintype.ofFinite W
  exact transportedCut_separates (w := w) S ((isCubic_iff_cubicByNcard S.graph).mpr g.cubic)
    ((isCubic_iff_cubicByNcard H).mpr hH) hc hx

/-- `Good` is preserved by a single insertion. -/
theorem good_insert (S : SpliceState) (g : Good S) [Finite W]
    (hH : CubicByNcard H) :
    Good (AuxiliarySpliceIteration.insert (oneStepGood (w := w) S g hH)) := by
  have hv := AuxiliarySpliceIteration.insert_valid (oneStepGood (w := w) S g hH) g.valid
  refine ⟨?_, ?_, hv.1, hv.2, ?_⟩
  · change Finite (CubicSplice.Vertex S.x w)
    let _ : Finite S.VertexType := g.finite
    infer_instance
  · change CubicByNcard (CubicSplice.splice S.graph H S.x w
      (oneStepGood (w := w) S g hH).matching)
    let _ : Finite S.VertexType := g.finite
    let _ : Fintype S.VertexType := Fintype.ofFinite S.VertexType
    let _ : Fintype W := Fintype.ofFinite W
    let _ : Fintype (CubicSplice.Vertex S.x w) := inferInstance
    have hS : IsCubic S.graph := (isCubic_iff_cubicByNcard S.graph).mpr g.cubic
    have hh : IsCubic H := (isCubic_iff_cubicByNcard H).mpr hH
    have hc : IsCubic (CubicSplice.splice S.graph H S.x w
        (oneStepGood (w := w) S g hH).matching) :=
      CubicSplice.splice_isCubic S.graph H S.x w (oneStepGood (w := w) S g hH).matching hS hh
    exact (isCubic_iff_cubicByNcard _).mp hc
  · intro C hC
    change C ∈ (oneStepGood (w := w) S g hH).newCut ::
      S.cuts.map (transportedCut H S (oneStepGood (w := w) S g hH).matching) at hC
    rcases List.mem_cons.mp hC with rfl | hC
    · exact oneStepGood_newCut_separates S g hH
    · obtain ⟨C₀, hC₀, rfl⟩ := List.mem_map.mp hC
      exact oneStepGood_transportedCut_separates S g hH
        (g.cutsSeparate C₀ hC₀) (g.cutsValid C₀ hC₀).2

/-- One insertion on the subtype of states satisfying `Good`. -/
def goodInsert (w : W) [Finite W] (hH : CubicByNcard H)
    (S : {S : SpliceState // Good S}) : {S : SpliceState // Good S} :=
  ⟨AuxiliarySpliceIteration.insert (oneStepGood (w := w) S.1 S.2 hH), good_insert (w := w) S.1 S.2 hH⟩

/-- Restricted iteration, defined directly without the vacuous universal-step interface. -/
def goodIterate (w : W) [Finite W] (hH : CubicByNcard H) :
    ℕ → {S : SpliceState // Good S} → {S : SpliceState // Good S}
  | 0, S => S
  | n + 1, S => goodInsert w hH (goodIterate w hH n S)

@[simp] lemma goodIterate_zero (w : W) [Finite W] (hH : CubicByNcard H)
    (S : {S : SpliceState // Good S}) : goodIterate w hH 0 S = S := rfl

@[simp] lemma goodIterate_succ (w : W) [Finite W] (hH : CubicByNcard H) (n : ℕ)
    (S : {S : SpliceState // Good S}) :
    goodIterate w hH (n + 1) S = goodInsert w hH (goodIterate w hH n S) := rfl

lemma goodIterate_cuts_length (w : W) [Finite W] (hH : CubicByNcard H)
    (S : {S : SpliceState // Good S}) : ∀ n : ℕ,
      (goodIterate w hH n S).1.cuts.length = S.1.cuts.length + n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [goodIterate_succ]
    change (AuxiliarySpliceIteration.insert
      (oneStepGood (w := w) (goodIterate w hH n S).1 (goodIterate w hH n S).2 hH)).cuts.length = _
    calc
      _ = ((oneStepGood (w := w) (goodIterate w hH n S).1
          (goodIterate w hH n S).2 hH).newCut ::
          (goodIterate w hH n S).1.cuts.map
            (transportedCut H (goodIterate w hH n S).1
              (oneStepGood (w := w) (goodIterate w hH n S).1
                (goodIterate w hH n S).2 hH).matching)).length :=
        congrArg List.length (AuxiliarySpliceIteration.insert_cuts _)
      _ = S.1.cuts.length + (n + 1) := by
        rw [List.length_cons, List.length_map, ih]
        omega

/-- After `h` restricted steps from an empty history, there are exactly `h`
pairwise disjoint punctured two-edge cuts, valid in the final graph. -/
theorem goodIterate_from_empty (w : W) [Finite W] (hH : CubicByNcard H)
    (S : {S : SpliceState // Good S}) (hempty : S.1.cuts = []) (h : ℕ) :
    (goodIterate w hH h S).1.cuts.length = h ∧
      (∀ C ∈ (goodIterate w hH h S).1.cuts,
        IsPuncturedTwoEdgeCut (goodIterate w hH h S).1.graph
          (goodIterate w hH h S).1.o C) ∧
      (goodIterate w hH h S).1.CutsDisjoint := by
  have hg := (goodIterate w hH h S).2
  refine ⟨?_, fun C hC => (hg.cutsValid C hC).1, hg.cutsDisjoint⟩
  rw [goodIterate_cuts_length, hempty, List.length_nil, Nat.zero_add]

/-- Every recorded cut in the restricted iteration separates the selected
terminal from all other neighbours of the fixed origin. -/
theorem goodIterate_separates (w : W) [Finite W] (hH : CubicByNcard H)
    (S : {S : SpliceState // Good S}) (h : ℕ) :
    ∀ C ∈ (goodIterate w hH h S).1.cuts,
      SeparatesSelected (goodIterate w hH h S).1 C :=
  (goodIterate w hH h S).2.cutsSeparate

end LargeFugacity.SpliceOneStep
