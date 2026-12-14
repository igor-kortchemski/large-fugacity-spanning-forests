module

public import LargeFugacity.CompletionAssembly
import LargeFugacity.CayleyCuts
import LargeFugacity.CayleyGirth
import LargeFugacity.CubicSplice
import LargeFugacity.SimpleNetwork
import LargeFugacity.SpliceCuts
import LargeFugacity.SpliceGirth
import LargeFugacity.SpliceOneStep

set_option autoImplicit false

noncomputable section

namespace LargeFugacity.AuxIteration

open SimpleGraph CompletionAssembly SpliceOneStep
open AuxiliarySpliceIteration (SpliceState)
open scoped Classical Sym2

private structure GraphProperties (g : ℕ) (S : SpliceState) (f : Fintype S.VertexType) : Prop where
  coloring : Nonempty (S.graph.Coloring Bool)
  cuts : @CubicCuts.HasThreeEdgeCuts S.VertexType f S.graph
  girth : (g : ℕ∞) ≤ S.graph.egirth

private theorem goodIterate_graphProperties {W : Type} [Fintype W]
    {H : SimpleGraph W} (w : W) (hH : CubicByNcard H)
    (cH : H.Coloring Bool) (hcH : CubicCuts.HasThreeEdgeCuts H)
    {g : ℕ} (hgH : (g : ℕ∞) ≤ H.egirth)
    (S : {S : SpliceState // Good S})
    (hS : ∀ f, GraphProperties g S.val f) (n : ℕ) :
    ∀ f, GraphProperties g (goodIterate w hH n S).val f := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [goodIterate_succ]
    let T := goodIterate w hH n S
    let _ : Finite T.val.VertexType := T.property.finite
    let _ : Fintype T.val.VertexType := Fintype.ofFinite _
    obtain ⟨⟨cT⟩, hcT, hgT⟩ := ih (inferInstance : Fintype T.val.VertexType)
    let e := (oneStepGood (w := w) T.val T.property hH).matching
    let J := CubicSplice.splice T.val.graph H T.val.x w e
    intro f
    refine ⟨CubicSplice.exists_spliceColoring _ _ _ _ e cT cH, ?_,
      SpliceGirth.le_egirth_splice _ _ e hgT hgH⟩
    change @CubicCuts.HasThreeEdgeCuts _ f J
    have hcJ : CubicCuts.HasThreeEdgeCuts J :=
      SpliceCuts.hasThreeEdgeCuts_splice _ _ _ _ e
        ((isCubic_iff_cubicByNcard _).mpr T.property.cubic)
        ((isCubic_iff_cubicByNcard _).mpr hH) hcT hcH
    exact (Subsingleton.elim (inferInstance : Fintype (CubicSplice.Vertex T.val.x w)) f) ▸ hcJ

private def puncturedEdgeEmbedding {V : Type} (A : SimpleGraph V) (o : V) :
    (A.induce {v | v ≠ o}).edgeSet ↪ Sym2 V :=
  (Function.Embedding.subtype _).trans (Function.Embedding.subtype (fun v => v ≠ o)).sym2Map

private theorem pair_mem_cut {V : Type} {A : SimpleGraph V} {o : V} {s : Set V}
    {C : Finset (Sym2 V)} (hs : CutOnShore A o s C)
    (a b : {v : V // v ≠ o}) :
    s(a.val, b.val) ∈ C ↔ A.Adj a.val b.val ∧ (a.val ∈ s ↔ b.val ∉ s) := by
  calc
    s(a.val, b.val) ∈ C ↔
        A.Adj a.val b.val ∧ ((a.val ∈ s ∧ b.val ∉ s) ∨ (a.val ∉ s ∧ b.val ∈ s)) := by
      change s(a.val, b.val) ∈ (C : Set (Sym2 V)) ↔ _
      rw [hs.2]
      simp only [Set.mem_ofPred_eq, mem_edgeSet, Sym2.mem_iff, a.property.symm, b.property.symm,
        or_self, not_false_eq_true, true_and, pair_cross_iff]
    _ ↔ _ := by tauto

private theorem map_terminalShore_cut {V : Type} [Fintype V] {A : SimpleGraph V}
    {o : V} {x : A.neighborSet o} (S : TerminalShore A o x)
    {C : Finset (Sym2 V)} (hs : CutOnShore A o S.side C) :
    S.cut.map (puncturedEdgeEmbedding A o) = C := by
  let G := A.induce {v | v ≠ o}
  let N := SimpleNetwork.toNetwork G
  let j := puncturedEdgeEmbedding A o
  have hj (e : G.edgeSet) : j e = s((N.src e).val, (N.dst e).val) := by
    change Sym2.map Subtype.val e.val = _
    rw [← SimpleNetwork.edge_toNetwork G e, Sym2.map_mk]
  ext d
  constructor
  · intro hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.mp hd
    have had : G.Adj (N.src e) (N.dst e) :=
      ((SimpleNetwork.link_toNetwork_iff G (e := e)).mp (Or.inl ⟨rfl, rfl⟩)).1
    rw [hj]
    exact (pair_mem_cut hs _ _).mpr ⟨had, (Finset.mem_filter.mp he).2⟩
  · intro hd
    have hd' : d ∈ (C : Set (Sym2 V)) := hd
    rw [hs.2] at hd'
    obtain ⟨had, ho, _⟩ := hd'
    induction d using Sym2.ind with
    | _ a b =>
      have ho' : o ≠ a ∧ o ≠ b := by simpa only [Sym2.mem_iff, not_or] using ho
      let u : {v : V // v ≠ o} := ⟨a, ho'.1.symm⟩
      let v : {v : V // v ≠ o} := ⟨b, ho'.2.symm⟩
      let e := SimpleNetwork.labelOfAdj G (x := u) (y := v) had
      have he : j e = s(a, b) := rfl
      refine Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, he⟩
      have hpair : s((N.src e).val, (N.dst e).val) ∈ C := by rwa [← hj e, he]
      exact ((pair_mem_cut hs (N.src e) (N.dst e)).mp hpair).2

private def cayleyColoring (g : ℕ) : (CayleyGirth.cayleyGraph g).Coloring Bool := by
  let e : ZMod 2 ≃ Bool := Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_bool])
  exact SimpleGraph.Coloring.mk (fun v => e (CayleyGirth.parityColoring g v))
    (fun h => fun he => (CayleyGirth.parityColoring g).valid h (e.injective he))

/-- The Cayley seed and its successive splices give the auxiliary graph of lem:aux. -/
public theorem auxIterationHyp : CompletionAssembly.AuxIterationHyp := by
  intro g hg h _hh
  let A := CayleyGirth.cayleyGraph g
  let o : CayleyGirth.cayleySubgroup g := 1
  let x := CayleyGirth.cayleyGenerator g 0
  have hox : A.Adj o x := CayleyGirth.adj_of_mul_generator (one_mul x)
  let S : SpliceState := ⟨_, A, o, x, hox.ne, hox.symm, []⟩
  have hgpos : 0 < g := by omega
  have hc : CubicCuts.IsCubic A := CayleyCuts.cayleyGraph_isCubic hgpos
  have hc' : CubicByNcard A := (isCubic_iff_cubicByNcard A).mp hc
  have hcuts : CubicCuts.HasThreeEdgeCuts A := CayleyCuts.hasThreeEdgeCuts_cayleyGraph hgpos
  have hgirth : (g : ℕ∞) ≤ A.egirth := (CayleyGirth.lt_cayleyGraph_egirth g).le
  let seed : {S : SpliceState // Good S} :=
    ⟨S, ⟨inferInstanceAs (Finite (CayleyGirth.cayleySubgroup g)), hc',
      by simp [S, SpliceState.CutsValid], List.Pairwise.nil, by simp [S]⟩⟩
  let T := goodIterate o hc' h seed
  let _ : Finite T.val.VertexType := T.property.finite
  let _ : Fintype T.val.VertexType := Fintype.ofFinite _
  obtain ⟨⟨c⟩, hcutT, hgT⟩ :=
    goodIterate_graphProperties o hc' (cayleyColoring g) hcuts hgirth seed
      (fun f => ⟨⟨cayleyColoring g⟩, (Subsingleton.elim _ f) ▸ hcuts, hgirth⟩) h inferInstance
  obtain ⟨hlen, hvalid, hdisjoint⟩ := goodIterate_from_empty o hc' seed rfl h
  let idx (i : Fin h) : Fin T.val.cuts.length := Fin.cast hlen.symm i
  let C (i : Fin h) := T.val.cuts.get (idx i)
  have hmem (i : Fin h) : C i ∈ T.val.cuts := List.get_mem _ _
  have hsep (i : Fin h) := goodIterate_separates o hc' seed h (C i) (hmem i)
  let y : T.val.graph.neighborSet T.val.o := ⟨T.val.x, T.val.x_adj_o.symm⟩
  have hex (i : Fin h) : ∃ U : TerminalShore T.val.graph T.val.o y,
      CutOnShore T.val.graph T.val.o U.side (C i) := by
    obtain ⟨s, hs, hout, hC⟩ := hsep i
    exact ⟨⟨s, hs, fun z hz => hout z.val z.property (fun e => hz (Subtype.ext e))⟩, hC⟩
  choose U hU using hex
  have hmap (i : Fin h) :
      (U i).cut.map (puncturedEdgeEmbedding T.val.graph T.val.o) = C i :=
    map_terminalShore_cut (U i) (hU i)
  refine ⟨_, inferInstance, T.val.graph, c, T.val.o, y, U,
    (isCubic_iff_cubicByNcard _).mpr T.property.cubic, hcutT, hgT, ?_, ?_⟩
  · intro i
    rw [← Finset.card_map (puncturedEdgeEmbedding T.val.graph T.val.o), hmap]
    exact (hvalid (C i) (hmem i)).1
  · intro i j hij
    apply (Finset.disjoint_map (puncturedEdgeEmbedding T.val.graph T.val.o)).mp
    rw [hmap, hmap]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact List.Pairwise.rel_get_of_lt hdisjoint (show idx i < idx j from hlt)
    · exact (List.Pairwise.rel_get_of_lt hdisjoint (show idx j < idx i from hgt)).symm

end LargeFugacity.AuxIteration
