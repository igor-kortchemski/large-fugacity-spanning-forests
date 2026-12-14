module

public import LargeFugacity.CompletionAssembly
import LargeFugacity.LeafBalance
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.LeafCompletion

open ForestCorrelations SimpleGraph CompletionAssembly CompletionRing LeafBalance RatioSectors
open scoped Classical Sym2 ENat

variable {V E W L : Type}

/-- The endpoint graph of a loopless labelled network. -/
private def endpointGraph (G : Network V E) : SimpleGraph V where
  Adj x y := ∃ e, Link G e x y
  symm := ⟨fun _ _ ⟨e, he⟩ => ⟨e, he.symm⟩⟩
  loopless := ⟨fun x ⟨e, he⟩ => by
    rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;> exact G.loopless e (hs.trans hd.symm)⟩

private def DistinctEndpoints (G : Network V E) : Prop :=
  ∀ i j, Link G j (G.src i) (G.dst i) → i = j

private theorem link_iff_edge (G : Network V E) (e : E) (x y : V) :
    Link G e x y ↔ s(G.src e, G.dst e) = s(x, y) := Sym2.eq_iff.symm

private def endpointLabel (G : Network V E) (e : E) : (endpointGraph G).edgeSet :=
  ⟨s(G.src e, G.dst e), ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem endpointLabel_bijective {G : Network V E} (h : DistinctEndpoints G) :
    Function.Bijective (endpointLabel G) := by
  constructor
  · intro i j hij
    exact h i j ((link_iff_edge G j _ _).mpr (congrArg Subtype.val hij).symm)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨i, hi⟩ := he
      exact ⟨i, Subtype.ext ((link_iff_edge G i x y).mp hi)⟩

private def endpointEquiv {G : Network V E} (h : DistinctEndpoints G) :
    E ≃ (endpointGraph G).edgeSet :=
  Equiv.ofBijective (endpointLabel G) (endpointLabel_bijective h)

private theorem endpointEquiv_links {G : Network V E} (h : DistinctEndpoints G)
    (e : E) (x y : V) :
    Link (SimpleNetwork.toNetwork (endpointGraph G)) (endpointEquiv h e) x y ↔
      Link G e x y := by
  rw [SimpleNetwork.link_toNetwork_iff, link_iff_edge]
  change ((∃ i, Link G i x y) ∧ s(G.src e, G.dst e) = s(x, y)) ↔ _
  exact ⟨And.right, fun he => ⟨⟨e, (link_iff_edge G e _ _).mpr he⟩, he⟩⟩

private def endpointEmbedding {G : Network V E} (h : DistinctEndpoints G) :
    UndirectedEmbedding G (SimpleNetwork.toNetwork (endpointGraph G)) where
  vertex := Function.Embedding.refl _
  label := (endpointEquiv h).toEmbedding
  links e := (endpointEquiv_links h e _ _).mpr (Or.inl ⟨rfl, rfl⟩)

private def orientedEmbedding {G : Network V E} {J : Network W L}
    (j : UndirectedEmbedding G J) :
    NetworkEmbedding (orientLabels G (fun e => J.src (j.label e) = j.vertex (G.dst e))) J where
  vertex := j.vertex
  label := j.label
  source e := by
    rcases j.links e with ⟨hs, _⟩ | ⟨hs, _⟩
    · have hne : J.src (j.label e) ≠ j.vertex (G.dst e) :=
        fun he => G.loopless e (j.vertex.injective (hs.symm.trans he))
      simpa only [orientLabels, ite_eq_right hne] using hs
    · simpa only [orientLabels, ite_eq_left hs] using hs
  target e := by
    rcases j.links e with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have hne : J.src (j.label e) ≠ j.vertex (G.dst e) :=
        fun he => G.loopless e (j.vertex.injective (hs.symm.trans he))
      simpa only [orientLabels, ite_eq_right hne] using hd
    · simpa only [orientLabels, ite_eq_left hs] using hd

private theorem forest_map_iff {G : Network V E} {J : Network W L}
    (j : UndirectedEmbedding G J) (S : Finset E) :
    IsForest J (S.map j.label) ↔ IsForest G S :=
  ((orientedEmbedding j).isForest_map_iff S).trans (isForest_orientLabels G _ S)

private theorem circuit_map_iff {G : Network V E} {J : Network W L}
    (j : UndirectedEmbedding G J) (S : Finset E) :
    Circuit J (S.map j.label) ↔ Circuit G S := by
  constructor
  · intro h
    refine ⟨fun hs => h.1 ((forest_map_iff j S).mpr hs), ?_⟩
    intro T hT
    exact (forest_map_iff j T).mp (h.2 _ (Finset.map_ssubset_map.mpr hT))
  · intro h
    refine ⟨fun hs => h.1 ((forest_map_iff j S).mp hs), ?_⟩
    intro T hT
    obtain ⟨R, _, rfl⟩ := Finset.subset_map_iff.mp hT.le
    exact (forest_map_iff j R).mpr (h.2 _ (Finset.map_ssubset_map.mp hT))

private theorem mass_of_label_surjective [Fintype E] [Fintype L]
    {G : Network V E} {J : Network W L} (j : UndirectedEmbedding G J)
    (hj : Function.Surjective j.label) (w : L → ℝ) (P : Finset L → Prop) :
    mass J w P = mass G (fun e => w (j.label e)) (fun F => P (F.map j.label)) := by
  have hfull : Finset.univ.map j.label = Finset.univ := by
    ext l
    simp [hj l]
  rw [← massOn_univ J, ← hfull, ← massOn_univ G]
  unfold massOn
  symm
  apply Finset.sum_bij (fun F _ => F.map j.label)
  · intro F hF
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hF))
  · intro F _ F' _ h
    exact Finset.map_injective _ h
  · intro F hF
    obtain ⟨F', hF', he⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hF)
    exact ⟨F', Finset.mem_powerset.mpr hF', he.symm⟩
  · intro F _
    rw [forest_map_iff j F, Finset.prod_map]

private theorem strippedWeights_map (j : E ↪ L) (t : ℝ) (e f : E) :
    (fun i => strippedWeights (fun _ => t) (j e) (j f) (j i)) =
      strippedWeights (fun _ => t) e f := by
  funext i
  simp only [strippedWeights, Function.update_apply, j.injective.eq_iff]

private theorem sectors_of_label_surjective [Fintype E] [Fintype L]
    {G : Network V E} {J : Network W L} (j : UndirectedEmbedding G J)
    (hj : Function.Surjective j.label) (t : ℝ) (e f : E) :
    sectorA J (fun _ => t) (j.label e) (j.label f) = sectorA G (fun _ => t) e f ∧
    sectorB J (fun _ => t) (j.label e) (j.label f) = sectorB G (fun _ => t) e f ∧
    sectorC J (fun _ => t) (j.label e) (j.label f) = sectorC G (fun _ => t) e f ∧
    sectorD J (fun _ => t) (j.label e) (j.label f) = sectorD G (fun _ => t) e f := by
  simp only [sectorA, sectorB, sectorC, sectorD, mass_of_label_surjective j hj,
    strippedWeights_map, Finset.mem_map', and_self]

private theorem incident_iff_link (G : Network V E) (i : E) (x : V) :
    Incident G i x ↔ ∃ y, Link G i x y := by
  constructor
  · rintro (hs | hd)
    · exact ⟨_, Or.inl ⟨hs, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨rfl, hd⟩⟩
  · rintro ⟨y, (⟨hs, _⟩ | ⟨_, hd⟩)⟩
    · exact Or.inl hs
    · exact Or.inr hd

private theorem endpoint_degree [Fintype V] [Fintype E] {G : Network V E}
    (h : DistinctEndpoints G) (x : V) :
    (endpointGraph G).degree x = LargeFugacity.degree G x := by
  rw [← SimpleNetwork.degree_toNetwork]
  unfold LargeFugacity.degree
  let j := endpointEquiv h
  have heq : (Finset.univ.filter fun i => Incident G i x).map j.toEmbedding =
      Finset.univ.filter fun i => Incident (SimpleNetwork.toNetwork (endpointGraph G)) i x := by
    ext i
    obtain ⟨i, rfl⟩ := j.surjective i
    change j.toEmbedding i ∈ _ ↔ _
    simp only [Finset.mem_map', Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [incident_iff_link]
    exact exists_congr fun y => (endpointEquiv_links h i x y).symm
  rw [← heq, Finset.card_map]

private def endpoint_coloring {G : Network V E} (c : V → Bool)
    (hc : ∀ i, c (G.src i) ≠ c (G.dst i)) : (endpointGraph G).Coloring Bool :=
  Coloring.mk c (by
    rintro x y ⟨i, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact hc i
    · exact (hc i).symm)

private theorem endpoint_connected [Fintype E] {G : Network V E}
    (h : ∀ x y, Conn G Finset.univ x y) [Nonempty V] :
    (endpointGraph G).Connected := by
  refine { preconnected := ?_, nonempty := inferInstance }
  intro x y
  induction h x y with
  | rel x y hxy =>
      obtain ⟨i, _, hi⟩ := hxy
      exact Adj.reachable (G := endpointGraph G) ⟨i, hi⟩
  | refl x => exact Reachable.refl x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

private theorem endpoint_girth [Fintype E] {G : Network V E}
    (h : DistinctEndpoints G) {g : ℕ} (hg : ∀ S, Circuit G S → g ≤ S.card) :
    (g : ℕ∞) ≤ (endpointGraph G).egirth := by
  apply (SimpleNetwork.circuits_iff_le_egirth _ g).mp
  intro S hS
  let j := endpointEmbedding h
  obtain ⟨T, rfl⟩ := (Equiv.finsetCongr (endpointEquiv h)).surjective S
  change Circuit (SimpleNetwork.toNetwork (endpointGraph G)) (T.map j.label) at hS
  simpa only [Equiv.finsetCongr_apply, Finset.card_map] using
    hg T ((circuit_map_iff j T).mp hS)

private theorem endpoint_cycle_condition [Fintype V] [Fintype E]
    {G : Network V E} {g : ℕ} (hG : Core G g) :
    HasThreeDegreeTwoOnCycles (endpointGraph G) := by
  intro n hn f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let p := (cycleGraph.cycle m).map f.toHom
  have hp : p.IsCycle := cycleGraph.isCycle_cycle.map f.injective
  let S := (SimpleNetwork.LabelledWalk.ofSimpleGraphWalk p).edges.toFinset
  have hS : Circuit (SimpleNetwork.toNetwork (endpointGraph G)) S := by
    apply (SimpleNetwork.LabelledCycle.circuit_iff_exists_cycle _ _).mpr
    exact ⟨_, p, hp, fun e => by simp [S, SimpleNetwork.LabelledWalk.mem_edges_ofSimpleGraphWalk]⟩
  let j := endpointEmbedding hG.1.1
  obtain ⟨T, hT⟩ := (Equiv.finsetCongr (endpointEquiv hG.1.1)).surjective S
  change T.map j.label = S at hT
  have hcount := hG.2.2.2.2 T ((circuit_map_iff j T).mp (hT ▸ hS))
  refine hcount.trans ?_
  let D := Finset.univ.filter fun i => (endpointGraph G).degree (f i) = 2
  suffices hh : (Finset.univ.filter fun x => LargeFugacity.degree G x = 2 ∧
      ∃ i ∈ T, Incident G i x) ⊆ D.image f by
    exact (Finset.card_le_card hh).trans Finset.card_image_le
  intro x hx
  obtain ⟨hd, i, hi, hix⟩ := (Finset.mem_filter.mp hx).2
  have his : j.label i ∈ S := hT ▸ Finset.mem_map_of_mem j.label hi
  have he : (j.label i).1 ∈ p.edges := by
    simpa [S, SimpleNetwork.LabelledWalk.mem_edges_ofSimpleGraphWalk] using his
  have hxedge : x ∈ (j.label i).1 := by
    change x ∈ s(G.src i, G.dst i)
    simpa [Incident, Sym2.mem_iff, eq_comm] using hix
  have hxp := p.mem_support_of_mem_edges he hxedge
  rw [Walk.support_map, List.mem_map] at hxp
  obtain ⟨z, _, rfl⟩ := hxp
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (endpoint_degree hG.1.1 (f z)).trans hd⟩, rfl⟩

private theorem egirth_attachLeaf {H : SimpleGraph V} (v : V) {g : ℕ}
    (hg : (g : ℕ∞) ≤ H.egirth) : (g : ℕ∞) ≤ (attachLeaf H v).egirth := by
  rw [SimpleGraph.le_egirth] at hg ⊢
  intro x p hp
  have hnone : none ∉ p.support := by
    intro hn
    let q := p.rotate none hn
    have hq : q.IsCycle := hp.rotate hn
    have old (y : Option V) (hy : (attachLeaf H v).Adj none y) : y = some v := by
      cases y with
      | none => exact ((attachLeaf H v).loopless.irrefl _ hy).elim
      | some a => exact congrArg some (attachLeaf_adj_none_some.mp hy).symm
    exact hq.snd_ne_penultimate
      ((old _ (q.adj_snd hq.not_nil)).trans (old _ (q.adj_penultimate hq.not_nil).symm).symm)
  let U : Set (Option V) := {y | y.isSome}
  have hw (y) (hy : y ∈ p.support) : y ∈ U := by
    cases y with
    | none => exact (hnone hy).elim
    | some a => rfl
  let q := p.induce U hw
  let j : (attachLeaf H v).induce U →g H :=
    ⟨fun y => y.val.get y.property, by
      rintro ⟨(_ | a), ha⟩ ⟨(_ | b), hb⟩ hab
      · cases ha
      · cases ha
      · cases hb
      · exact hab⟩
  have hpq : q.IsCycle := Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce U).toHom)
    (by
      dsimp only [q]
      rw [Walk.map_induce]
      exact hp)
  have hj : Function.Injective j := by
    rintro ⟨(_ | a), ha⟩ ⟨(_ | b), hb⟩ h
    · cases ha
    · cases ha
    · cases hb
    · exact Subtype.ext (congrArg some h)
  have hl : q.length = p.length := by
    rw [← Walk.length_map (SimpleGraph.Embedding.induce U).toHom q]
    dsimp only [q]
    rw [Walk.map_induce]
    rfl
  have hlen := hg _ (q.map j) (hpq.map hj)
  rwa [Walk.length_map, hl] at hlen

private theorem endpointGraph_leafNetwork (G : Network V E) (v : V) :
    endpointGraph (leafNetwork G v) = attachLeaf (endpointGraph G) v := by
  ext x y
  cases x <;> cases y <;>
    simp [endpointGraph, attachLeaf, leafNetwork, Link, Sum.exists, eq_comm]

private theorem distinctEndpoints_leafNetwork {G : Network V E}
    (h : DistinctEndpoints G) (v : V) : DistinctEndpoints (leafNetwork G v) := by
  rintro (i | _) (j | _) hij
  · exact congrArg Sum.inl (h i j (by simpa [Link, leafNetwork] using hij))
  · simp [Link, leafNetwork] at hij
  · simp [Link, leafNetwork] at hij
  · rfl

private theorem card_freeStub (H : SimpleGraph V) [Fintype V] (c : H.Coloring Bool) :
    Fintype.card (FreeStub H) = colourStubCount H c true + colourStubCount H c false := by
  simpa [colourStubCount, colourStubs, Bool.not_eq_true] using
    (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (FreeStub H)))
      (p := fun p => c (stubVertex p) = true)).symm

private theorem degree_two_le_freeStub [Fintype V] (H : SimpleGraph V) :
    (Finset.univ.filter fun x => H.degree x = 2).card ≤ Fintype.card (FreeStub H) := by
  let D := Finset.univ.filter fun x => H.degree x = 2
  let j : D ↪ FreeStub H :=
    ⟨fun x => ⟨x.val, ⟨0, by
      have hd := (Finset.mem_filter.mp x.property).2
      simp [missingPlaces, hd]⟩⟩,
      fun _ _ h => Subtype.ext (congrArg (stubVertex (G := H)) h)⟩
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective j j.injective

private theorem balanced_ports (H : SimpleGraph V) [Fintype V] (c : H.Coloring Bool)
    (hbal : colourStubCount H c true = colourStubCount H c false)
    (hfour : 4 ≤ Fintype.card (FreeStub H)) :
    ∃ (b : ℕ) (_ : PortCycle H c b), 4 ≤ b ∧ Even b := by
  let k := colourStubCount H c true
  have ht : Fintype.card {p : FreeStub H // c (stubVertex p) = true} = k :=
    Fintype.card_subtype _
  have hf : Fintype.card {p : FreeStub H // ¬c (stubVertex p) = true} = k := by
    calc
      _ = (colourStubs H c false).card := by
        rw [Fintype.card_subtype]
        congr 1
      _ = k := hbal.symm
  have hb : Fintype.card (FreeStub H) = k * 2 := by
    have hc := card_freeStub H c
    change Fintype.card (FreeStub H) = k + colourStubCount H c false at hc
    change k = _ at hbal
    omega
  let e₀ : Fin k ≃ {p : FreeStub H // c (stubVertex p) = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, ht])
  let e₁ : Fin k ≃ {p : FreeStub H // ¬c (stubVertex p) = true} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, hf])
  exact ⟨k * 2, alternatingPortCycle H e₀ e₁, hb ▸ hfour, ⟨k, by omega⟩⟩

private def flipColor {H : SimpleGraph V} (c : H.Coloring Bool) : H.Coloring Bool :=
  Coloring.mk (fun x => !c x) (fun h hn => c.valid h (by simpa using congrArg Bool.not hn))

private theorem exists_larger_true {H : SimpleGraph V} [Fintype V] (c : H.Coloring Bool) :
    ∃ (c' : H.Coloring Bool) (d : ℕ),
      (colourClass c' true).card = (colourClass c' false).card + d := by
  by_cases h : (colourClass c false).card ≤ (colourClass c true).card
  · exact ⟨c, (colourClass c true).card - (colourClass c false).card, by omega⟩
  · refine ⟨flipColor c, (colourClass c false).card - (colourClass c true).card, ?_⟩
    have ht : colourClass (flipColor c) true = colourClass c false := by
      ext x
      change x ∈ colourClass (fun y => !c y) _ ↔ _
      simp [colourClass]
    have hf : colourClass (flipColor c) false = colourClass c true := by
      ext x
      change x ∈ colourClass (fun y => !c y) _ ↔ _
      simp [colourClass]
    rw [ht, hf]
    omega

/-- Invariants accompanying one execution of the balancing construction. -/
private structure BalancedExtension (M : LeafState) (g d : ℕ) where
  state : LeafState
  scaling : LeafScaling M state d
  sources : ∀ i, state.network.src (scaling.label i) = scaling.vertex (M.network.src i)
  targets : ∀ i, state.network.dst (scaling.label i) = scaling.vertex (M.network.dst i)
  graph_eq : state.graph = endpointGraph state.network
  simple_labels : DistinctEndpoints state.network
  uniform : ∀ i, state.weights i = state.leafWeight
  balanced : state.trueStubs = state.falseStubs
  stubs : state.trueStubs + state.falseStubs = M.trueStubs + M.falseStubs + d
  connected : state.graph.Connected
  subcubic : state.DegreeBound
  deficit : state.Deficit
  girth : (g : ℕ∞) ≤ state.graph.egirth

/-- The sealed balancing induction with the label, girth, and stub-count invariants. -/
private theorem balancedExtension (M : LeafState) (g d : ℕ)
    (hstubs : M.trueStubs = M.falseStubs + 3 * d)
    (hgraph : M.graph = endpointGraph M.network)
    (hsimple : DistinctEndpoints M.network)
    (huniform : ∀ i, M.weights i = M.leafWeight)
    (hconn : M.graph.Connected) (hdeg : M.DegreeBound) (hdef : M.Deficit)
    (hg : (g : ℕ∞) ≤ M.graph.egirth) :
    Nonempty (BalancedExtension M g d) := by
  induction d generalizing M with
  | zero =>
    exact ⟨{
      state := M
      scaling := LeafScaling.refl M
      sources _ := rfl
      targets _ := rfl
      graph_eq := hgraph
      simple_labels := hsimple
      uniform := huniform
      balanced := by omega
      stubs := (Nat.add_zero _).symm
      connected := hconn
      subcubic := hdeg
      deficit := hdef
      girth := hg }⟩
  | succ d ih =>
    let := M.vertexFintype
    have hpos : 0 < M.trueStubs := by omega
    obtain ⟨p, hp⟩ : (colourStubs M.graph M.coloring true).Nonempty :=
      Finset.card_pos.mp hpos
    let v := stubVertex p
    have hcv : M.coloring v = true := (Finset.mem_filter.mp hp).2
    have hv : M.FreeVertex v := by
      change M.graph.degree v < 3
      have hpv : 0 < missingPlaces M.graph v := Nat.zero_lt_of_lt p.2.isLt
      unfold missingPlaces at hpv
      omega
    have ht := M.step_trueStubs v hdeg hv hcv
    have hf := M.step_falseStubs v hdeg hv hcv
    have hnext : (M.step v).trueStubs = (M.step v).falseStubs + 3 * d := by omega
    have hgraph' : (M.step v).graph = endpointGraph (M.step v).network := by
      change attachLeaf M.graph v = endpointGraph (leafNetwork M.network v)
      rw [hgraph, endpointGraph_leafNetwork]
    have huniform' (i : (M.step v).Label) : (M.step v).weights i = (M.step v).leafWeight := by
      cases i with
      | inl i => exact huniform i
      | inr i => rfl
    obtain ⟨r⟩ := ih (M.step v) hnext hgraph' (distinctEndpoints_leafNetwork hsimple v)
      huniform' (connected_attachLeaf v hconn) (degree_attachLeaf_le_three v hdeg hv)
      (three_le_cut_add_missing_attachLeaf v hdeg hv hdef) (egirth_attachLeaf v hg)
    have hsum := r.stubs
    let s := (LeafScaling.step M v).trans r.scaling
    let scaling : LeafScaling M r.state (d + 1) :=
      { s with
        sectorA_eq := by simpa only [Nat.one_add] using s.sectorA_eq
        sectorB_eq := by simpa only [Nat.one_add] using s.sectorB_eq
        sectorC_eq := by simpa only [Nat.one_add] using s.sectorC_eq
        sectorD_eq := by simpa only [Nat.one_add] using s.sectorD_eq }
    exact ⟨{
      state := r.state
      scaling := scaling
      sources := by
        intro i
        exact r.sources (Sum.inl i)
      targets := by
        intro i
        exact r.targets (Sum.inl i)
      graph_eq := r.graph_eq
      simple_labels := r.simple_labels
      uniform := r.uniform
      balanced := r.balanced
      stubs := by omega
      connected := r.connected
      subcubic := r.subcubic
      deficit := r.deficit
      girth := r.girth }⟩

private theorem graphLabelEquiv {G : Network V E} (H : SimpleGraph V)
    (hgraph : H = endpointGraph G) (hs : DistinctEndpoints G) :
    ∃ l : E ≃ H.edgeSet, ∀ e x y, Link (SimpleNetwork.toNetwork H) (l e) x y ↔ Link G e x y := by
  subst H
  exact ⟨endpointEquiv hs, endpointEquiv_links hs⟩

/-- The balancing step of `lem:complete`, including the common sector factor. -/
theorem leafBalanceHyp : CompletionAssembly.LeafBalanceHyp := by
  intro V E _ _ G g t hG ht e f _
  let H := endpointGraph G
  let : Nonempty V := ⟨G.src e⟩
  obtain ⟨c, hc⟩ := hG.1.2.1
  obtain ⟨c', d, hd⟩ := exists_larger_true (endpoint_coloring c hc)
  let M : LeafState :=
    { Vertex := V
      Label := E
      graph := H
      coloring := c'
      network := G
      weights := fun _ => t
      left := e
      right := f
      leafWeight := t }
  have hdeg (x : V) : H.degree x ≤ 3 := (endpoint_degree hG.1.1 x).trans_le (hG.2.2.1 x)
  have hdef : M.Deficit :=
    fun s hs => three_le_cut_add_missing H s hs hdeg (endpoint_cycle_condition hG)
  have hfour : 4 ≤ Fintype.card (FreeStub H) := by
    apply le_trans _ (degree_two_le_freeStub H)
    simpa only [H, endpoint_degree hG.1.1] using hG.2.2.2.1
  obtain ⟨r⟩ := balancedExtension M g d
    (colourStubCount_eq_add_three_mul c' hdeg d hd) rfl hG.1.1 (fun _ => rfl)
    (endpoint_connected hG.2.1) hdeg hdef (endpoint_girth hG.1.1 hG.1.2.2)
  let N := r.state
  let := N.vertexFintype
  let := N.labelFintype
  have hcounts : N.trueStubs + N.falseStubs = M.trueStubs + M.falseStubs + d := r.stubs
  rw [card_freeStub H c'] at hfour
  change 4 ≤ M.trueStubs + M.falseStubs at hfour
  have hfour' : 4 ≤ Fintype.card (FreeStub N.graph) := by
    rw [card_freeStub N.graph N.coloring]
    change 4 ≤ N.trueStubs + N.falseStubs
    omega
  obtain ⟨b, P, hb, heven⟩ := balanced_ports N.graph N.coloring r.balanced hfour'
  obtain ⟨l, hl⟩ := graphLabelEquiv N.graph r.graph_eq r.simple_labels
  let J := SimpleNetwork.toNetwork N.graph
  let jN : UndirectedEmbedding N.network J :=
    { vertex := Function.Embedding.refl _
      label := l.toEmbedding
      links := fun i => (hl i _ _).mpr (Or.inl ⟨rfl, rfl⟩) }
  let s := r.scaling
  let j : UndirectedEmbedding G J :=
    { vertex := ⟨s.vertex, s.vertex_injective⟩
      label := (⟨s.label, s.label_injective⟩ : E ↪ N.Label).trans l.toEmbedding
      links := fun i => (hl (s.label i) _ _).mpr (Or.inl ⟨r.sources i, r.targets i⟩) }
  have hw : N.weights = fun _ => t :=
    funext fun i => (r.uniform i).trans s.leafWeight_eq
  have hmarks₁ : j.label e = jN.label N.left := congrArg l s.map_left
  have hmarks₂ : j.label f = jN.label N.right := congrArg l s.map_right
  obtain ⟨hA, hB, hC, hD⟩ := sectors_of_label_surjective jN l.surjective t N.left N.right
  refine ⟨N.Vertex, N.vertexFintype, N.graph, N.coloring, b, P, j, hb, heven,
    r.connected, r.subcubic, r.deficit, r.girth, (1 + t) ^ d, pow_pos (by linarith) d, ?_⟩
  rw [hmarks₁, hmarks₂, hA, hB, hC, hD, ← hw]
  exact ⟨s.sectorA_eq, s.sectorB_eq, s.sectorC_eq, s.sectorD_eq⟩

end LargeFugacity.LeafCompletion
