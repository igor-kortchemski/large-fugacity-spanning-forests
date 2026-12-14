module

public import LargeFugacity.BlockDelete
public import LargeFugacity.BlockDistanceBase
public import LargeFugacity.BlockSubnetwork
public import LargeFugacity.FirstVoltage
import Mathlib.Tactic

/-!
# Assembly of the order bound from the singleton response formula

The only unproved input is the response formula for singleton charge families.
All graph arguments below are unconditional.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace LargeFugacity.OrderAssembly

open ForestCorrelations Filter Asymptotics
open scoped Classical

/-- The response formula at singleton charge families, universally quantified
over all finite positive networks with two distinct marked labels. -/
def SingletonResponse : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (e f : E),
    (∀ x y, Conn G Finset.univ x y) → (∀ i, 0 < w i) → e ≠ f →
    ∀ r, G.dst f ∉ ChargeRecursion.A G w (G.src f) e r →
      Polynomial.X ^ (r + 1) ∣ ForestReflection.rayleighNumerator G w e f -
        Polynomial.C ((ForestGrade.normalizedForestPolynomial G w).coeff 0 ^ 2 *
          ChargeRecursion.voltageSquareSum G w (G.src f) e (G.dst f) r) * Polynomial.X ^ r

open Circuit Blocks BlockArcs BlockEquivalence BlockFactorization

variable {V E : Type} {G : Network V E}

private theorem walk_support_pred {x y : V} (p : Circuit.LabelledWalk G x y)
    {P : V → Prop} (hx : P x)
    (h : ∀ i ∈ p.edges, P (G.src i) ∧ P (G.dst i)) :
    ∀ z ∈ p.support, P z := by
  induction p with
  | nil x => simpa
  | @cons x y z i hi tail ih =>
      have hends := h i (by simp)
      have hy : P y := by
        rcases hi with ⟨_, hy⟩ | ⟨hy, _⟩
        · exact hy ▸ hends.2
        · exact hy ▸ hends.1
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hx
      · exact ih hy (fun j hj => h j (List.mem_cons_of_mem _ hj)) a ha

private theorem start_ne_end_of_mem_edges {a b : V} {p : Circuit.LabelledWalk G a b}
    (hp : p.support.Nodup) {e : E} (he : e ∈ p.edges) : a ≠ b := by
  intro hab
  cases p with
  | nil => simp at he
  | cons i hi tail =>
      exact (List.nodup_cons.mp hp).1 (hab ▸ tail.end_mem_support)

private theorem not_mem_dropLast_support {a b : V} (p : Circuit.LabelledWalk G a b)
    (hp : p.support.Nodup) : b ∉ p.support.dropLast := by
  have hs : p.support.dropLast ++ [b] = p.support := by
    simpa only [BlockArcs.LabelledWalk.getLast_support p] using
      (List.dropLast_append_getLast (l := p.support) (by cases p <;> simp))
  have h := List.nodup_append'.mp (hs.symm ▸ hp)
  intro hb
  exact (List.disjoint_left.mp h.2.2) hb (by simp)

private theorem link_of_only_endpoints {a b : V} {i : E}
    (hs : G.src i = a ∨ G.src i = b) (hd : G.dst i = a ∨ G.dst i = b) :
    Link G i a b := by
  rcases hs with hs | hs <;> rcases hd with hd | hd
  · exact (G.loopless i (hs.trans hd.symm)).elim
  · exact Or.inl ⟨hs, hd⟩
  · exact Or.inr ⟨hs, hd⟩
  · exact (G.loopless i (hs.trans hd.symm)).elim

private theorem one_edge_walk_of_link {a b : V} {p : Circuit.LabelledWalk G a b}
    (hp : p.support.Nodup) {i : E} (hi : Link G i a b) (hip : i ∈ p.edges) :
    p.edges = [i] := by
  let q : Circuit.LabelledWalk G a b := .cons i hi (.nil b)
  have hab : a ≠ b := start_ne_end_of_mem_edges hp hip
  have hq : q.support.Nodup := by simp [q, hab]
  have heq : q = p := Circuit.walk_eq_of_support_nodup_of_edges_subset G p hp q hq (by
    intro j hj
    have hji : j = i := by simpa [q] using hj
    simpa [hji] using hip)
  rw [← heq]
  rfl

/-- Close an excursion over a cycle.  This explicit construction also retains
both prescribed labels, which is what transfers excursions into a block. -/
private theorem close_excursion {a b : V} {S T : Finset E}
    (p : Circuit.LabelledPath G S a b) (q : Circuit.LabelledPath G T b a)
    (C : List V) (hpC : ∀ t ∈ p.walk.support, t ∈ C → t = a ∨ t = b)
    (hqC : ∀ t ∈ q.walk.support, t ∈ C)
    {e f : E} (he : e ∈ q.walk.edges) (hf : f ∈ p.walk.edges) (hfT : f ∉ T) :
    SameBlock G e f := by
  have hlabels : List.Disjoint p.walk.edges q.walk.edges := by
    apply List.disjoint_left.mpr
    intro i hiP hiQ
    obtain ⟨hsP, hdP⟩ := Circuit.LabelledWalk.mem_support_of_mem_edges hiP
    obtain ⟨hsQ, hdQ⟩ := Circuit.LabelledWalk.mem_support_of_mem_edges hiQ
    have hi := link_of_only_endpoints (G := G)
      (hpC _ hsP (hqC _ hsQ)) (hpC _ hdP (hqC _ hdQ))
    have hs := one_edge_walk_of_link p.vertices_nodup hi hiP
    have hfi : f = i := by simpa [hs] using hf
    exact hfT (hfi.symm ▸ q.labels_subset i hiQ)
  obtain ⟨p, hp, hn, _⟩ := p
  cases p with
  | nil => simp at hf
  | @cons _ w _ i hi p =>
      have hp' : p.support.Nodup := (List.nodup_cons.mp hp).2
      have hna : a ∉ p.support := (List.nodup_cons.mp hp).1
      have hnb := not_mem_dropLast_support p hp'
      have hv : List.Disjoint p.support.dropLast q.walk.support := by
        apply List.disjoint_left.mpr
        intro t htP htQ
        have htP' := (List.dropLast_sublist _).subset htP
        rcases hpC t (List.mem_cons_of_mem _ htP') (hqC t htQ) with ha | hb
        · exact hna (ha ▸ htP')
        · exact hnb (hb ▸ htP)
      have hd : (i :: (p.edges ++ q.walk.edges)).Nodup := by
        rw [← List.cons_append, List.nodup_append']
        exact ⟨hn, q.labels_nodup, hlabels⟩
      let c := cycleOfCons i hi p q.walk hp' q.vertices_nodup hv hd
      refine Or.inr ⟨_, c, mem_cycleOfCons_right _ _ _ _ _ _ _ (Or.inr (Or.inr he)),
        mem_cycleOfCons_right _ _ _ _ _ _ _ ?_⟩
      exact (List.mem_cons.mp hf).imp_right Or.inl

/-- A label on a path between two vertices of a simple cycle is in the cycle's
block.  In particular, shortest endpoint paths cannot leave the marked block. -/
private theorem sameBlock_of_mem_path_between_cycle_vertices {S T : Finset E}
    (c : Circuit.SimpleCycle G S) {x y : V} (p : Circuit.LabelledPath G T x y)
    {e g : E} (he : e ∈ c.labelFinset) (hg : g ∈ p.walk.edges)
    (hx : x ∈ c.path.walk.support)
    (hy : y ∈ c.path.walk.support) : SameBlock G e g := by
  by_cases hgC : g ∈ c.labelFinset
  · exact Or.inr ⟨S, c, he, hgC⟩
  obtain ⟨a, b, q, hq, ha, hb, _, hqC⟩ :=
    Blocks.LabelledWalk.exists_excursion_path p c.path.walk.support hx hy hg
  have hab : a ≠ b := start_ne_end_of_mem_edges q.vertices_nodup hq
  obtain ⟨r, hr⟩ := exists_arc_on_cycle c hb ha hab.symm he
  exact close_excursion q r c.path.walk.support hqC
    (walk_support_pred r.walk hb (fun i hi => endpoints_mem_support_of_mem_cycle c
      (r.labels_subset i hi))) hr hq hgC

private theorem exists_endpointDist_of_commonCycle [Fintype V] [Fintype E]
    (G : Network V E) {e f : E} (hef : e ≠ f) (hc : CommonCycle G e f) :
    ∃ d, EndpointDist G e f d := by
  obtain ⟨S, hS, he, hf⟩ := hc
  obtain ⟨c, hcS⟩ := (Circuit.circuit_iff_simpleCycle G).mp hS
  have he' : e ∈ c.labelFinset := by rw [hcS]; exact he
  have hf' : f ∈ c.labelFinset := by rw [hcS]; exact hf
  obtain ⟨T, x, y, hx, hy, hconn, _⟩ :=
    BlockDistanceBase.exists_short_connection_of_mem_cycle c hef he' hf'
  let P : Set ℕ := {k | ∃ (U : Finset E) (a b : V),
    Incident G e a ∧ Incident G f b ∧ Conn G U a b ∧ U.card = k}
  have hP : P.Nonempty := ⟨T.card, T, x, y, hx, hy, hconn, rfl⟩
  let d := Nat.find hP
  exact ⟨d, Nat.find_spec hP, fun _ hk => Nat.find_le hk⟩

/-- The endpoint distance in a common block equals the endpoint distance in
the ambient network.  The shortest-path characterization is used on both
sides, so no separate choice of distance representative is required. -/
theorem endpointDist_block [Fintype V] [Fintype E]
    (G : Network V E) {e f : E} (hc : CommonCycle G e f)
    {d : ℕ} (hd : EndpointDist G e f d) :
    let he : SameBlock G e e := Blocks.sameBlock_refl G e
    let hf : SameBlock G e f := Blocks.sameBlock_of_commonCycle hc
    EndpointDist (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.liftLabel G he) (BlockSubnetwork.liftLabel G hf) d := by
  classical
  dsimp only
  let he : SameBlock G e e := Blocks.sameBlock_refl G e
  let hf : SameBlock G e f := Blocks.sameBlock_of_commonCycle hc
  obtain ⟨S, hS, heS, hfS⟩ := hc
  obtain ⟨c, hcS⟩ := (Circuit.circuit_iff_simpleCycle G).mp hS
  have heC : e ∈ c.labelFinset := by rw [hcS]; exact heS
  have hfC : f ∈ c.labelFinset := by rw [hcS]; exact hfS
  obtain ⟨T, x, y, p, hx, hy, hlen, hshort⟩ :=
    BlockDistanceBase.endpointDist_iff_shortest_path.mp hd
  have hxC : x ∈ c.path.walk.support := by
    obtain ⟨hs, ht⟩ := endpoints_mem_support_of_mem_cycle c heC
    rcases hx with rfl | rfl
    · exact hs
    · exact ht
  have hyC : y ∈ c.path.walk.support := by
    obtain ⟨hs, ht⟩ := endpoints_mem_support_of_mem_cycle c hfC
    rcases hy with rfl | rfl
    · exact hs
    · exact ht
  have hpBlock : p.labelFinset ⊆ BlockFactorization.blockEdges G e := by
    intro g hg
    apply (BlockFactorization.mem_blockEdges G).mpr
    exact sameBlock_of_mem_path_between_cycle_vertices c p heC
      (by simpa [Circuit.LabelledPath.labelFinset, Circuit.LabelledWalk.labelFinset] using hg)
      (by simpa using hxC) (by simpa using hyC)
  let U : Finset (BlockSubnetwork.BlockLabel G e) :=
    p.labelFinset.subtype (fun g => g ∈ BlockFactorization.blockEdges G e)
  let hxB : BlockSubnetwork.BlockVertex G e := ⟨x, by
    rcases hx with rfl | rfl
    · exact ⟨e, (BlockFactorization.mem_blockEdges G).mpr he, Or.inl rfl⟩
    · exact ⟨e, (BlockFactorization.mem_blockEdges G).mpr he, Or.inr rfl⟩⟩
  let hyB : BlockSubnetwork.BlockVertex G e := ⟨y, by
    rcases hy with rfl | rfl
    · exact ⟨f, (BlockFactorization.mem_blockEdges G).mpr hf, Or.inl rfl⟩
    · exact ⟨f, (BlockFactorization.mem_blockEdges G).mpr hf, Or.inr rfl⟩⟩
  have hmap : U.map (BlockSubnetwork.blockEmbedding G e).label = p.labelFinset := by
    exact Finset.subtype_map_of_mem hpBlock
  have hxIncident : Incident (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.liftLabel G he) hxB := by
    rcases hx with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hyIncident : Incident (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.liftLabel G hf) hyB := by
    rcases hy with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  constructor
  · refine ⟨U, hxB, hyB, hxIncident, hyIncident, ?_, ?_⟩
    · apply (BlockSubnetwork.conn_map_iff G e U hxB hyB).mp
      rw [hmap]
      exact p.walk.toConn
    · rw [← Finset.card_map (BlockSubnetwork.blockEmbedding G e).label, hmap,
        p.card_labelFinset, hlen]
  · intro k hk
    obtain ⟨R, a, b, ha, hb, hconn, hcard⟩ := hk
    obtain ⟨q⟩ := (Circuit.conn_iff_exists_labelledPath
      (BlockSubnetwork.blockNetwork G e)).mp hconn
    have hconnG : Conn G (R.map (BlockSubnetwork.blockEmbedding G e).label) a.1 b.1 :=
      (BlockSubnetwork.conn_map_iff G e R a b).mpr hconn
    obtain ⟨qG⟩ := (Circuit.conn_iff_exists_labelledPath G).mp hconnG
    have haG : Incident G e a.1 := by
      rcases ha with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    have hbG : Incident G f b.1 := by
      rcases hb with h | h
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val h)
    calc
      d ≤ qG.walk.edges.length := hshort _ _ _ qG haG hbG
      _ = qG.labelFinset.card := qG.card_labelFinset.symm
      _ ≤ (R.map (BlockSubnetwork.blockEmbedding G e).label).card :=
        Finset.card_le_card (by
          intro g hg
          exact qG.labels_subset g (List.mem_toFinset.mp hg))
      _ = R.card := Finset.card_map _
      _ = k := hcard

private theorem reach_of_blockPath [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i) {e : E}
    {y a b : BlockSubnetwork.BlockVertex G e}
    (p : Circuit.LabelledPath G (BlockFactorization.blockEdges G e) a.1 b.1)
    (hpy : y.1 ∉ p.walk.support) :
    Reach (BlockSubnetwork.blockNetwork G e) (BlockSubnetwork.blockWeight G e w)
      ({y} : Finset (BlockSubnetwork.BlockVertex G e)) a b := by
  classical
  rw [reach_iff_conn_positiveLabels]
  have ha' : a.1 ≠ y.1 := by
    intro h
    apply hpy
    rw [← h]
    exact Circuit.LabelledWalk.start_mem_support p.walk
  have hb' : b.1 ≠ y.1 := by
    intro h
    apply hpy
    rw [← h]
    exact Circuit.LabelledWalk.end_mem_support p.walk
  refine ⟨by simpa only [Finset.mem_singleton, Subtype.ext_iff] using ha',
    by simpa only [Finset.mem_singleton, Subtype.ext_iff] using hb', ?_⟩
  apply (BlockSubnetwork.conn_map_iff G e _ a b).mp
  apply conn_mono G _ p.walk.toConn
  intro g hg
  have hgB : g ∈ BlockFactorization.blockEdges G e :=
    p.labels_subset g (List.mem_toFinset.mp hg)
  obtain ⟨hgs, hgd⟩ := Circuit.LabelledWalk.mem_support_of_mem_edges (List.mem_toFinset.mp hg)
  have hgs' : G.src g ≠ y.1 := fun h => hpy (h ▸ hgs)
  have hgd' : G.dst g ≠ y.1 := fun h => hpy (h ▸ hgd)
  let gB : BlockSubnetwork.BlockLabel G e := ⟨g, hgB⟩
  have hgpos : gB ∈ positiveLabels (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.blockWeight G e w)
      ({y} : Finset (BlockSubnetwork.BlockVertex G e)) := by
    simp only [positiveLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      BlockSubnetwork.blockWeight, BlockSubnetwork.blockNetwork_src,
      BlockSubnetwork.blockNetwork_dst, Finset.mem_singleton, Subtype.ext_iff]
    exact ⟨hw g, hgs', hgd'⟩
  exact Finset.mem_map.mpr ⟨gB, hgpos, rfl⟩

private theorem blockDeleteVertex [Fintype E]
    (G : Network V E) {e : E} (a : BlockSubnetwork.BlockVertex G e) :
    BlockDelete.BlockVertex G e a.1 := by
  obtain ⟨g, hg, ha⟩ := a.2
  exact ⟨g, hg, ha.imp Eq.symm Eq.symm⟩

private theorem decay_of_block_decay [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i) {e f : E}
    (hf : SameBlock G e f) {m : ℕ}
    (hdecay : Decay (BlockSubnetwork.blockNetwork G e) (BlockSubnetwork.blockWeight G e w)
      (BlockSubnetwork.liftLabel G (Blocks.sameBlock_refl G e))
      (BlockSubnetwork.liftLabel G hf) m) : Decay G w e f m := by
  obtain ⟨c, hc, hO⟩ := hdecay
  refine ⟨c, hc, ?_⟩
  have hscale (t : ℝ) (ht : 0 ≤ t) : scaledCov G w e f t =
      scaledCov (BlockSubnetwork.blockNetwork G e) (BlockSubnetwork.blockWeight G e w)
        (BlockSubnetwork.liftLabel G (Blocks.sameBlock_refl G e))
        (BlockSubnetwork.liftLabel G hf) t := by
    have hnonneg : ∀ i, 0 ≤ t * w i := fun i => mul_nonneg ht (hw i).le
    change cov G (fun g => t * w g) e f =
      cov (BlockSubnetwork.blockNetwork G e) (fun g => t * w g.1)
        (BlockSubnetwork.liftLabel G (Blocks.sameBlock_refl G e))
        (BlockSubnetwork.liftLabel G hf)
    exact
      BlockSubnetwork.cov_eq_block_network G e (fun g => t * w g) hnonneg hf
  apply hO.congr' _ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [hscale t ht]

/-- The order bound follows from the singleton response premise. -/
theorem orderBound_of_response (h : SingletonResponse) : OrderBound := by
  intro V E _ _ G w hw e f hef hc
  classical
  let he : SameBlock G e e := Blocks.sameBlock_refl G e
  let hf : SameBlock G e f := Blocks.sameBlock_of_commonCycle hc
  let B := BlockSubnetwork.blockNetwork G e
  let wB := BlockSubnetwork.blockWeight G e w
  let eB := BlockSubnetwork.liftLabel G he
  let fB := BlockSubnetwork.liftLabel G hf
  let _ : Nonempty (BlockSubnetwork.BlockVertex G e) :=
    ⟨⟨G.src e, ⟨e, (BlockFactorization.mem_blockEdges G).mpr he, Or.inl rfl⟩⟩⟩
  have hconnB : ∀ x y, Conn B Finset.univ x y := fun _ _ => BlockSubnetwork.connected G e _ _
  have hwB : ∀ i, 0 < wB i := fun i => hw i.1
  have hefB : eB ≠ fB := fun h => hef (congrArg Subtype.val h)
  have hnonsingle : ∃ g : E, g ∈ BlockFactorization.blockEdges G e ∧ g ≠ e :=
    ⟨f, (BlockFactorization.mem_blockEdges G).mpr hf, Ne.symm hef⟩
  have hdelB : ∀ y a b : BlockSubnetwork.BlockVertex G e,
      a ≠ y → b ≠ y → Reach B wB {y} a b := by
    intro y a b hay hby
    obtain ⟨p, hpy⟩ := BlockDelete.exists_blockPath_avoiding G hnonsingle
      (blockDeleteVertex G a) (blockDeleteVertex G b)
      (fun h => hay (Subtype.ext h)) (fun h => hby (Subtype.ext h))
    exact reach_of_blockPath G w hw p hpy
  obtain ⟨d, hdG⟩ := exists_endpointDist_of_commonCycle G hef hc
  have hdB : EndpointDist B eB fB d := endpointDist_block G hc hdG
  have hresponseB : ∀ r, B.dst fB ∉ ChargeRecursion.A B wB (B.src fB) eB r →
      Polynomial.X ^ (r + 1) ∣ ForestReflection.rayleighNumerator B wB eB fB -
        Polynomial.C ((ForestGrade.normalizedForestPolynomial B wB).coeff 0 ^ 2 *
          ChargeRecursion.voltageSquareSum B wB (B.src fB) eB (B.dst fB) r) * Polynomial.X ^ r :=
    h B wB eB fB hconnB hwB hefB
  obtain ⟨m, hm, hdecayB⟩ := FirstVoltage.decay_within_distance_of_response
    B wB eB fB hconnB hwB hdelB hefB hdB hresponseB
  exact ⟨m, d, decay_of_block_decay G w hw hf hdecayB, hdG, hm,
    BlockDistanceBase.two_mul_endpointDist_add_two_le_blockOrder hef hc hdG⟩

/-- Theorem 1.1 follows from the singleton response premise through the
already-proved order reduction and the off-cycle factorization. -/
theorem mainTarget_of_response (h : SingletonResponse) : MainTarget :=
  main_of_order BlockFactorization.offCycle (orderBound_of_response h)

end LargeFugacity.OrderAssembly

end
