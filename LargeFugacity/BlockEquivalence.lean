module

public import LargeFugacity.BlockArcs

/-!
# Transitivity of the common-cycle relation

Rotate the second cycle at the shared label, take the excursion containing
the second marked label, and close it along an arc of the first cycle.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.BlockEquivalence

open ForestCorrelations Circuit Blocks BlockArcs
open scoped Classical

universe u v
variable {V : Type u} {E : Type v} {G : Network V E}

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
    have hi := link_of_only_endpoints (G := G) (hpC _ hsP (hqC _ hsQ)) (hpC _ hdP (hqC _ hdQ))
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

/-- Two simple cycles with a common label can be spliced so as to retain
one prescribed label from each. -/
theorem sameBlock_trans {e g f : E} (heg : SameBlock G e g) (hgf : SameBlock G g f) :
    SameBlock G e f := by
  rcases heg with rfl | ⟨S, c, he, hg⟩
  · exact hgf
  rcases hgf with rfl | ⟨T, d, hgd, hf⟩
  · exact Or.inr ⟨S, c, he, hg⟩
  by_cases hfS : f ∈ c.labelFinset
  · exact Or.inr ⟨S, c, he, hfS⟩
  obtain ⟨T', d', hdg, hT⟩ := exists_cycle_with_closing d hgd
  have hf' : f ∈ d'.labelFinset := hT.symm ▸ hf
  have hfne : f ≠ d'.closing := by
    intro h
    exact hfS (h.trans hdg ▸ hg)
  have hfPath : f ∈ d'.path.walk.edges := by
    change f ∈ (d'.closing :: d'.path.walk.edges).toFinset at hf'
    exact (List.mem_cons.mp (List.mem_toFinset.mp hf')).resolve_left hfne
  have hclose : d'.closing ∈ c.labelFinset := hdg.symm ▸ hg
  obtain ⟨hstart, hend⟩ := closing_endpoints_mem_support_of_mem c d' hclose
  obtain ⟨a, b, p, hp, ha, hb, _, hpC⟩ :=
    Blocks.LabelledWalk.exists_excursion_path d'.path c.path.walk.support hend hstart hfPath
  have hab := start_ne_end_of_mem_edges p.vertices_nodup hp
  obtain ⟨q, hq⟩ := exists_arc_on_cycle c hb ha hab.symm he
  exact close_excursion p q c.path.walk.support hpC
    (walk_support_pred q.walk hb (fun i hi => endpoints_mem_support_of_mem_cycle c
      (q.labels_subset i hi))) hq hp hfS

/-- The common-cycle blocks partition the edge labels. -/
theorem sameBlock_equivalence (G : Network V E) : Equivalence (SameBlock G) :=
  ⟨sameBlock_refl G, fun h => sameBlock_symm h, fun h h' => sameBlock_trans h h'⟩

end LargeFugacity.BlockEquivalence
