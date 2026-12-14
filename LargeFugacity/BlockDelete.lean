module

public import LargeFugacity.BlockEquivalence
public import LargeFugacity.BlockFactorization
public import LargeFugacity.BlockArcs
public import LargeFugacity.Circuit

/-!
# Deleting a vertex from a nonsingleton block

This file stays on the ambient vertex type.  Labels are restricted by their
membership in `blockEdges`; no graph subtype is needed for the connectivity
statement.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.BlockDelete

open ForestCorrelations List
open scoped Classical

variable {V E : Type} {G : Network V E}

open Circuit Blocks BlockArcs BlockEquivalence BlockFactorization

/-- A vertex incident with a label of the block of `e`. -/
def BlockVertex (G : Network V E) [Fintype E] (e : E) (a : V) : Prop :=
  ∃ g : E, g ∈ blockEdges G e ∧ (a = G.src g ∨ a = G.dst g)

private theorem end_not_mem_dropLast {x y : V} (p : Circuit.LabelledWalk G x y)
    (hp : p.support.Nodup) : y ∉ p.support.dropLast := by
  intro hy
  have hne : p.support ≠ [] := List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support p)
  have hlast : p.support.getLast hne = y := by
    simpa using BlockArcs.LabelledWalk.getLast_support p
  have hn := hp
  rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append'] at hn
  exact hn.2.2 hy (by simp)

/-- On a path, every vertex other than the final vertex is incident with
one of the path labels. -/
private theorem exists_path_link_of_mem_support_of_ne_end {u v : V}
    (p : Circuit.LabelledWalk G u v) {a : V} (ha : a ∈ p.support) (hav : a ≠ v) :
    ∃ g, g ∈ p.edges ∧ ∃ z, Link G g a z := by
  induction p with
  | nil =>
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at ha
      exact (hav ha).elim
  | @cons u w v e he p ih =>
      rw [Circuit.LabelledWalk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨e, by simp, w, he⟩
      · obtain ⟨g, hg, z, hz⟩ := ih ha hav
        exact ⟨g, List.mem_cons_of_mem _ hg, z, hz⟩

/-- On a closing-edge-free path, every vertex is incident with the closing
label or with a label of the path. -/
private theorem exists_link_of_mem_support {u v : V}
    (p : Circuit.LabelledWalk G u v) {k : E} (hk : Link G k v u)
    {a : V} (ha : a ∈ p.support) :
    ∃ g, (g = k ∨ g ∈ p.edges) ∧ ∃ z, Link G g a z := by
  by_cases hav : a = v
  · subst a
    exact ⟨k, Or.inl rfl, u, hk⟩
  · obtain ⟨g, hg, z, hz⟩ := exists_path_link_of_mem_support_of_ne_end p ha hav
    exact ⟨g, Or.inr hg, z, hz⟩

private theorem exists_subpath_before {S : Finset E} {x y a b : V}
    (p : Circuit.LabelledPath G S x y)
    (hb : b ∈ p.walk.support)
    (hab : a ∈ (Blocks.LabelledWalk.takeUntil p.walk b hb).support) :
    ∃ q : Circuit.LabelledPath G S a b,
      q.walk.support <+ p.walk.support ∧ q.walk.edges <+ p.walk.edges := by
  let r := Blocks.LabelledWalk.takeUntil p.walk b hb
  let q := r.dropUntil a hab
  have hqs : q.support <+ p.walk.support :=
    (Circuit.LabelledWalk.support_dropUntil_sublist r hab).trans
      (Blocks.LabelledWalk.support_takeUntil_sublist p.walk hb)
  have hqe : q.edges <+ p.walk.edges :=
    (Circuit.LabelledWalk.edges_dropUntil_sublist r hab).trans
      (Blocks.LabelledWalk.edges_takeUntil_sublist p.walk hb)
  exact ⟨{
    walk := q
    vertices_nodup := p.vertices_nodup.sublist hqs
    labels_nodup := p.labels_nodup.sublist hqe
    labels_subset := fun k hk => p.labels_subset k (hqe.subset hk) }, hqs, hqe⟩

/-- Any two vertices of a simple path are joined by a simple subpath. -/
theorem exists_subpath {S : Finset E} {x y a b : V}
    (p : Circuit.LabelledPath G S x y) (ha : a ∈ p.walk.support)
    (hb : b ∈ p.walk.support) :
    ∃ q : Circuit.LabelledPath G S a b,
      q.walk.support ⊆ p.walk.support ∧ q.walk.edges ⊆ p.walk.edges := by
  by_cases hab : a = b
  · subst b
    refine ⟨{
      walk := .nil a
      vertices_nodup := by simp
      labels_nodup := by simp
      labels_subset := by simp }, ?_, by simp⟩
    simpa using ha
  by_cases hbefore : a ∈ (Blocks.LabelledWalk.takeUntil p.walk b hb).support
  · obtain ⟨q, hqs, hqe⟩ := exists_subpath_before p hb hbefore
    exact ⟨q, hqs.subset, hqe.subset⟩
  · have hba := BlockArcs.LabelledWalk.mem_takeUntil_of_not_mem_takeUntil
      p.walk p.vertices_nodup ha hb hab hbefore
    obtain ⟨q, hqs, hqe⟩ := exists_subpath_before p ha hba
    refine ⟨BlockArcs.reversePath q, ?_, ?_⟩
    · intro t ht
      apply hqs.subset
      simpa only [BlockArcs.reversePath, Blocks.LabelledWalk.support_reverse,
        List.mem_reverse] using ht
    · intro k hk
      apply hqe.subset
      simpa only [BlockArcs.edges_reversePath, List.mem_reverse] using hk

private theorem exists_subpath_avoid_end_before {S : Finset E} {x y a b : V}
    (p : Circuit.LabelledPath G S x y)
    (hb : b ∈ p.walk.support) (hby : b ≠ y)
    (hab : a ∈ (Blocks.LabelledWalk.takeUntil p.walk b hb).support) :
    ∃ q : Circuit.LabelledPath G S a b, y ∉ q.walk.support := by
  let r := Blocks.LabelledWalk.takeUntil p.walk b hb
  let q := r.dropUntil a hab
  have hqs : q.support <+ p.walk.support.dropLast :=
    (Circuit.LabelledWalk.support_dropUntil_sublist r hab).trans
      (BlockArcs.LabelledWalk.support_takeUntil_sublist_dropLast
        p.walk p.vertices_nodup hb hby)
  have hqe : q.edges <+ p.walk.edges :=
    (Circuit.LabelledWalk.edges_dropUntil_sublist r hab).trans
      (Blocks.LabelledWalk.edges_takeUntil_sublist p.walk hb)
  refine ⟨{
    walk := q
    vertices_nodup := p.vertices_nodup.sublist
      (hqs.trans (List.dropLast_sublist _))
    labels_nodup := p.labels_nodup.sublist hqe
    labels_subset := fun k hk => p.labels_subset k (hqe.subset hk) }, ?_⟩
  exact fun hy => end_not_mem_dropLast p.walk p.vertices_nodup (hqs.subset hy)

/-- Delete the final vertex of a simple path: any two other visited vertices
are joined by a simple subpath avoiding it. -/
theorem exists_subpath_avoid_end {S : Finset E} {x y a b : V}
    (p : Circuit.LabelledPath G S x y) (ha : a ∈ p.walk.support)
    (hb : b ∈ p.walk.support) (hay : a ≠ y) (hby : b ≠ y) :
    ∃ q : Circuit.LabelledPath G S a b, y ∉ q.walk.support := by
  by_cases hab : a = b
  · subst b
    refine ⟨{
      walk := .nil a
      vertices_nodup := by simp
      labels_nodup := by simp
      labels_subset := by simp }, ?_⟩
    simpa using (Ne.symm hay)
  by_cases hbefore : a ∈ (Blocks.LabelledWalk.takeUntil p.walk b hb).support
  · exact exists_subpath_avoid_end_before p hb hby hbefore
  · have hba := BlockArcs.LabelledWalk.mem_takeUntil_of_not_mem_takeUntil
      p.walk p.vertices_nodup ha hb hab hbefore
    obtain ⟨q, hq⟩ := exists_subpath_avoid_end_before p ha hay hba
    refine ⟨BlockArcs.reversePath q, ?_⟩
    intro hy
    apply hq
    simpa only [BlockArcs.reversePath, Blocks.LabelledWalk.support_reverse,
      List.mem_reverse] using hy

private def relabelPath {S T : Finset E} {a b : V}
    (p : Circuit.LabelledPath G S a b) (h : ∀ k ∈ p.walk.edges, k ∈ T) :
    Circuit.LabelledPath G T a b where
  walk := p.walk
  vertices_nodup := p.vertices_nodup
  labels_nodup := p.labels_nodup
  labels_subset := h

private theorem endpoints_mem_cycle_path {S : Finset E}
    (c : Circuit.SimpleCycle G S) {g : E} (hg : g ∈ c.labelFinset) {a : V}
    (ha : a = G.src g ∨ a = G.dst g) : a ∈ c.path.walk.support := by
  obtain ⟨hs, ht⟩ := BlockArcs.endpoints_mem_support_of_mem_cycle c hg
  rcases ha with rfl | rfl
  · exact hs
  · exact ht

/-- A path along a cycle joins every pair of vertices surviving the deletion
of `y`.  If necessary, the cycle is rotated so that its closing label is
incident with `y`; the closing-edge-free path then ends at `y`, up to reversal. -/
theorem exists_path_on_cycle_avoiding {S : Finset E}
    (c : Circuit.SimpleCycle G S) {y a b : V}
    (ha : a ∈ c.path.walk.support) (hb : b ∈ c.path.walk.support)
    (hay : a ≠ y) (hby : b ≠ y) :
    ∃ p : Circuit.LabelledPath G c.labelFinset a b, y ∉ p.walk.support := by
  by_cases hy : y ∈ c.path.walk.support
  · obtain ⟨k, hk, z, hz⟩ := exists_link_of_mem_support c.path.walk
      c.closing_link hy
    have hkc : k ∈ c.labelFinset := by
      change k ∈ (c.closing :: c.path.walk.edges).toFinset
      simp only [List.mem_toFinset, List.mem_cons]
      exact hk
    obtain ⟨T, d, hdk, hdS⟩ := BlockArcs.exists_cycle_with_closing c hkc
    have hd : Link G d.closing y z := by rw [hdk]; exact hz
    have hgd : d.start = y ∨ d.finish = y := by
      rcases d.closing_link with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · rcases hd with ⟨hys, hzt⟩ | ⟨hzs, hyt⟩
        · exact Or.inl (hs.symm.trans hys)
        · exact Or.inr (ht.symm.trans hyt)
      · rcases hd with ⟨hys, hzt⟩ | ⟨hzs, hyt⟩
        · exact Or.inr (hs.symm.trans hys)
        · exact Or.inl (ht.symm.trans hyt)
    have transport : ∀ {t : V}, t ∈ c.path.walk.support → t ∈ d.path.walk.support := by
      intro t ht
      obtain ⟨j, hj, w, hw⟩ := exists_link_of_mem_support c.path.walk
        c.closing_link ht
      have hjc : j ∈ c.labelFinset := by
        change j ∈ (c.closing :: c.path.walk.edges).toFinset
        simpa only [List.mem_toFinset, List.mem_cons] using hj
      have hjd : j ∈ d.labelFinset := hdS.symm ▸ hjc
      obtain ⟨hs, ht⟩ := BlockArcs.endpoints_mem_support_of_mem_cycle d hjd
      rcases hw with ⟨hjs, hwt⟩ | ⟨hwt, hjs⟩
      · rw [← hjs]
        exact hs
      · rw [← hjs]
        exact ht
    have haT := transport ha
    have hbT := transport hb
    let dpath : Circuit.LabelledPath G d.labelFinset d.finish d.start :=
      relabelPath d.path (by
        intro k hk
        change k ∈ (d.closing :: d.path.walk.edges).toFinset
        simp only [List.mem_toFinset, List.mem_cons]
        exact Or.inr hk)
    rcases hgd with hdy | hdy
    · subst y
      obtain ⟨p, hp⟩ := exists_subpath_avoid_end dpath haT hbT hay hby
      exact ⟨relabelPath p (fun k hk => hdS ▸ p.labels_subset k hk), hp⟩
    · subst y
      let r := BlockArcs.reversePath dpath
      have har : a ∈ r.walk.support := by
        simpa only [r, dpath, BlockArcs.reversePath, relabelPath,
          Blocks.LabelledWalk.support_reverse, List.mem_reverse] using haT
      have hbr : b ∈ r.walk.support := by
        simpa only [r, dpath, BlockArcs.reversePath, relabelPath,
          Blocks.LabelledWalk.support_reverse, List.mem_reverse] using hbT
      obtain ⟨p, hp⟩ := exists_subpath_avoid_end r har hbr hay hby
      exact ⟨relabelPath p (fun k hk => hdS ▸ p.labels_subset k hk), hp⟩
  · obtain ⟨p, hps, hpe⟩ := exists_subpath c.path ha hb
    refine ⟨relabelPath p ?_, fun h => hy (hps h)⟩
    intro k hk
    change k ∈ (c.closing :: c.path.walk.edges).toFinset
    simp only [List.mem_toFinset, List.mem_cons]
    exact Or.inr (hpe hk)


/-- Two vertices incident with labels of a nonsingleton block are joined by a
simple path in that block after any other vertex is deleted.  The nonsingleton
hypothesis is retained although the direct-edge case does not use it; this
case is precisely what makes the two-vertex parallel block work. -/
theorem exists_blockPath_avoiding (G : Network V E) [Fintype E] {e : E}
    (_he : ∃ f : E, f ∈ blockEdges G e ∧ f ≠ e) {y a b : V}
    (ha : BlockVertex G e a) (hb : BlockVertex G e b)
    (hay : a ≠ y) (hby : b ≠ y) :
    ∃ p : Circuit.LabelledPath G (blockEdges G e) a b, y ∉ p.walk.support := by
  rcases ha with ⟨g, hg, ha⟩
  rcases hb with ⟨h, hh, hb⟩
  have hgS : SameBlock G e g := (mem_blockEdges G).mp hg
  have hhS : SameBlock G e h := (mem_blockEdges G).mp hh
  have hgh : SameBlock G g h := sameBlock_trans (sameBlock_symm hgS) hhS
  by_cases hab : a = b
  · subst b
    refine ⟨{
      walk := .nil a
      vertices_nodup := by simp
      labels_nodup := by simp
      labels_subset := by simp }, ?_⟩
    simpa using (Ne.symm hay)
  rcases hgh with rfl | ⟨S, c, hgc, hhc⟩
  · have hlink : Link G g a b := by
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact (hab (ha.trans hb.symm)).elim
      · exact Or.inl ⟨ha.symm, hb.symm⟩
      · exact Or.inr ⟨hb.symm, ha.symm⟩
      · exact (hab (ha.trans hb.symm)).elim
    let p : Circuit.LabelledPath G (blockEdges G e) a b := {
      walk := .cons g hlink (.nil b)
      vertices_nodup := by simp [hab]
      labels_nodup := by simp
      labels_subset := by simpa using hg }
    refine ⟨p, ?_⟩
    simpa [p] using (show y ≠ a ∧ y ≠ b from ⟨Ne.symm hay, Ne.symm hby⟩)
  · have haC := endpoints_mem_cycle_path c hgc ha
    have hbC := endpoints_mem_cycle_path c hhc hb
    obtain ⟨p, hp⟩ := exists_path_on_cycle_avoiding c haC hbC hay hby
    refine ⟨relabelPath p ?_, hp⟩
    intro k hk
    apply (mem_blockEdges G).mpr
    exact sameBlock_trans hgS (Or.inr ⟨S, c, hgc, p.labels_subset k hk⟩)

/-- The two-edge cycle made by distinct parallel labels survives deletion of
any vertex other than the two requested endpoints. -/
theorem parallelPair_avoiding {g h : E} (hgh : g ≠ h)
    (hparallel : Link G h (G.src g) (G.dst g)) {y a b : V}
    (ha : a = G.src g ∨ a = G.dst g) (hb : b = G.src g ∨ b = G.dst g)
    (hay : a ≠ y) (hby : b ≠ y) :
    ∃ p : Circuit.LabelledPath G {g, h} a b, y ∉ p.walk.support := by
  let c := Circuit.SimpleCycle.parallelCycle (G := G) hgh hparallel
  have hlabels : c.labelFinset = {g, h} := Circuit.SimpleCycle.parallelCycle_labelFinset hgh hparallel
  have hgc : g ∈ c.labelFinset := by rw [hlabels]; simp
  obtain ⟨p, hp⟩ := exists_path_on_cycle_avoiding c
    (endpoints_mem_cycle_path c hgc ha) (endpoints_mem_cycle_path c hgc hb) hay hby
  exact ⟨relabelPath p (fun k hk => hlabels ▸ p.labels_subset k hk), hp⟩

end LargeFugacity.BlockDelete
