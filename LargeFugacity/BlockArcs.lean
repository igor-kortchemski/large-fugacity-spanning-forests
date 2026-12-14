module

public import LargeFugacity.Blocks
import Mathlib.Tactic

/-!
# Arcs of a cycle and transitivity of blocks
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.BlockArcs

open ForestCorrelations List
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} {G : Network V E}

open Circuit Blocks

namespace LabelledWalk

/-- The last vertex in the support of a walk is its endpoint. -/
theorem getLast_support {x y : V} (p : Circuit.LabelledWalk G x y) :
    p.support.getLast (by cases p <;> simp) = y := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
      cases p with
      | nil => rfl
      | cons f hf p => simpa using ih

/-- On a simple walk, the prefix ending at `x` lies strictly before any later
vertex `y`; in particular its support is contained in the old support without
its last vertex. -/
theorem support_takeUntil_sublist_dropLast {w y : V} (p : Circuit.LabelledWalk G w y)
    (hp : p.support.Nodup) {x : V} (hx : x ∈ p.support) (hxy : x ≠ y) :
    (Blocks.LabelledWalk.takeUntil p x hx).support <+ p.support.dropLast := by
  induction p with
  | nil => exact (hxy (by simpa using hx)).elim
  | @cons w z y e he p ih =>
      rw [Circuit.LabelledWalk.support_cons, List.nodup_cons] at hp
      by_cases hwx : w = x
      · subst x
        have hy_p : y ∈ p.support := Circuit.LabelledWalk.end_mem_support p
        have hwy : w ≠ y := by
          intro hwy
          subst y
          exact hp.1 hy_p
        have hp_nil : p.support ≠ [] := List.ne_nil_of_mem hy_p
        simp [Blocks.LabelledWalk.takeUntil, List.dropLast_cons_of_ne_nil hp_nil]
      · have hx' : x ∈ p.support := by
          simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at hx
          exact hx.resolve_left (Ne.symm hwx)
        have hp_nil : p.support ≠ [] := List.ne_nil_of_mem (Circuit.LabelledWalk.end_mem_support p)
        simp only [Blocks.LabelledWalk.takeUntil, hwx, Circuit.LabelledWalk.support_cons]
        rw [List.dropLast_cons_of_ne_nil hp_nil]
        exact (ih hp.2 hx' hxy).cons_cons _

/-- If `x` does not occur on the prefix ending at `y`, then `y` occurs on
the prefix ending at `x`, for a simple walk visiting both vertices. -/
theorem mem_takeUntil_of_not_mem_takeUntil {w z : V} (p : Circuit.LabelledWalk G w z)
    (hp : p.support.Nodup) {x y : V} (hx : x ∈ p.support) (hy : y ∈ p.support)
    (hxy : x ≠ y)
    (hxpre : x ∉ (Blocks.LabelledWalk.takeUntil p y hy).support) :
    y ∈ (Blocks.LabelledWalk.takeUntil p x hx).support := by
  induction p with
  | nil =>
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at hx hy
      exact (hxy (hx.trans hy.symm)).elim
  | @cons w u z e he p ih =>
      rw [Circuit.LabelledWalk.support_cons, List.nodup_cons] at hp
      by_cases hwy : w = y
      · subst y
        have hwx : w ≠ x := Ne.symm hxy
        simp only [Blocks.LabelledWalk.takeUntil, hwx, Circuit.LabelledWalk.support_cons]
        exact List.mem_cons_self
      · have hy' : y ∈ p.support := by
          simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at hy
          exact hy.resolve_left (Ne.symm hwy)
        by_cases hwx : w = x
        · subst x
          exfalso
          apply hxpre
          simp only [Blocks.LabelledWalk.takeUntil, hwy, Circuit.LabelledWalk.support_cons]
          exact List.mem_cons_self
        · have hx' : x ∈ p.support := by
            simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at hx
            exact hx.resolve_left (Ne.symm hwx)
          have hxpre' : x ∉ (Blocks.LabelledWalk.takeUntil p y hy').support := by
            intro h
            apply hxpre
            simp only [Blocks.LabelledWalk.takeUntil, hwy, Circuit.LabelledWalk.support_cons]
            exact List.mem_cons_of_mem _ h
          simp only [Blocks.LabelledWalk.takeUntil, hwx, Circuit.LabelledWalk.support_cons]
          exact List.mem_cons_of_mem _ (ih hp.2 hx' hy' hxpre')

end LabelledWalk

/-- Reverse a simple labelled path. -/
def reversePath {S : Finset E} {x y : V} (p : Circuit.LabelledPath G S x y) :
    Circuit.LabelledPath G S y x where
  walk := p.walk.reverse
  vertices_nodup := by simpa [Blocks.LabelledWalk.support_reverse] using p.vertices_nodup
  labels_nodup := by simpa using p.labels_nodup
  labels_subset := by
    intro e he
    apply p.labels_subset e
    simpa using he

@[simp] theorem edges_reversePath {S : Finset E} {x y : V}
    (p : Circuit.LabelledPath G S x y) :
    (reversePath p).walk.edges = p.walk.edges.reverse := by
  apply Circuit.LabelledWalk.edges_reverse

/-- The ordered arc containing the closing edge, when `x` occurs before `y`
on the old path. -/
private def closingArc {S : Finset E} {x y : V}
    (c : Circuit.SimpleCycle G S)
    (preX : Circuit.LabelledWalk G c.finish x) (post : Circuit.LabelledWalk G y c.start) :
    Circuit.LabelledWalk G x y :=
  preX.reverse.append (.cons c.closing (Circuit.SimpleCycle.link_symm c.closing_link) post.reverse)

private theorem exists_arc_on_cycle_before {S : Finset E} (c : Circuit.SimpleCycle G S)
    {x y : V} (hy : y ∈ c.path.walk.support) (hxy : x ≠ y)
    (hxpre : x ∈ (Blocks.LabelledWalk.takeUntil c.path.walk y hy).support)
    {g : E} (hg : g ∈ c.labelFinset) :
    ∃ q : Circuit.LabelledPath G c.labelFinset x y, g ∈ q.walk.edges := by
  let p := c.path.walk
  let pre := Blocks.LabelledWalk.takeUntil p y hy
  let post := p.dropUntil y hy
  have hsplit : pre.append post = p := Blocks.LabelledWalk.takeUntil_append_dropUntil p hy
  let preX := Blocks.LabelledWalk.takeUntil pre x hxpre
  let direct := pre.dropUntil x hxpre
  have hpreX : preX.append direct = pre :=
    Blocks.LabelledWalk.takeUntil_append_dropUntil pre hxpre
  have hdirect_support : direct.support <+ p.support :=
    (Circuit.LabelledWalk.support_dropUntil_sublist pre hxpre).trans
      (Blocks.LabelledWalk.support_takeUntil_sublist p hy)
  have hdirect_edges : direct.edges <+ p.edges :=
    (Circuit.LabelledWalk.edges_dropUntil_sublist pre hxpre).trans
      (Blocks.LabelledWalk.edges_takeUntil_sublist p hy)
  have hdirect_nodup : direct.support.Nodup := c.path.vertices_nodup.sublist hdirect_support
  by_cases hgd : g ∈ direct.edges
  · let q : Circuit.LabelledPath G c.labelFinset x y := {
      walk := direct
      vertices_nodup := hdirect_nodup
      labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup hdirect_nodup
      labels_subset := by
        intro k hk
        change k ∈ (c.closing :: p.edges).toFinset
        simp only [List.mem_toFinset, List.mem_cons]
        exact Or.inr (hdirect_edges.subset hk) }
    exact ⟨q, hgd⟩
  · let arc := closingArc c preX post
    have hpre_nodup : pre.support.Nodup := c.path.vertices_nodup.sublist
      (Blocks.LabelledWalk.support_takeUntil_sublist p hy)
    have hpost_nodup : post.support.Nodup := c.path.vertices_nodup.sublist
      (Circuit.LabelledWalk.support_dropUntil_sublist p hy)
    have hpreX_nodup : preX.support.Nodup := hpre_nodup.sublist
      (Blocks.LabelledWalk.support_takeUntil_sublist pre hxpre)
    have hpre_post : List.Disjoint pre.support.dropLast post.support := by
      have h := c.path.vertices_nodup
      change p.support.Nodup at h
      rw [← hsplit, Blocks.LabelledWalk.support_append, List.nodup_append'] at h
      exact h.2.2
    have hpreX_pre : preX.support <+ pre.support.dropLast :=
      LabelledWalk.support_takeUntil_sublist_dropLast pre hpre_nodup hxpre hxy
    have hpreX_post : List.Disjoint preX.support post.support := by
      intro t ht htp
      exact hpre_post (hpreX_pre.subset ht) htp
    have harc_nodup : arc.support.Nodup := by
      have hpair : (preX.support ++ post.support).Nodup :=
        hpreX_nodup.append hpost_nodup hpreX_post
      have hperm : arc.support ~ (preX.support ++ post.support).reverse := by
        dsimp [arc, closingArc]
        rw [Blocks.LabelledWalk.support_append, Blocks.LabelledWalk.support_reverse,
          Circuit.LabelledWalk.support_cons, Blocks.LabelledWalk.support_reverse]
        have hne : preX.support.reverse ≠ [] := by
          simp [List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support preX)]
        have hlast : preX.support.reverse.getLast hne = c.finish := by
          have h := LabelledWalk.getLast_support preX.reverse
          simpa only [Blocks.LabelledWalk.support_reverse] using h
        have hdrop := List.dropLast_append_getLast hne
        rw [hlast] at hdrop
        calc
          _ = preX.support.reverse ++ post.support.reverse := by
            calc
              _ = (preX.support.reverse.dropLast ++ [c.finish]) ++ post.support.reverse := by
                simp only [List.append_assoc, List.singleton_append]
              _ = _ := by rw [hdrop]
          _ ~ _ := by
            simpa only [List.reverse_append] using
              (List.perm_append_comm (l₁ := preX.support.reverse) (l₂ := post.support.reverse))
      exact (List.nodup_reverse.mpr hpair).perm hperm.symm
    let q : Circuit.LabelledPath G c.labelFinset x y := {
      walk := arc
      vertices_nodup := harc_nodup
      labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup harc_nodup
      labels_subset := by
        intro k hk
        change k ∈ (c.closing :: p.edges).toFinset
        simp only [List.mem_toFinset, List.mem_cons]
        simp only [arc, closingArc, Circuit.LabelledWalk.edges_append,
          Circuit.LabelledWalk.edges_cons] at hk
        simp only [List.mem_append, List.mem_cons, Circuit.LabelledWalk.edges_reverse,
          List.mem_reverse] at hk
        rcases hk with hk | rfl | hk
        · exact Or.inr ((Blocks.LabelledWalk.edges_takeUntil_sublist p hy).subset
            ((Blocks.LabelledWalk.edges_takeUntil_sublist pre hxpre).subset hk))
        · exact Or.inl rfl
        · exact Or.inr ((Circuit.LabelledWalk.edges_dropUntil_sublist p hy).subset hk) }
    refine ⟨q, ?_⟩
    change g ∈ arc.edges
    simp only [arc, closingArc, Circuit.LabelledWalk.edges_append,
      Circuit.LabelledWalk.edges_cons]
    have hgedges : g = c.closing ∨ g ∈ preX.edges ∨ g ∈ direct.edges ∨ g ∈ post.edges := by
      change g ∈ (c.closing :: p.edges).toFinset at hg
      have hg' : g = c.closing ∨ g ∈ p.edges := by
        simpa only [List.mem_toFinset, List.mem_cons] using hg
      have he := congrArg Circuit.LabelledWalk.edges hsplit
      have he' := congrArg Circuit.LabelledWalk.edges hpreX
      simp only [Circuit.LabelledWalk.edges_append] at he he'
      rw [← he, ← he'] at hg'
      simpa only [List.mem_cons, List.mem_append, or_assoc] using hg'
    simp only [List.mem_append, List.mem_cons, Circuit.LabelledWalk.edges_reverse,
      List.mem_reverse]
    rcases hgedges with rfl | h | h | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
    · exact (hgd h).elim
    · exact Or.inr (Or.inr h)

/-- On a simple cycle, any two distinct vertices are joined by a simple arc
containing any prescribed label of the cycle. -/
theorem exists_arc_on_cycle {S : Finset E} (c : Circuit.SimpleCycle G S)
    {x y : V} (hx : x ∈ c.path.walk.support) (hy : y ∈ c.path.walk.support)
    (hxy : x ≠ y) {g : E} (hg : g ∈ c.labelFinset) :
    ∃ q : Circuit.LabelledPath G c.labelFinset x y, g ∈ q.walk.edges := by
  by_cases hxpre : x ∈ (Blocks.LabelledWalk.takeUntil c.path.walk y hy).support
  · exact exists_arc_on_cycle_before c hy hxy hxpre hg
  · have hypre := LabelledWalk.mem_takeUntil_of_not_mem_takeUntil c.path.walk
      c.path.vertices_nodup hx hy hxy hxpre
    obtain ⟨q, hq⟩ := exists_arc_on_cycle_before c hx hxy.symm hypre hg
    exact ⟨reversePath q, by simpa using hq⟩


/-- Both endpoints of every label of a cycle occur on the support of its
closing-edge-free path. -/
theorem endpoints_mem_support_of_mem_cycle {S : Finset E} (c : Circuit.SimpleCycle G S)
    {k : E} (hk : k ∈ c.labelFinset) :
    G.src k ∈ c.path.walk.support ∧ G.dst k ∈ c.path.walk.support := by
  change k ∈ (c.closing :: c.path.walk.edges).toFinset at hk
  simp only [List.mem_toFinset, List.mem_cons] at hk
  rcases hk with rfl | hk
  · rcases c.closing_link with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · rw [hs, hd]
      exact ⟨Circuit.LabelledWalk.end_mem_support _, Circuit.LabelledWalk.start_mem_support _⟩
    · rw [hs, hd]
      exact ⟨Circuit.LabelledWalk.start_mem_support _, Circuit.LabelledWalk.end_mem_support _⟩
  · exact Circuit.LabelledWalk.mem_support_of_mem_edges hk

/-- The endpoints of a cycle whose closing label lies on another cycle are
vertices of that other cycle. -/
theorem closing_endpoints_mem_support_of_mem {S T : Finset E}
    (c : Circuit.SimpleCycle G S) (d : Circuit.SimpleCycle G T)
    (hd : d.closing ∈ c.labelFinset) :
    d.start ∈ c.path.walk.support ∧ d.finish ∈ c.path.walk.support := by
  obtain ⟨hs, ht⟩ := endpoints_mem_support_of_mem_cycle c hd
  rcases d.closing_link with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂]
    exact ⟨hs, ht⟩
  · rw [← h₁, ← h₂]
    exact ⟨ht, hs⟩

private theorem edges_eq_nil_of_start_eq_end {x y : V} (p : Circuit.LabelledWalk G x y)
    (hxy : x = y) (hp : p.support.Nodup) : p.edges = [] := by
  subst y
  cases p with
  | nil => rfl
  | cons k h tail =>
      rw [Circuit.LabelledWalk.support_cons, List.nodup_cons] at hp
      exact (hp.1 (Circuit.LabelledWalk.end_mem_support tail)).elim

private theorem end_not_mem_dropLast {x y : V} (p : Circuit.LabelledWalk G x y)
    (hp : p.support.Nodup) : y ∉ p.support.dropLast := by
  intro hy
  have hne : p.support ≠ [] := List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support p)
  have hlast : p.support.getLast hne = y := by
    simpa using LabelledWalk.getLast_support p
  have hn := hp
  rw [← List.dropLast_append_getLast hne, hlast, List.nodup_append'] at hn
  exact hn.2.2 hy (by simp)

private theorem disjoint_of_append_cons {x y a b : V} {k : E}
    (pre : Circuit.LabelledWalk G x a) (h : Link G k a b)
    (post : Circuit.LabelledWalk G b y) (p : Circuit.LabelledWalk G x y)
    (hsplit : pre.append (.cons k h post) = p) (hp : p.support.Nodup) :
    List.Disjoint pre.support post.support := by
  have hs := congrArg Circuit.LabelledWalk.support hsplit
  simp only [Blocks.LabelledWalk.support_append, Circuit.LabelledWalk.support_cons] at hs
  have hn : (pre.support.dropLast ++ a :: post.support).Nodup := by
    rw [hs]
    exact hp
  have hpost : a ∉ post.support := by
    have ht := (List.nodup_append'.mp hn).2.1
    exact (List.nodup_cons.mp ht).1
  have hdis : List.Disjoint pre.support.dropLast (a :: post.support) :=
    (List.nodup_append'.mp hn).2.2
  intro t ht htp
  by_cases hta : t = a
  · subst t
    exact hpost htp
  · apply hdis
    · apply List.mem_dropLast_of_mem_of_ne_getLast ht
      simpa [LabelledWalk.getLast_support pre] using hta
    · exact List.mem_cons_of_mem _ htp

private theorem edges_length_le_one_of_contacts {S : Finset E} {a b : V}
    (p : Circuit.LabelledPath G S a b)
    (hc : ∀ t ∈ p.walk.support, t = a ∨ t = b) : p.walk.edges.length ≤ 1 := by
  cases hp : p.walk with
  | nil => simp
  | cons k h tail =>
      have hn := p.vertices_nodup
      rw [hp, Circuit.LabelledWalk.support_cons, List.nodup_cons] at hn
      have ht := hc _ (by
        rw [hp, Circuit.LabelledWalk.support_cons]
        exact List.mem_cons_of_mem _ (Circuit.LabelledWalk.start_mem_support tail))
      have htb := ht.resolve_left (fun hta => hn.1 (hta ▸ Circuit.LabelledWalk.start_mem_support tail))
      have hnil : tail.edges = [] := by
        apply edges_eq_nil_of_start_eq_end tail htb
        exact hn.2
      simp [hnil]

/-- Rotate a cycle so that a prescribed label is its closing label. -/
theorem exists_cycle_with_closing {S : Finset E} (c : Circuit.SimpleCycle G S)
    {f : E} (hf : f ∈ c.labelFinset) :
    ∃ (T : Finset E) (d : Circuit.SimpleCycle G T),
      d.closing = f ∧ d.labelFinset = c.labelFinset := by
  change f ∈ (c.closing :: c.path.walk.edges).toFinset at hf
  simp only [List.mem_toFinset, List.mem_cons] at hf
  by_cases hfc : f = c.closing
  · subst f
    exact ⟨S, c, rfl, rfl⟩
  · have hfpath : f ∈ c.path.walk.edges := hf.resolve_left hfc
    obtain ⟨a, b, pre, hlink, post, hsplit⟩ :=
      Blocks.LabelledWalk.exists_split_at_edge c.path.walk hfpath
    let newPath := post.append (.cons c.closing c.closing_link pre)
    have hpre_support : pre.support <+ c.path.walk.support := by
      rw [← hsplit]
      exact (Blocks.LabelledWalk.support_prefix_append pre (.cons f hlink post)).sublist
    have hpost_support : post.support <+ c.path.walk.support := by
      rw [← hsplit]
      exact (List.tail_sublist _).trans
        (Blocks.LabelledWalk.support_suffix_append pre (.cons f hlink post)).sublist
    have hnew_support : newPath.support.Nodup := by
      have hpre_ne : pre.support ≠ [] := List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support pre)
      have hpost_ne : post.support ≠ [] := List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support post)
      have hpre_last : pre.support.getLast hpre_ne = a := by
        simpa using LabelledWalk.getLast_support pre
      have hpost_last : post.support.getLast hpost_ne = c.start := by
        simpa using LabelledWalk.getLast_support post
      have hpre_drop : pre.support.dropLast ++ [a] = pre.support := by
        simpa [hpre_last] using List.dropLast_append_getLast hpre_ne
      have hpost_drop : post.support.dropLast ++ [c.start] = post.support := by
        simpa [hpost_last] using List.dropLast_append_getLast hpost_ne
      have hperm : newPath.support ~ c.path.walk.support := by
        dsimp [newPath]
        rw [Blocks.LabelledWalk.support_append, Circuit.LabelledWalk.support_cons]
        calc
          _ = (post.support.dropLast ++ [c.start]) ++ pre.support := by
            simp only [List.append_assoc, List.singleton_append]
          _ = post.support ++ pre.support := by rw [hpost_drop]
          _ ~ pre.support ++ post.support := List.perm_append_comm
          _ = (pre.support.dropLast ++ [a]) ++ post.support := by rw [hpre_drop]
          _ = pre.support.dropLast ++ a :: post.support := by
            simp only [List.append_assoc, List.singleton_append]
          _ = c.path.walk.support := by
            rw [← hsplit, Blocks.LabelledWalk.support_append, Circuit.LabelledWalk.support_cons]
      exact c.path.vertices_nodup.perm hperm.symm
    have he := congrArg Circuit.LabelledWalk.edges hsplit
    have hrnodup := c.path.labels_nodup
    rw [← he] at hrnodup
    simp only [Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons] at hrnodup
    have hf_pre : f ∉ pre.edges := by
      intro h
      exact (List.nodup_append'.mp hrnodup).2.2 h (by simp)
    have hf_post : f ∉ post.edges := by
      exact (List.nodup_cons.mp (List.Nodup.of_append_right hrnodup)).1
    let d : Circuit.SimpleCycle G c.labelFinset := {
      start := a
      finish := b
      closing := f
      closing_mem := by
        change f ∈ (c.closing :: c.path.walk.edges).toFinset
        simp only [List.mem_toFinset, List.mem_cons]
        exact Or.inr hfpath
      closing_link := hlink
      path := {
        walk := newPath
        vertices_nodup := hnew_support
        labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup hnew_support
        labels_subset := by
          intro k hk
          change k ∈ (c.closing :: c.path.walk.edges).toFinset
          simp only [List.mem_toFinset, List.mem_cons]
          simp only [newPath, Circuit.LabelledWalk.edges_append,
            Circuit.LabelledWalk.edges_cons, List.mem_append, List.mem_cons] at hk
          have he' := congrArg Circuit.LabelledWalk.edges hsplit
          simp only [Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons] at he'
          rw [← he']
          simp only [List.mem_append, List.mem_cons]
          aesop }
      closing_not_mem := by
        simp only [newPath, Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons,
          List.mem_append, List.mem_cons]
        push Not
        exact ⟨hf_post, hfc, hf_pre⟩ }
    refine ⟨c.labelFinset, d, rfl, ?_⟩
    apply Finset.ext
    intro k
    change k ∈ (f :: newPath.edges).toFinset ↔ k ∈ (c.closing :: c.path.walk.edges).toFinset
    have he' := congrArg Circuit.LabelledWalk.edges hsplit
    simp only [Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons] at he'
    rw [← he']
    simp only [newPath, Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons,
      List.mem_toFinset, List.mem_cons, List.mem_append]
    aesop

end LargeFugacity.BlockArcs
