module

public import LargeFugacity.Roadmap
public import ForestCorrelations.Forest.Insertion

/-!
# Ordered labelled paths and cycles

The witnesses in this file retain the order of both vertices and labels.  A
simple cycle is presented as a simple path together with one closing label;
this normalization is convenient when deleting an edge from a circuit.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.Circuit

open ForestCorrelations List
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} (G : Network V E)

/-- An ordered walk in a labelled network. -/
inductive LabelledWalk (G : Network V E) : V → V → Type (max u v) where
  | nil (x : V) : LabelledWalk G x x
  | cons {x y z : V} (e : E) (h : Link G e x y) (p : LabelledWalk G y z) :
      LabelledWalk G x z

namespace LabelledWalk

variable {G : Network V E}

/-- The ordered list of traversed labels. -/
def edges : {x y : V} → LabelledWalk G x y → List E
  | _, _, .nil _ => []
  | _, _, .cons e _ p => e :: p.edges

/-- The ordered list of visited vertices, including both endpoints. -/
def support : {x y : V} → LabelledWalk G x y → List V
  | _, _, .nil x => [x]
  | x, _, .cons _ _ p => x :: p.support

/-- The labels used by a walk, without their order. -/
def labelFinset {x y : V} (p : LabelledWalk G x y) : Finset E := p.edges.toFinset

@[simp] theorem edges_nil (x : V) : (LabelledWalk.nil (G := G) x).edges = [] := rfl

@[simp] theorem edges_cons {x y z : V} (e : E) (h : Link G e x y)
    (p : LabelledWalk G y z) : (LabelledWalk.cons e h p).edges = e :: p.edges := rfl

@[simp] theorem support_nil (x : V) : (LabelledWalk.nil (G := G) x).support = [x] := rfl

@[simp] theorem support_cons {x y z : V} (e : E) (h : Link G e x y)
    (p : LabelledWalk G y z) :
    (LabelledWalk.cons e h p).support = x :: p.support := rfl

/-- Concatenation of ordered labelled walks. -/
def append : {x y z : V} → LabelledWalk G x y → LabelledWalk G y z → LabelledWalk G x z
  | _, _, _, .nil _, q => q
  | _, _, _, .cons e h p, q => .cons e h (p.append q)

@[simp] theorem edges_append {x y z : V} (p : LabelledWalk G x y)
    (q : LabelledWalk G y z) : (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [append, ih]

/-- Reversal of an ordered labelled walk. -/
def reverse : {x y : V} → LabelledWalk G x y → LabelledWalk G y x
  | _, _, .nil x => .nil x
  | _, _, .cons e h p => p.reverse.append (.cons e (Or.symm h) (.nil _))

@[simp] theorem edges_reverse {x y : V} (p : LabelledWalk G x y) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih =>
      simp [reverse, ih, edges_cons]
      rfl

theorem start_mem_support {x y : V} (p : LabelledWalk G x y) : x ∈ p.support := by
  cases p <;> simp

theorem mem_support_of_mem_edges {x y : V} {p : LabelledWalk G x y} {e : E}
    (he : e ∈ p.edges) : G.src e ∈ p.support ∧ G.dst e ∈ p.support := by
  induction p with
  | nil => simp at he
  | @cons x y z f hf p ih =>
      simp only [edges_cons, List.mem_cons] at he
      rcases he with rfl | he
      · have hy := start_mem_support p
        have hx : x ∈ (LabelledWalk.cons e hf p).support := start_mem_support _
        have hy' : y ∈ (LabelledWalk.cons e hf p).support := by
          rw [support_cons]
          exact List.mem_cons_of_mem _ hy
        have hf' := hf
        rcases hf' with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact ⟨hs.symm ▸ hx, hd.symm ▸ hy'⟩
        · exact ⟨hs.symm ▸ hy', hd.symm ▸ hx⟩
      · obtain ⟨hs, hd⟩ := ih he
        exact ⟨List.mem_cons_of_mem _ hs, List.mem_cons_of_mem _ hd⟩

theorem end_mem_support {x y : V} (p : LabelledWalk G x y) : y ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

theorem edges_nodup_of_support_nodup {x y : V} {p : LabelledWalk G x y}
    (hp : p.support.Nodup) : p.edges.Nodup := by
  induction p with
  | nil => simp
  | @cons x y z e he p ih =>
      rw [LabelledWalk.support_cons, List.nodup_cons] at hp
      rw [edges_cons, List.nodup_cons]
      refine ⟨?_, ih hp.2⟩
      intro hep
      obtain ⟨hs, hd⟩ := mem_support_of_mem_edges hep
      apply hp.1
      rcases he with ⟨hxs, hxd⟩ | ⟨hxs, hxd⟩
      · rwa [← hxs]
      · rwa [← hxd]

/-- Remove the initial segment ending at a specified visited vertex. -/
def dropUntil {y z : V} : ∀ (p : LabelledWalk G y z) (x : V),
    x ∈ p.support → LabelledWalk G x z
  | .nil y, x, h => by
      simp only [support_nil, List.mem_singleton] at h
      subst x
      exact .nil y
  | .cons e h p, x, hx =>
      if hxy : y = x then by
        subst x
        exact .cons e h p
      else
        dropUntil p x <| by
          simp only [support_cons, List.mem_cons] at hx
          exact hx.resolve_left (Ne.symm hxy)

theorem support_dropUntil_sublist {y z : V} (p : LabelledWalk G y z) {x : V}
    (hx : x ∈ p.support) : (p.dropUntil x hx).support <+ p.support := by
  induction p with
  | nil =>
      simp only [support_nil, List.mem_singleton] at hx
      subst x
      rfl
  | @cons y w z e he p ih =>
      simp only [dropUntil]
      split_ifs with h
      · subst x
        exact List.Sublist.refl _
      · exact (ih _).cons _

theorem edges_dropUntil_sublist {y z : V} (p : LabelledWalk G y z) {x : V}
    (hx : x ∈ p.support) : (p.dropUntil x hx).edges <+ p.edges := by
  induction p with
  | nil =>
      simp only [support_nil, List.mem_singleton] at hx
      subst x
      rfl
  | @cons y w z e he p ih =>
      simp only [dropUntil]
      split_ifs with h
      · subst x
        exact List.Sublist.refl _
      · exact (ih _).cons _

/-- Delete repeated-vertex excursions, retaining a subwalk with the same endpoints. -/
def bypass [DecidableEq V] {x y : V} : LabelledWalk G x y → LabelledWalk G x y
  | .nil x => .nil x
  | .cons e h p =>
      let q := p.bypass
      if hx : x ∈ q.support then q.dropUntil x hx else .cons e h q

theorem support_bypass_sublist [DecidableEq V] {x y : V} (p : LabelledWalk G x y) :
    p.bypass.support <+ p.support := by
  induction p with
  | nil => exact List.Sublist.refl _
  | @cons x w y e he p ih =>
      simp only [bypass]
      split_ifs with hx
      · exact (support_dropUntil_sublist _ hx).trans ih |>.cons _
      · exact ih.cons_cons _

theorem edges_bypass_sublist [DecidableEq V] {x y : V} (p : LabelledWalk G x y) :
    p.bypass.edges <+ p.edges := by
  induction p with
  | nil => exact List.Sublist.refl _
  | @cons x w y e he p ih =>
      simp only [bypass]
      split_ifs with hx
      · exact (edges_dropUntil_sublist _ hx).trans ih |>.cons _
      · exact ih.cons_cons _

theorem support_bypass_nodup [DecidableEq V] {x y : V} (p : LabelledWalk G x y) :
    p.bypass.support.Nodup := by
  induction p with
  | nil => simp [bypass]
  | @cons x w y e he p ih =>
      simp only [bypass]
      split_ifs with hx
      · exact (support_dropUntil_sublist _ hx).nodup ih
      · exact List.nodup_cons.mpr ⟨hx, ih⟩

/-- Convert an ordered labelled walk to KGW connectivity. -/
theorem toConn {x y : V} (p : LabelledWalk G x y) : Conn G p.labelFinset x y := by
  induction p with
  | nil => exact conn_refl G _ _
  | @cons x y z e he p ih =>
      refine conn_trans G (Relation.EqvGen.rel _ _ ⟨e, ?_, he⟩) (conn_mono G ?_ ih)
      · simp [labelFinset]
      · intro f hf
        simp only [labelFinset, edges_cons, List.mem_toFinset, List.mem_cons] at hf ⊢
        exact Or.inr hf

/-- A walk without labels has equal endpoints. -/
theorem start_eq_end_of_edges_eq_nil {x y : V} (p : LabelledWalk G x y)
    (hp : p.edges = []) : x = y := by
  cases p with
  | nil => rfl
  | cons e he p => simp at hp

/-- A labelled edge never links a vertex to itself. -/
theorem Link.ne {x y : V} {e : E} (h : Link G e x y) : x ≠ y := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [← hs, ← hd]
    exact G.loopless e
  · rw [← hs, ← hd]
    exact (G.loopless e).symm

end LabelledWalk

/-- A walk with no repeated vertex or label, all of whose labels lie in `S`. -/
structure LabelledPath (G : Network V E) (S : Finset E) (x y : V) where
  walk : LabelledWalk G x y
  vertices_nodup : walk.support.Nodup
  labels_nodup : walk.edges.Nodup
  labels_subset : ∀ e ∈ walk.edges, e ∈ S

namespace LabelledPath

variable {G : Network V E} {S : Finset E} {x y : V}

/-- The unordered label set of a simple labelled path. -/
def labelFinset (p : LabelledPath G S x y) : Finset E := p.walk.labelFinset

/-- Connect the endpoints of a simple labelled path. -/
theorem toConn (p : LabelledPath G S x y) : Conn G S x y := by
  apply conn_mono G (F := p.walk.labelFinset) (F' := S) ?_ p.walk.toConn
  intro e he
  exact p.labels_subset e (List.mem_toFinset.mp he)

@[simp] theorem card_labelFinset (p : LabelledPath G S x y) :
    p.labelFinset.card = p.walk.edges.length :=
  List.toFinset_card_of_nodup p.labels_nodup

end LabelledPath

/-- Every KGW connection contains an ordered labelled walk on the same finite label set. -/
theorem exists_walk_of_conn {S : Finset E} {x y : V} (h : Conn G S x y) :
    ∃ p : LabelledWalk G x y, ∀ e ∈ p.edges, e ∈ S := by
  induction h with
  | rel a b h =>
      obtain ⟨e, he, hlink⟩ := h
      exact ⟨.cons e hlink (.nil _), by simpa using he⟩
  | refl x => exact ⟨LabelledWalk.nil (G := G) x, by simp⟩
  | symm _ _ _ ih =>
      obtain ⟨p, hp⟩ := ih
      exact ⟨p.reverse, by simpa using hp⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨p, hp⟩ := ih₁
      obtain ⟨q, hq⟩ := ih₂
      exact ⟨p.append q, by simpa using fun e he => (List.mem_append.mp he).elim (hp e) (hq e)⟩

/-- A KGW connection is exactly a simple labelled path on the supplied labels. -/
theorem conn_iff_exists_labelledPath {S : Finset E} {x y : V} :
    Conn G S x y ↔ Nonempty (LabelledPath G S x y) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_conn G h
    let q := p.bypass
    have hqedges : q.edges.Nodup := LabelledWalk.edges_nodup_of_support_nodup
      (LabelledWalk.support_bypass_nodup p)
    exact ⟨{
      walk := q
      vertices_nodup := LabelledWalk.support_bypass_nodup p
      labels_nodup := hqedges
      labels_subset := fun e he => hp e ((LabelledWalk.edges_bypass_sublist p).subset he) }⟩
  · rintro ⟨p⟩
    exact p.toConn

/-- If two oriented links share their first endpoint, their second endpoints
are equal or one returns to the shared endpoint. -/
theorem link_eq_or_eq {x y z : V} {e : E}
    (hxy : Link G e x y) (hxz : Link G e x z) : z = y ∨ z = x := by
  rcases hxy with ⟨hs, hd⟩ | ⟨hs, hd⟩ <;>
    rcases hxz with ⟨hs', hd'⟩ | ⟨hs', hd'⟩
  all_goals
    first
    | exact Or.inl (hd'.symm.trans hd)
    | exact Or.inl (hs'.symm.trans hs)
    | exact (G.loopless e (hs.trans hd'.symm)).elim
    | exact Or.inr (hd'.symm.trans hd)

/-- Two simple walks with the same endpoints and nested label lists coincide. -/
theorem walk_eq_of_support_nodup_of_edges_subset {x y : V}
    (p : LabelledWalk G x y) (hp : p.support.Nodup)
    (q : LabelledWalk G x y) (hq : q.support.Nodup)
    (hpq : ∀ e ∈ q.edges, e ∈ p.edges) : q = p := by
  induction p with
  | nil =>
      cases q with
      | nil => rfl
      | cons e he q =>
          have hfalse : e ∈ ([] : List E) := hpq e (by simp)
          simp at hfalse
  | @cons x z y e he p ih =>
      cases q with
      | nil =>
          rw [LabelledWalk.support_cons, List.nodup_cons] at hp
          exact (hp.1 (by simpa using p.end_mem_support)).elim
      | @cons _ w _ f hf q =>
          have hfmem : f = e ∨ f ∈ p.edges := by
            have h := hpq f (by simp)
            exact List.mem_cons.mp h
          have hfe : f = e := by
            rcases hfmem with hfe | hfTail
            · exact hfe
            · exfalso
              rw [LabelledWalk.support_cons, List.nodup_cons] at hp
              apply hp.1
              obtain ⟨hs, hd⟩ := LabelledWalk.mem_support_of_mem_edges hfTail
              rcases hf with ⟨hxs, hxd⟩ | ⟨hxs, hxd⟩
              · rwa [← hxs]
              · rwa [← hxd]
          subst f
          have hwzy : w = z ∨ w = x := link_eq_or_eq G he hf
          have hwx : w ≠ x := by
            intro h
            subst w
            have hq' := hq
            rw [LabelledWalk.support_cons, List.nodup_cons] at hq'
            exact hq'.1 (LabelledWalk.start_mem_support q)
          have hwz : w = z := hwzy.resolve_right hwx
          subst w
          have hqedges := LabelledWalk.edges_nodup_of_support_nodup hq
          rw [LabelledWalk.support_cons, List.nodup_cons] at hp hq
          have hpqTail : ∀ g ∈ q.edges, g ∈ p.edges := by
            intro g hg
            have h := hpq g (by simp [hg])
            rcases List.mem_cons.mp h with hge | hgTail
            · exfalso
              exact (List.nodup_cons.mp hqedges).1 (hge ▸ hg)
            · exact hgTail
          rw [ih hp.2 q hq.2 hpqTail]

/-- Connectivity on labels from a walk preserves membership in its vertex support. -/
theorem conn_mem_support_iff_of_subset {x y : V} (p : LabelledWalk G x y)
    {S : Finset E} (hsub : S ⊆ p.labelFinset) {a b : V} (h : Conn G S a b) :
    a ∈ p.support ↔ b ∈ p.support := by
  induction h with
  | rel u v h =>
      obtain ⟨e, he, hlink⟩ := h
      have hep : e ∈ p.edges := List.mem_toFinset.mp (hsub he)
      obtain ⟨hs, hd⟩ := LabelledWalk.mem_support_of_mem_edges hep
      have hu : u ∈ p.support := by
        rcases hlink with ⟨hus, hud⟩ | ⟨hus, hud⟩
        · rwa [← hus]
        · rwa [← hud]
      have hv : v ∈ p.support := by
        rcases hlink with ⟨hus, hud⟩ | ⟨hus, hud⟩
        · rwa [← hud]
        · rwa [← hus]
      exact iff_of_true hu hv
  | refl u => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Every subfamily of a forest is a forest. -/
theorem isForest_of_subset {F K : Finset E} (hsub : F ⊆ K) (hK : IsForest G K) :
    IsForest G F := by
  intro e he hbad
  apply hK e (hsub he)
  exact conn_mono G (fun f hf => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hf).1, hsub (Finset.mem_erase.mp hf).2⟩) hbad

/-- The labels of a vertex-simple walk form a forest. -/
theorem isForest_labelFinset_of_support_nodup {x y : V} (p : LabelledWalk G x y)
    (hp : p.support.Nodup) : IsForest G p.labelFinset := by
  induction p with
  | nil => simpa [LabelledWalk.labelFinset] using isForest_empty G
  | @cons x y z e he p ih =>
      have heNot : e ∉ p.edges :=
        (List.nodup_cons.mp (LabelledWalk.edges_nodup_of_support_nodup hp)).1
      rw [LabelledWalk.support_cons, List.nodup_cons] at hp
      have hy : y ∈ p.support := LabelledWalk.start_mem_support p
      have hconn : ¬ Conn G p.labelFinset (G.src e) (G.dst e) := by
        intro h
        have hiff := conn_mem_support_iff_of_subset G p (fun _ h => h) h
        rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact hp.1 ((show x ∈ p.support ↔ y ∈ p.support by
            simpa only [hs, hd] using hiff).mpr hy)
        · exact hp.1 ((show y ∈ p.support ↔ x ∈ p.support by
            simpa only [hs, hd] using hiff).mp hy)
      have hins : (LabelledWalk.cons e he p).labelFinset = insert e p.labelFinset := by
        simp [LabelledWalk.labelFinset]
      rw [hins]
      exact (isForest_insert_iff G (by simpa [LabelledWalk.labelFinset] using heNot)).mpr
        ⟨ih hp.2, hconn⟩

/-- A simple path and one distinct closing label.  The ordered cycle is
`closing :: path.walk.edges`; in particular, one label cannot be traversed twice. -/
structure SimpleCycle (G : Network V E) (S : Finset E) where
  start : V
  finish : V
  closing : E
  closing_mem : closing ∈ S
  closing_link : Link G closing start finish
  path : LabelledPath G S finish start
  closing_not_mem : closing ∉ path.walk.edges

namespace SimpleCycle

variable {G : Network V E} {S : Finset E}

/-- The ordered labels of a simple cycle. -/
def labels (c : SimpleCycle G S) : List E := c.closing :: c.path.walk.edges

/-- The unordered labels of a simple cycle. -/
def labelFinset (c : SimpleCycle G S) : Finset E := c.labels.toFinset

/-- The number of labels in a simple cycle. -/
def length (c : SimpleCycle G S) : ℕ := c.labels.length

@[simp] theorem labels_nodup (c : SimpleCycle G S) : c.labels.Nodup :=
  List.nodup_cons.mpr ⟨c.closing_not_mem, c.path.labels_nodup⟩

@[simp] theorem card_labelFinset (c : SimpleCycle G S) : c.labelFinset.card = c.length :=
  List.toFinset_card_of_nodup c.labels_nodup

@[simp] theorem length_eq (c : SimpleCycle G S) : c.length = c.path.walk.edges.length + 1 := rfl

/-- Every ordered cycle has at least two labels. -/
theorem two_le_length (c : SimpleCycle G S) : 2 ≤ c.length := by
  have hne : c.path.walk.edges ≠ [] := by
    intro hnil
    have heq : c.finish = c.start :=
      LabelledWalk.start_eq_end_of_edges_eq_nil c.path.walk hnil
    exact (LabelledWalk.Link.ne c.closing_link) heq.symm
  rw [length_eq]
  have := List.length_pos_of_ne_nil hne
  omega

/-- A simple cycle is not a forest: its path remains after erasing the closing label. -/
theorem not_isForest (c : SimpleCycle G S) : ¬ IsForest G c.labelFinset := by
  intro hforest
  apply hforest c.closing (by simp [labelFinset, labels])
  have hsubset : c.path.labelFinset ⊆ c.labelFinset.erase c.closing := by
    intro e he
    have he' : e ∈ c.path.walk.edges := by
      simpa [LabelledPath.labelFinset, LabelledWalk.labelFinset] using he
    apply Finset.mem_erase.mpr
    refine ⟨?_, ?_⟩
    · intro heq
      subst e
      exact c.closing_not_mem he'
    · simp [labelFinset, labels, he']
  have hconn := conn_mono G hsubset c.path.walk.toConn
  rcases c.closing_link with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · rw [hs, hd]
    exact conn_symm G hconn
  · rw [hs, hd]
    exact hconn

/-- Removing the closing label from a simple cycle leaves a forest. -/
theorem isForest_path (c : SimpleCycle G S) : IsForest G c.path.labelFinset :=
  isForest_labelFinset_of_support_nodup G c.path.walk c.path.vertices_nodup

/-- A finite label set is a circuit exactly when it is the label set of a simple cycle. -/
theorem isCircuit {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {S₀ : Finset E₀}
    (c : SimpleCycle G₀ S₀) : LargeFugacity.Circuit G₀ c.labelFinset := by
  refine ⟨c.not_isForest, ?_⟩
  intro T hT
  have hsubsetPath : T.erase c.closing ⊆ c.path.labelFinset := by
    intro e he
    have heT := Finset.mem_of_mem_erase he
    have heC := hT.subset heT
    have heList : e = c.closing ∨ e ∈ c.path.walk.edges := by
      simpa [labelFinset, labels] using heC
    have heClosing : e ≠ c.closing := (Finset.mem_erase.mp he).1
    have hePath := heList.resolve_left heClosing
    simpa [LabelledPath.labelFinset, LabelledWalk.labelFinset] using hePath
  by_cases hc : c.closing ∈ T
  · rw [← Finset.insert_erase hc]
    apply (isForest_insert_iff G₀ (Finset.notMem_erase _ _)).mpr
    refine ⟨isForest_of_subset G₀ hsubsetPath c.isForest_path, ?_⟩
    intro hconn
    have hconn' : Conn G₀ (T.erase c.closing) c.finish c.start := by
      have hlink := c.closing_link
      rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · rw [hs, hd] at hconn
        exact conn_symm G₀ hconn
      · rw [hs, hd] at hconn
        exact hconn
    obtain ⟨q⟩ := (conn_iff_exists_labelledPath G₀).mp hconn'
    have hqsub : ∀ e ∈ q.walk.edges, e ∈ c.path.walk.edges := by
      intro e he
      have heT := q.labels_subset e he
      have hePath := hsubsetPath heT
      simpa [LabelledPath.labelFinset, LabelledWalk.labelFinset] using hePath
    have hEq := walk_eq_of_support_nodup_of_edges_subset G₀ c.path.walk
      c.path.vertices_nodup q.walk q.vertices_nodup hqsub
    obtain ⟨g, hgC, hgT⟩ := Finset.exists_of_ssubset hT
    have hgList : g = c.closing ∨ g ∈ c.path.walk.edges := by
      simpa [labelFinset, labels] using hgC
    have hgClosing : g ≠ c.closing := by
      intro h
      subst g
      exact hgT hc
    have hgPath := hgList.resolve_left hgClosing
    have hgq : g ∈ q.walk.edges := by rw [hEq]; exact hgPath
    exact hgT (Finset.mem_of_mem_erase (q.labels_subset g hgq))
  · exact isForest_of_subset G₀ (fun e he => by
      have heC := hT.subset he
      have heList : e = c.closing ∨ e ∈ c.path.walk.edges := by
        simpa [labelFinset, labels] using heC
      have heClosing : e ≠ c.closing := by
        intro h
        subst e
        exact hc he
      have hePath := heList.resolve_left heClosing
      simpa [LabelledPath.labelFinset, LabelledWalk.labelFinset] using hePath) c.isForest_path

/-- The forward bridge from a minimal nonforest to an ordered simple cycle. -/
theorem exists_simpleCycle_of_circuit {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {S₀ : Finset E₀}
    (h : LargeFugacity.Circuit G₀ S₀) : ∃ c : SimpleCycle G₀ S₀, c.labelFinset = S₀ := by
  have hnon := h.1
  simp only [IsForest, not_forall, not_not] at hnon
  obtain ⟨e, heS, hconn⟩ := hnon
  obtain ⟨q⟩ := (conn_iff_exists_labelledPath G₀).mp hconn
  let c : SimpleCycle G₀ S₀ := {
    start := G₀.dst e
    finish := G₀.src e
    closing := e
    closing_mem := heS
    closing_link := Or.inr ⟨rfl, rfl⟩
    path := {
      walk := q.walk
      vertices_nodup := q.vertices_nodup
      labels_nodup := q.labels_nodup
      labels_subset := fun g hg => Finset.mem_of_mem_erase (q.labels_subset g hg) }
    closing_not_mem := fun heq => (Finset.mem_erase.mp (q.labels_subset e heq)).1 rfl }
  refine ⟨c, ?_⟩
  have hsub : c.labelFinset ⊆ S₀ := by
    intro g hg
    have hg' : g = e ∨ g ∈ q.walk.edges := by
      simpa [c, SimpleCycle.labelFinset, SimpleCycle.labels] using hg
    rcases hg' with rfl | hg'
    · exact heS
    · exact Finset.mem_of_mem_erase (q.labels_subset g hg')
  by_contra hne
  have hproper : c.labelFinset ⊂ S₀ := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  exact c.not_isForest (h.2 c.labelFinset hproper)

/-- The labelled cycle bridge for `LargeFugacity.Circuit`. -/
theorem circuit_iff_simpleCycle {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {S₀ : Finset E₀} :
    LargeFugacity.Circuit G₀ S₀ ↔ ∃ c : SimpleCycle G₀ S₀, c.labelFinset = S₀ := by
  constructor
  · exact exists_simpleCycle_of_circuit (G₀ := G₀)
  · rintro ⟨c, hc⟩
    rw [← hc]
    exact c.isCircuit

theorem link_symm {x y : V} {e : E} (h : Link G e x y) : Link G e y x := by
  rcases h with hxy | hyx
  · exact Or.inr hxy
  · exact Or.inl hyx

/-- Two distinct parallel labels form an ordered simple cycle of length two. -/
def parallelCycle {e f : E} (hef : e ≠ f)
    (hparallel : Link G f (G.src e) (G.dst e)) : SimpleCycle G {e, f} where
  start := G.src e
  finish := G.dst e
  closing := e
  closing_mem := by simp
  closing_link := Or.inl ⟨rfl, rfl⟩
  path := {
    walk := .cons f (link_symm hparallel) (.nil _)
    vertices_nodup := by simp [(G.loopless e).symm]
    labels_nodup := by simp
    labels_subset := by simp }
  closing_not_mem := by simp [hef]

@[simp] theorem parallelCycle_labelFinset {e f : E} (hef : e ≠ f)
    (hparallel : Link G f (G.src e) (G.dst e)) :
    (parallelCycle (G := G) hef hparallel).labelFinset = {e, f} := by
  simp [parallelCycle, SimpleCycle.labelFinset, SimpleCycle.labels]

@[simp] theorem parallelCycle_length {e f : E} (hef : e ≠ f)
    (hparallel : Link G f (G.src e) (G.dst e)) :
    (parallelCycle (G := G) hef hparallel).length = 2 := rfl

/-- A pair of distinct parallel labels is a two-edge circuit. -/
theorem circuit_pair_of_parallel {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {e f : E₀}
    (hef : e ≠ f) (hparallel : Link G₀ f (G₀.src e) (G₀.dst e)) :
    LargeFugacity.Circuit G₀ {e, f} := by
  simpa only [parallelCycle_labelFinset] using (parallelCycle (G := G₀) hef hparallel).isCircuit

/-- Parallel marked edges have endpoint distance zero, independently of orientation. -/
theorem endpointDist_zero_of_parallel {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {e f : E₀}
    (hparallel : Link G₀ f (G₀.src e) (G₀.dst e)) :
    LargeFugacity.EndpointDist G₀ e f 0 := by
  have hf : LargeFugacity.Incident G₀ f (G₀.src e) := by
    rcases hparallel with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl hs
    · exact Or.inr hd
  refine ⟨⟨∅, G₀.src e, G₀.src e, Or.inl rfl, hf, conn_refl G₀ _ _, rfl⟩, ?_⟩
  rintro k ⟨S, x, y, hx, hy, hconn, hk⟩
  exact Nat.zero_le k

/-- Every endpoint-distance value is a lower bound for any connecting label family. -/
theorem endpointDist_le_card {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {e f : E₀} {d : ℕ}
    (h : LargeFugacity.EndpointDist G₀ e f d) {S : Finset E₀} {x y : V₀}
    (hx : LargeFugacity.Incident G₀ e x) (hy : LargeFugacity.Incident G₀ f y)
    (hconn : Conn G₀ S x y) : d ≤ S.card :=
  h.2 ⟨S, x, y, hx, hy, hconn, rfl⟩

end SimpleCycle

/-- Canonical export of the labelled cycle bridge for the Roadmap definition. -/
theorem circuit_iff_simpleCycle {V E : Type} (G : Network V E) {S : Finset E} :
    LargeFugacity.Circuit G S ↔ ∃ c : SimpleCycle G S, c.labelFinset = S :=
  SimpleCycle.circuit_iff_simpleCycle

/-- Root-namespace form of the parallel-pair circuit theorem. -/
theorem circuit_pair_of_parallel {V E : Type} (G : Network V E) {e f : E}
    (hef : e ≠ f) (hparallel : Link G f (G.src e) (G.dst e)) :
    LargeFugacity.Circuit G {e, f} :=
  SimpleCycle.circuit_pair_of_parallel hef hparallel

/-- Root-namespace form of the parallel endpoint-distance theorem. -/
theorem endpointDist_zero_of_parallel {V E : Type} (G : Network V E) {e f : E}
    (hparallel : Link G f (G.src e) (G.dst e)) : LargeFugacity.EndpointDist G e f 0 :=
  SimpleCycle.endpointDist_zero_of_parallel hparallel

/-- Root-namespace form of the endpoint-distance lower bound. -/
theorem endpointDist_le_card {V E : Type} (G : Network V E) {e f : E} {d : ℕ}
    (h : LargeFugacity.EndpointDist G e f d) {S : Finset E} {x y : V}
    (hx : LargeFugacity.Incident G e x) (hy : LargeFugacity.Incident G f y)
    (hconn : Conn G S x y) : d ≤ S.card :=
  SimpleCycle.endpointDist_le_card h hx hy hconn

end LargeFugacity.Circuit

end
