module

public import LargeFugacity.Blocks
import Mathlib.Tactic

/-!
# Endpoint distances and the vertex order of a block

The proofs here use only ordered paths and cycles.  No transitivity of the
common-cycle relation is needed.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.BlockDistanceBase

open ForestCorrelations List
open scoped Classical

variable {V E : Type} {G : Network V E}

open Circuit Blocks

/-- The endpoint distance is exactly the length of a shortest simple labelled
path between the two endpoint sets.  The nil path covers distance zero. -/
theorem endpointDist_iff_shortest_path {e f : E} {d : ℕ} :
    LargeFugacity.EndpointDist G e f d ↔
      ∃ (S : Finset E) (x y : V) (p : LabelledPath G S x y),
        LargeFugacity.Incident G e x ∧ LargeFugacity.Incident G f y ∧ p.walk.edges.length = d ∧
        ∀ (T : Finset E) (a b : V) (q : LabelledPath G T a b),
          LargeFugacity.Incident G e a → LargeFugacity.Incident G f b → d ≤ q.walk.edges.length := by
  constructor
  · rintro ⟨⟨S, x, y, hx, hy, hconn, hcard⟩, hleast⟩
    obtain ⟨p⟩ := (conn_iff_exists_labelledPath G).mp hconn
    have hsub : p.labelFinset ⊆ S := by
      intro g hg
      exact p.labels_subset g (List.mem_toFinset.mp hg)
    have hlen_le : p.walk.edges.length ≤ d := by
      rw [← p.card_labelFinset, ← hcard]
      exact Finset.card_le_card hsub
    have hd_le : d ≤ p.walk.edges.length := by
      have hmem : p.walk.edges.length ∈ {k | ∃ (T : Finset E) (a b : V),
          LargeFugacity.Incident G e a ∧ LargeFugacity.Incident G f b ∧ Conn G T a b ∧ T.card = k} := by
        refine ⟨p.labelFinset, x, y, hx, hy, p.walk.toConn, p.card_labelFinset⟩
      exact hleast hmem
    have hlen : p.walk.edges.length = d := Nat.le_antisymm hlen_le hd_le
    refine ⟨S, x, y, p, hx, hy, hlen, ?_⟩
    intro T a b q ha hb
    have hmem : q.walk.edges.length ∈ {k | ∃ (U : Finset E) (u v : V),
        LargeFugacity.Incident G e u ∧ LargeFugacity.Incident G f v ∧ Conn G U u v ∧ U.card = k} := by
      refine ⟨q.labelFinset, a, b, ha, hb, q.walk.toConn, q.card_labelFinset⟩
    exact hleast hmem
  · rintro ⟨S, x, y, p, hx, hy, hlen, hshort⟩
    constructor
    · exact ⟨p.labelFinset, x, y, hx, hy, p.walk.toConn, p.card_labelFinset.trans hlen⟩
    · rintro k ⟨T, a, b, ha, hb, hconn, hcard⟩
      obtain ⟨q⟩ := (conn_iff_exists_labelledPath G).mp hconn
      calc
        d ≤ q.walk.edges.length := hshort T a b q ha hb
        _ = q.labelFinset.card := q.card_labelFinset.symm
        _ ≤ T.card := Finset.card_le_card (by
          intro g hg
          exact q.labels_subset g (List.mem_toFinset.mp hg))
        _ = k := hcard

/-- Distance zero says precisely that the two marks have a common endpoint. -/
theorem endpointDist_zero_iff {e f : E} :
    LargeFugacity.EndpointDist G e f 0 ↔ ∃ x : V, LargeFugacity.Incident G e x ∧ LargeFugacity.Incident G f x := by
  rw [endpointDist_iff_shortest_path]
  constructor
  · rintro ⟨S, x, y, p, hx, hy, hlen, _⟩
    have hxy : x = y := LabelledWalk.start_eq_end_of_edges_eq_nil p.walk (List.length_eq_zero_iff.mp hlen)
    exact ⟨x, hx, hxy ▸ hy⟩
  · rintro ⟨x, hxe, hxf⟩
    let p : LabelledPath G ∅ x x := {
      walk := .nil x
      vertices_nodup := by simp
      labels_nodup := by simp
      labels_subset := by simp }
    refine ⟨∅, x, x, p, hxe, hxf, rfl, ?_⟩
    intro T a b q _ _
    exact Nat.zero_le q.walk.edges.length

/-- Reverse a simple labelled path. -/
def reversePath {S : Finset E} {x y : V} (p : LabelledPath G S x y) :
    LabelledPath G S y x where
  walk := p.walk.reverse
  vertices_nodup := by
    simpa only [Blocks.LabelledWalk.support_reverse, List.nodup_reverse] using p.vertices_nodup
  labels_nodup := by simpa only [LabelledWalk.edges_reverse, List.nodup_reverse] using p.labels_nodup
  labels_subset := by
    intro e he
    exact p.labels_subset e (by simpa only [LabelledWalk.edges_reverse, List.mem_reverse] using he)

@[simp] theorem edges_reversePath {S : Finset E} {x y : V} (p : LabelledPath G S x y) :
    (reversePath p).walk.edges = p.walk.edges.reverse :=
  LabelledWalk.edges_reverse p.walk

/-- Split a simple path at one of its labels into two simple paths. -/
theorem exists_simplePath_split_at_edge {S : Finset E} {x z : V}
    (p : LabelledPath G S x z) {g : E} (hg : g ∈ p.walk.edges) :
    ∃ (a b : V) (pre : LabelledPath G S x a) (h : Link G g a b)
      (post : LabelledPath G S b z),
      pre.walk.append (.cons g h post.walk) = p.walk := by
  obtain ⟨a, b, pre, hlink, post, hsplit⟩ :=
    Blocks.LabelledWalk.exists_split_at_edge p.walk hg
  have hpre_support : pre.support <+ p.walk.support := by
    rw [← hsplit]
    exact (Blocks.LabelledWalk.support_prefix_append pre (.cons g hlink post)).sublist
  have hpost_support : post.support <+ p.walk.support := by
    rw [← hsplit]
    exact (List.tail_sublist _).trans
      (Blocks.LabelledWalk.support_suffix_append pre (.cons g hlink post)).sublist
  have hpre_edges : pre.edges <+ p.walk.edges := by
    rw [← hsplit]
    simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons]
    exact (List.prefix_append pre.edges (g :: post.edges)).sublist
  have hpost_edges : post.edges <+ p.walk.edges := by
    rw [← hsplit]
    simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons]
    exact (List.tail_sublist (g :: post.edges)).trans
      (List.suffix_append pre.edges (g :: post.edges)).sublist
  refine ⟨a, b, {
    walk := pre
    vertices_nodup := p.vertices_nodup.sublist hpre_support
    labels_nodup := p.labels_nodup.sublist hpre_edges
    labels_subset := fun k hk => p.labels_subset k (hpre_edges.subset hk) }, hlink, {
    walk := post
    vertices_nodup := p.vertices_nodup.sublist hpost_support
    labels_nodup := p.labels_nodup.sublist hpost_edges
    labels_subset := fun k hk => p.labels_subset k (hpost_edges.subset hk) }, hsplit⟩

/-- The last vertex in a walk's support is its endpoint. -/
theorem getLast_support {x y : V} (p : LabelledWalk G x y) :
    p.support.getLast (by cases p <;> simp) = y := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
      cases p with
      | nil => rfl
      | cons f hf p => simpa using ih

/-- Rotate a cycle so that a prescribed label is its closing label. -/
theorem exists_cycle_with_closing {S : Finset E} (c : SimpleCycle G S)
    {f : E} (hf : f ∈ c.labelFinset) :
    ∃ (T : Finset E) (d : SimpleCycle G T),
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
      have hpre_ne : pre.support ≠ [] :=
        List.ne_nil_of_mem (LabelledWalk.start_mem_support pre)
      have hpost_ne : post.support ≠ [] :=
        List.ne_nil_of_mem (LabelledWalk.start_mem_support post)
      have hpre_last : pre.support.getLast hpre_ne = a := by
        simpa using getLast_support pre
      have hpost_last : post.support.getLast hpost_ne = c.start := by
        simpa using getLast_support post
      have hpre_drop : pre.support.dropLast ++ [a] = pre.support := by
        simpa [hpre_last] using List.dropLast_append_getLast hpre_ne
      have hpost_drop : post.support.dropLast ++ [c.start] = post.support := by
        simpa [hpost_last] using List.dropLast_append_getLast hpost_ne
      have hperm : newPath.support ~ c.path.walk.support := by
        dsimp [newPath]
        rw [Blocks.LabelledWalk.support_append, LabelledWalk.support_cons]
        calc
          _ = (post.support.dropLast ++ [c.start]) ++ pre.support := by
            simp only [List.append_assoc, List.singleton_append]
          _ = post.support ++ pre.support := by rw [hpost_drop]
          _ ~ pre.support ++ post.support := List.perm_append_comm
          _ = (pre.support.dropLast ++ [a]) ++ post.support := by rw [hpre_drop]
          _ = pre.support.dropLast ++ a :: post.support := by
            simp only [List.append_assoc, List.singleton_append]
          _ = c.path.walk.support := by
            rw [← hsplit, Blocks.LabelledWalk.support_append, LabelledWalk.support_cons]
      exact c.path.vertices_nodup.perm hperm.symm
    have he := congrArg LabelledWalk.edges hsplit
    have hrnodup := c.path.labels_nodup
    rw [← he] at hrnodup
    simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons] at hrnodup
    have hf_pre : f ∉ pre.edges := by
      intro h
      exact (List.nodup_append'.mp hrnodup).2.2 h (by simp)
    have hf_post : f ∉ post.edges := by
      exact (List.nodup_cons.mp (List.Nodup.of_append_right hrnodup)).1
    let d : SimpleCycle G c.labelFinset := {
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
        labels_nodup := LabelledWalk.edges_nodup_of_support_nodup hnew_support
        labels_subset := by
          intro k hk
          change k ∈ (c.closing :: c.path.walk.edges).toFinset
          simp only [List.mem_toFinset, List.mem_cons]
          simp only [newPath, LabelledWalk.edges_append, LabelledWalk.edges_cons,
            List.mem_append, List.mem_cons] at hk
          have he' := congrArg LabelledWalk.edges hsplit
          simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons] at he'
          rw [← he']
          simp only [List.mem_append, List.mem_cons]
          aesop }
      closing_not_mem := by
        simp only [newPath, LabelledWalk.edges_append, LabelledWalk.edges_cons,
          List.mem_append, List.mem_cons]
        push Not
        exact ⟨hf_post, hfc, hf_pre⟩ }
    refine ⟨c.labelFinset, d, rfl, ?_⟩
    apply Finset.ext
    intro k
    change k ∈ (f :: newPath.edges).toFinset ↔ k ∈ (c.closing :: c.path.walk.edges).toFinset
    have he' := congrArg LabelledWalk.edges hsplit
    simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons] at he'
    rw [← he']
    simp only [newPath, LabelledWalk.edges_append, LabelledWalk.edges_cons,
      List.mem_toFinset, List.mem_cons, List.mem_append]
    aesop


/-- The two endpoints of a link are incident with its label. -/
theorem incident_left_of_link {e : E} {x y : V} (h : Link G e x y) :
    LargeFugacity.Incident G e x := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact Or.inl hs
  · exact Or.inr hd

theorem incident_right_of_link {e : E} {x y : V} (h : Link G e x y) :
    LargeFugacity.Incident G e y := by
  rcases h with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact Or.inr hd
  · exact Or.inl hs

/-- A nonempty walk has an incident traversed label at every visited vertex. -/
theorem exists_incident_edge_of_mem_support {x y : V} (p : LabelledWalk G x y)
    {t : V} (ht : t ∈ p.support) (hne : p.edges ≠ []) :
    ∃ g ∈ p.edges, LargeFugacity.Incident G g t := by
  induction p generalizing t with
  | nil => simp at hne
  | @cons x w y e he p ih =>
      rw [LabelledWalk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact ⟨e, by simp, incident_left_of_link he⟩
      · by_cases hp : p.edges = []
        · cases p with
          | nil =>
              simp only [LabelledWalk.support_nil, List.mem_singleton] at ht
              subst t
              exact ⟨e, by simp, incident_right_of_link he⟩
          | cons f hf p => simp at hp
        · obtain ⟨g, hg, hi⟩ := ih ht hp
          exact ⟨g, by simp [hg], hi⟩

/-- A walk without edges has only its start vertex in its support. -/
theorem eq_start_of_mem_support_of_edges_eq_nil {x y : V} (p : LabelledWalk G x y)
    {t : V} (ht : t ∈ p.support) (hp : p.edges = []) : t = x := by
  cases p with
  | nil => simpa using ht
  | cons e he p => simp at hp

/-- Every vertex of a simple cycle is incident with one of its labels. -/
theorem exists_incident_label_of_mem_cycle_support {S : Finset E} (c : SimpleCycle G S)
    {t : V} (ht : t ∈ c.path.walk.support) :
    ∃ g ∈ c.labelFinset, LargeFugacity.Incident G g t := by
  by_cases hp : c.path.walk.edges = []
  · have hty : t = c.finish := eq_start_of_mem_support_of_edges_eq_nil c.path.walk ht hp
    subst t
    refine ⟨c.closing, ?_, incident_right_of_link c.closing_link⟩
    change c.closing ∈ (c.closing :: c.path.walk.edges).toFinset
    simp
  · obtain ⟨g, hg, hi⟩ := exists_incident_edge_of_mem_support c.path.walk ht hp
    refine ⟨g, ?_, hi⟩
    change g ∈ (c.closing :: c.path.walk.edges).toFinset
    simp [hg]

@[simp] theorem length_support {x y : V} (p : LabelledWalk G x y) :
    p.support.length = p.edges.length + 1 := by
  induction p with
  | nil => rfl
  | cons e he p ih => simp [ih]

/-- The number of vertices of a simple cycle is its number of labels. -/
theorem card_cycle_support {S : Finset E} (c : SimpleCycle G S) :
    c.path.walk.support.toFinset.card = c.length := by
  rw [List.toFinset_card_of_nodup c.path.vertices_nodup, length_support]
  rfl

/-- Every label on a cycle containing `e` is equal to `e` or shares a cycle
with `e`. -/
theorem eq_or_commonCycle_of_mem_cycle {S : Finset E} (c : SimpleCycle G S)
    {e g : E} (he : e ∈ c.labelFinset) (hg : g ∈ c.labelFinset) :
    g = e ∨ LargeFugacity.CommonCycle G e g := by
  by_cases hge : g = e
  · exact Or.inl hge
  · exact Or.inr ⟨c.labelFinset, c.isCircuit, he, hg⟩

/-- Every cycle vertex lies in the vertex carrier used by `blockOrder`. -/
theorem mem_blockOrder_of_mem_cycle_support [Fintype V] [Fintype E]
    {S : Finset E} (c : SimpleCycle G S) {e : E} (he : e ∈ c.labelFinset)
    {t : V} (ht : t ∈ c.path.walk.support) :
    t ∈ Finset.univ.filter fun x : V =>
      ∃ g, (g = e ∨ LargeFugacity.CommonCycle G e g) ∧ LargeFugacity.Incident G g x := by
  obtain ⟨g, hg, hi⟩ := exists_incident_label_of_mem_cycle_support c ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨g, eq_or_commonCycle_of_mem_cycle c he hg, hi⟩

/-- A cycle containing `e` has at most `blockOrder G e` vertices. -/
theorem cycle_length_le_blockOrder [Fintype V] [Fintype E]
    {S : Finset E} (c : SimpleCycle G S) {e : E} (he : e ∈ c.labelFinset) :
    c.length ≤ LargeFugacity.blockOrder G e := by
  rw [← card_cycle_support c]
  apply Finset.card_le_card
  intro t ht
  exact mem_blockOrder_of_mem_cycle_support c he (List.mem_toFinset.mp ht)

/-- After removing two distinct marked labels from a common cycle, one of the
two complementary paths gives a connection whose doubled length is at most
the cycle length minus two. -/
theorem exists_short_connection_of_mem_cycle {S : Finset E} (c : SimpleCycle G S)
    {e f : E} (hef : e ≠ f) (he : e ∈ c.labelFinset) (hf : f ∈ c.labelFinset) :
    ∃ (T : Finset E) (x y : V),
      LargeFugacity.Incident G e x ∧ LargeFugacity.Incident G f y ∧
      Conn G T x y ∧ 2 * T.card + 2 ≤ c.length := by
  obtain ⟨U, d, hdclosing, hdlabels⟩ := exists_cycle_with_closing c he
  have hfU : f ∈ d.labelFinset := by rw [hdlabels]; exact hf
  have hfpath : f ∈ d.path.walk.edges := by
    have hf' := hfU
    change f ∈ (d.closing :: d.path.walk.edges).toFinset at hf'
    simp only [List.mem_toFinset, List.mem_cons] at hf'
    exact hf'.resolve_left (by rw [hdclosing]; exact Ne.symm hef)
  obtain ⟨a, b, pre, hflink, post, hsplit⟩ :=
    exists_simplePath_split_at_edge d.path hfpath
  let left := reversePath pre
  have hlen_split : pre.walk.edges.length + post.walk.edges.length + 2 = d.length := by
    have hlen := congrArg (fun p : LabelledWalk G d.finish d.start => p.edges.length) hsplit
    simp only [LabelledWalk.edges_append, LabelledWalk.edges_cons, List.length_append,
      List.length_cons] at hlen
    change pre.walk.edges.length + post.walk.edges.length + 2 =
      d.path.walk.edges.length + 1
    omega
  have hlength : d.length = c.length := by
    calc
      d.length = d.labelFinset.card := d.card_labelFinset.symm
      _ = c.labelFinset.card := congrArg Finset.card hdlabels
      _ = c.length := c.card_labelFinset
  have htotal : 2 * pre.walk.edges.length + 2 ≤ c.length ∨
      2 * post.walk.edges.length + 2 ≤ c.length := by
    rw [← hlength]
    omega
  rcases htotal with hleft | hright
  · refine ⟨left.labelFinset, d.finish, a, ?_, ?_, conn_symm G left.walk.toConn, ?_⟩
    · exact incident_right_of_link (hdclosing ▸ d.closing_link)
    · exact incident_left_of_link hflink
    · have hcard : left.labelFinset.card = pre.walk.edges.length := by
        rw [LabelledPath.card_labelFinset]
        simp [left]
      rw [hcard]
      exact hleft
  · refine ⟨post.labelFinset, d.start, b, ?_, ?_, conn_symm G post.walk.toConn, ?_⟩
    · exact incident_left_of_link (hdclosing ▸ d.closing_link)
    · exact incident_right_of_link hflink
    · rw [LabelledPath.card_labelFinset]
      exact hright

/-- The second distance inequality for an arbitrary common simple cycle. -/
theorem two_mul_endpointDist_add_two_le_cycle_length {S : Finset E} (c : SimpleCycle G S)
    {e f : E} {k : ℕ} (hef : e ≠ f) (he : e ∈ c.labelFinset) (hf : f ∈ c.labelFinset)
    (hk : LargeFugacity.EndpointDist G e f k) :
    2 * k + 2 ≤ c.length := by
  obtain ⟨T, x, y, hx, hy, hconn, hT⟩ := exists_short_connection_of_mem_cycle c hef he hf
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Circuit.endpointDist_le_card G hk hx hy hconn)) 2) hT

/-- The distance inequality used by `OrderBound`. -/
theorem two_mul_endpointDist_add_two_le_blockOrder [Fintype V] [Fintype E]
    {e f : E} {k : ℕ} (hef : e ≠ f) (hcommon : LargeFugacity.CommonCycle G e f)
    (hk : LargeFugacity.EndpointDist G e f k) :
    2 * k + 2 ≤ LargeFugacity.blockOrder G e := by
  obtain ⟨S, hS, he, hf⟩ := hcommon
  obtain ⟨c, hc⟩ := (Circuit.circuit_iff_simpleCycle G).mp hS
  have he' : e ∈ c.labelFinset := by rw [hc]; exact he
  have hf' : f ∈ c.labelFinset := by rw [hc]; exact hf
  exact le_trans (two_mul_endpointDist_add_two_le_cycle_length c hef he' hf' hk)
    (cycle_length_le_blockOrder c he')

end LargeFugacity.BlockDistanceBase

end
