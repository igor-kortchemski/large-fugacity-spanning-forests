module

public import LargeFugacity.BlockDistanceBase
public import LargeFugacity.LayerTransfer
import Mathlib.Tactic

/-!
# Sharp geometry of the layered network

The two straight rails and the two marked labels form a cycle through every
vertex of `LayerTransfer.layeredNetwork`.  A layer-index estimate shows that a
straight rail is also a shortest connection between the marked endpoint sets.
-/

set_option autoImplicit false

@[expose] public section

namespace LargeFugacity.SharpGeometry

open ForestCorrelations
open LargeFugacity LayerTransfer Circuit

/-- A vertex in the `n`-th boundary pair. -/
def point (k n : ℕ) (h : n ≤ k) (j : Fin 2) : LayerVertex k :=
  (⟨n, by omega⟩, j)

/-- The label on the straight rail on side `j`. -/
def railCode (j : Fin 2) : Fin 4 := if j = 0 then 0 else 3

/-- The next label on a straight rail. -/
def railEdge (k n : ℕ) (h : n < k) (j : Fin 2) : LayerEdge k :=
  Sum.inl (⟨n, h⟩, railCode j)

theorem railEdge_link (k n : ℕ) (h : n < k) (j : Fin 2)
    (hk : n + 1 ≤ k) :
    Link (layeredNetwork k) (railEdge k n h j) (point k n (by omega) j)
      (point k (n + 1) hk j) := by
  fin_cases j <;> exact Or.inl ⟨rfl, rfl⟩

/-- The walk from boundary pair `n` to the last pair along one straight rail;
`d` is the number of remaining layers. -/
def railWalk (k : ℕ) (j : Fin 2) : ∀ (d n : ℕ) (h : n + d = k),
    LabelledWalk (layeredNetwork k) (point k n (by omega) j) (Fin.last k, j)
  | 0, n, h => by
      cases h
      exact .nil _
  | d + 1, n, h => by
      have hn : n < k := by omega
      have hn' : n + 1 + d = k := by omega
      exact .cons (railEdge k n hn j) (railEdge_link k n hn j (by omega))
        (railWalk k j d (n + 1) hn')

/-- A straight rail from the first boundary pair to the last. -/
def straightRail (k : ℕ) (j : Fin 2) :
    LabelledWalk (layeredNetwork k) (0, j) (Fin.last k, j) :=
  railWalk k j k 0 (by omega)

@[simp] theorem edges_railWalk_length (k : ℕ) (j : Fin 2)
    (d n : ℕ) (h : n + d = k) : (railWalk k j d n h).edges.length = d := by
  induction d generalizing n with
  | zero =>
      have hn : n = k := by omega
      subst n
      rfl
  | succ d ih => simp [railWalk, ih]

@[simp] theorem edges_straightRail_length (k : ℕ) (j : Fin 2) :
    (straightRail k j).edges.length = k := by
  exact edges_railWalk_length k j k 0 (by omega)

theorem mem_railWalk_support_iff (k : ℕ) (j : Fin 2)
    (d n : ℕ) (h : n + d = k) (x : LayerVertex k) :
    x ∈ (railWalk k j d n h).support ↔
      n ≤ x.1.val ∧ x.1.val ≤ k ∧ x.2 = j := by
  induction d generalizing n with
  | zero =>
      have hn : n = k := by omega
      subst n
      have hp : (railWalk k j 0 k h).edges = [] :=
        List.length_eq_zero_iff.mp (edges_railWalk_length k j 0 k h)
      constructor
      · intro hx
        have hxstart := BlockDistanceBase.eq_start_of_mem_support_of_edges_eq_nil
          (railWalk k j 0 k h) hx hp
        rw [hxstart]
        exact ⟨le_rfl, le_rfl, rfl⟩
      · rintro ⟨hxk, hxk', hxj⟩
        have hxstart : x = point k k (by omega) j := by
          apply Prod.ext
          · exact Fin.ext (Nat.le_antisymm hxk' hxk)
          · exact hxj
        rw [hxstart]
        exact Circuit.LabelledWalk.start_mem_support _
  | succ d ih =>
      rw [railWalk]
      simp only [Circuit.LabelledWalk.support_cons, List.mem_cons]
      have hnk : n ≤ k := by omega
      rw [ih]
      constructor
      · rintro (rfl | ⟨hnx, hxk, hxj⟩)
        · exact ⟨le_rfl, hnk, rfl⟩
        · exact ⟨by omega, hxk, hxj⟩
      · rintro ⟨hnx, hxk, hxj⟩
        by_cases hxn : x.1.val = n
        · left
          apply Prod.ext
          · exact Fin.ext hxn
          · exact hxj
        · exact Or.inr ⟨by omega, hxk, hxj⟩

theorem railWalk_support_nodup (k : ℕ) (j : Fin 2)
    (d n : ℕ) (h : n + d = k) : (railWalk k j d n h).support.Nodup := by
  induction d generalizing n with
  | zero =>
      have hn : n = k := by omega
      subst n
      cases h
      rw [railWalk]
      exact List.nodup_singleton _
  | succ d ih =>
      rw [railWalk]
      simp only [Circuit.LabelledWalk.support_cons, List.nodup_cons]
      refine ⟨?_, ih (n + 1) (by omega)⟩
      intro hx
      have hx' := (mem_railWalk_support_iff k j d (n + 1) (by omega) _).1 hx
      simp only [point, Fin.val_mk] at hx'
      omega

@[simp] theorem straightRail_support_nodup (k : ℕ) (j : Fin 2) :
    (straightRail k j).support.Nodup := by
  exact railWalk_support_nodup k j k 0 (by omega)

theorem mem_railWalk_edges_inl (k : ℕ) (j : Fin 2)
    (d n : ℕ) (h : n + d = k) {g : LayerEdge k}
    (hg : g ∈ (railWalk k j d n h).edges) :
    ∃ (i : Fin k) (e : Fin 4), g = Sum.inl (i, e) := by
  induction d generalizing n with
  | zero =>
      have hn : n = k := by omega
      subst n
      cases h
      rw [railWalk] at hg
      change g ∈ ([] : List (LayerEdge k)) at hg
      simp at hg
  | succ d ih =>
      rw [railWalk] at hg
      simp only [Circuit.LabelledWalk.edges_cons, List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact ⟨⟨n, by omega⟩, railCode j, rfl⟩
      · exact ih (n + 1) (by omega) hg

/-- The path on one straight rail. -/
def straightPath (k : ℕ) (j : Fin 2) :
    LabelledPath (layeredNetwork k) Finset.univ (0, j) (Fin.last k, j) where
  walk := straightRail k j
  vertices_nodup := straightRail_support_nodup k j
  labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup
    (straightRail_support_nodup k j)
  labels_subset := by simp

/-- The two endpoint sets are at layer index zero and `k`. -/
theorem layer_eq_zero_of_incident_first {k : ℕ} {x : LayerVertex k}
    (hx : Incident (layeredNetwork k) (firstMark k) x) : x.1.val = 0 := by
  rcases hx with hx | hx <;> rw [← hx] <;> simp [firstMark, layeredNetwork]

theorem layer_eq_last_of_incident_last {k : ℕ} {x : LayerVertex k}
    (hx : Incident (layeredNetwork k) (lastMark k) x) : x.1.val = k := by
  rcases hx with hx | hx <;> rw [← hx] <;> simp [lastMark, layeredNetwork]

/-- Every edge changes the layer index by at most one. -/
theorem layer_le_of_link {k : ℕ} {e : LayerEdge k} {x y : LayerVertex k}
    (h : Link (layeredNetwork k) e x y) : y.1.val ≤ x.1.val + 1 := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst x <;> subst y
  all_goals rcases e with ⟨i, e⟩ | j
  all_goals simp [layeredNetwork]
  all_goals omega

theorem layer_le_add_edges_length {k : ℕ} {x y : LayerVertex k}
    (p : LabelledWalk (layeredNetwork k) x y) :
    y.1.val ≤ x.1.val + p.edges.length := by
  induction p with
  | nil => simp
  | cons e h p ih =>
      have hstep := layer_le_of_link h
      simp only [Circuit.LabelledWalk.edges_cons, List.length_cons]
      omega

/-- The endpoint distance in the even layered family is the number of layers. -/
theorem endpointDist_layeredNetwork (k : ℕ) :
    EndpointDist (layeredNetwork k) (firstMark k) (lastMark k) k := by
  rw [BlockDistanceBase.endpointDist_iff_shortest_path]
  refine ⟨Finset.univ, (0, 0), (Fin.last k, 0), straightPath k 0,
    Or.inl rfl, Or.inr rfl, edges_straightRail_length k 0, ?_⟩
  intro T a b q ha hb
  have ha0 := layer_eq_zero_of_incident_first ha
  have hbk := layer_eq_last_of_incident_last hb
  have hbound := layer_le_add_edges_length q.walk
  omega

theorem lastMark_link (k : ℕ) :
    Link (layeredNetwork k) (lastMark k) (Fin.last k, 1) (Fin.last k, 0) := by
  simp [Link, lastMark, layeredNetwork]

theorem firstMark_link (k : ℕ) :
    Link (layeredNetwork k) (firstMark k) (0, 0) (0, 1) := by
  simp [Link, firstMark, layeredNetwork]

/-- The arc complementary to the first marked label: the bottom rail, the last
marked label, and the reversed top rail. -/
def cycleArc (k : ℕ) :
    LabelledWalk (layeredNetwork k) (0, 1) (0, 0) :=
  (straightRail k 1).append
    (.cons (lastMark k) (lastMark_link k) (straightRail k 0).reverse)

theorem mem_straightRail_support (k : ℕ) (j : Fin 2) (x : LayerVertex k)
    (hx : x.2 = j) : x ∈ (straightRail k j).support := by
  exact (mem_railWalk_support_iff k j k 0 (by omega) x).2 ⟨Nat.zero_le _, by omega, hx⟩

theorem getLast_support {V E : Type*} {G : Network V E} {x y : V}
    (p : LabelledWalk G x y) : p.support.getLast (by cases p <;> simp) = y := by
  induction p with
  | nil => rfl
  | cons e h p ih =>
      cases p with
      | nil => rfl
      | cons f hf p => simpa using ih

theorem cycleArc_support_nodup (k : ℕ) : (cycleArc k).support.Nodup := by
  rw [cycleArc, Blocks.LabelledWalk.support_append,
    Circuit.LabelledWalk.support_cons, List.nodup_append']
  refine ⟨(List.dropLast_sublist _).nodup (straightRail_support_nodup k 1), ?_, ?_⟩
  · simp only [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro h
      have hrev : (Fin.last k, 1) ∈ (straightRail k 0).support.reverse := by
        simpa only [Blocks.LabelledWalk.support_reverse] using h
      have h' := (mem_railWalk_support_iff k 0 k 0 (by omega) _).1
        (List.mem_reverse.mp hrev)
      have hbad : (1 : Fin 2) = 0 := h'.2.2
      norm_num at hbad
    · have hrev : (straightRail k 0).reverse.support =
          (straightRail k 0).support.reverse := Blocks.LabelledWalk.support_reverse _
      rw [hrev, List.nodup_reverse]
      exact straightRail_support_nodup k 0
  · intro x hx hxq
    simp only [List.mem_cons, Blocks.LabelledWalk.support_reverse,
      List.mem_reverse] at hxq
    have hxside := (mem_railWalk_support_iff k 1 k 0 (by omega) x).1
      (List.mem_of_mem_dropLast hx)
    rcases hxq with rfl | hxq
    · have hlast : (Fin.last k, 1) =
        (straightRail k 1).support.getLast (List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support (straightRail k 1))) :=
        (getLast_support (straightRail k 1)).symm
      have hne := List.Pairwise.rel_dropLast_getLast
        (straightRail_support_nodup k 1) hx
      exact hne hlast
    · have hxside' := (mem_railWalk_support_iff k 0 k 0 (by omega) x).1 hxq
      have hbad : (1 : Fin 2) = 0 := hxside.2.2.symm.trans hxside'.2.2
      norm_num at hbad

theorem firstMark_not_mem_cycleArc (k : ℕ) :
    firstMark k ∉ (cycleArc k).edges := by
  rw [cycleArc]
  simp only [Circuit.LabelledWalk.edges_append, Circuit.LabelledWalk.edges_cons,
    Circuit.LabelledWalk.edges_reverse, List.mem_append, List.mem_cons,
    List.mem_reverse, not_or]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, e, hi⟩ := mem_railWalk_edges_inl k 1 k 0 (by omega) h
    simp [firstMark] at hi
  · simp [firstMark, lastMark]
  · intro h
    obtain ⟨i, e, hi⟩ := mem_railWalk_edges_inl k 0 k 0 (by omega) h
    simp [firstMark] at hi

/-- A cycle through both marked labels whose support contains every vertex. -/
def spanningCycle (k : ℕ) :
    SimpleCycle (layeredNetwork k) (firstMark k :: (cycleArc k).edges).toFinset where
  start := (0, 0)
  finish := (0, 1)
  closing := firstMark k
  closing_mem := by simp
  closing_link := firstMark_link k
  path := {
    walk := cycleArc k
    vertices_nodup := cycleArc_support_nodup k
    labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup
      (cycleArc_support_nodup k)
    labels_subset := by
      intro e he
      exact List.mem_toFinset.2 (List.mem_cons_of_mem _ he) }
  closing_not_mem := firstMark_not_mem_cycleArc k

@[simp] theorem firstMark_mem_spanningCycle (k : ℕ) :
    firstMark k ∈ (spanningCycle k).labelFinset := by
  simp [spanningCycle, SimpleCycle.labelFinset, SimpleCycle.labels]

@[simp] theorem lastMark_mem_spanningCycle (k : ℕ) :
    lastMark k ∈ (spanningCycle k).labelFinset := by
  simp [spanningCycle, SimpleCycle.labelFinset, SimpleCycle.labels, cycleArc]

@[simp] theorem spanningCycle_length (k : ℕ) :
    (spanningCycle k).length = 2 * (k + 1) := by
  simp [SimpleCycle.length_eq, spanningCycle, cycleArc, Nat.mul_add] ; omega

/-- Every vertex occurs in the support of the common marked cycle. -/
theorem mem_spanningCycle_support (k : ℕ) (x : LayerVertex k) :
    x ∈ (spanningCycle k).path.walk.support := by
  change x ∈ (cycleArc k).support
  rw [cycleArc, Blocks.LabelledWalk.support_append,
    Circuit.LabelledWalk.support_cons]
  simp only [List.mem_append, List.mem_cons, Blocks.LabelledWalk.support_reverse,
    List.mem_reverse]
  generalize hxj : x.2 = j
  fin_cases j
  · exact Or.inr (Or.inr (mem_straightRail_support k 0 x hxj))
  · by_cases hx : x ∈ (straightRail k 1).support.dropLast
    · exact Or.inl hx
    · right
      have hxrail := mem_straightRail_support k 1 x hxj
      have hxlast : x = (Fin.last k, 1) := by
        have hxget : x = (straightRail k 1).support.getLast
            (List.ne_nil_of_mem (Circuit.LabelledWalk.start_mem_support (straightRail k 1))) := by
          by_contra hne
          exact hx (List.mem_dropLast_of_mem_of_ne_getLast hxrail hne)
        exact hxget.trans (getLast_support (straightRail k 1))
      simp [hxlast]

/-- The marked labels of the layered network have a common cycle. -/
theorem commonCycle_layeredNetwork (k : ℕ) :
    CommonCycle (layeredNetwork k) (firstMark k) (lastMark k) :=
  ⟨(spanningCycle k).labelFinset, (spanningCycle k).isCircuit,
    firstMark_mem_spanningCycle k, lastMark_mem_spanningCycle k⟩

/-- The marked block contains exactly the `2 * (k + 1)` vertices. -/
theorem blockOrder_layeredNetwork (k : ℕ) :
    blockOrder (layeredNetwork k) (firstMark k) = 2 * (k + 1) := by
  classical
  apply Nat.le_antisymm
  · unfold blockOrder
    calc
      _ ≤ (Finset.univ : Finset (LayerVertex k)).card := Finset.card_le_univ _
      _ = 2 * (k + 1) := by simp [Nat.mul_comm]
  · rw [← spanningCycle_length k]
    exact BlockDistanceBase.cycle_length_le_blockOrder (spanningCycle k)
      (firstMark_mem_spanningCycle k)


/-- Vertices after adding one vertex on a path parallel to the first mark. -/
abbrev OddLayerVertex (k : ℕ) := LayerVertex k ⊕ Unit

/-- The old labels together with the two labels of the added path. -/
abbrev OddLayerEdge (k : ℕ) := LayerEdge k ⊕ Fin 2

/-- Add a two-edge path between the endpoints of the first marked label. -/
def oddLayeredNetwork (k : ℕ) : Network (OddLayerVertex k) (OddLayerEdge k) where
  src
    | Sum.inl e => Sum.inl ((layeredNetwork k).src e)
    | Sum.inr j => if j = 0 then Sum.inl (0, 0) else Sum.inr ()
  dst
    | Sum.inl e => Sum.inl ((layeredNetwork k).dst e)
    | Sum.inr j => if j = 0 then Sum.inr () else Sum.inl (0, 1)
  loopless := by
    rintro (e | j) h
    · exact (layeredNetwork k).loopless e (Sum.inl.inj h)
    · fin_cases j <;> simp at h

/-- Embed an old label in the network with the added path. -/
def oddLabel {k : ℕ} (e : LayerEdge k) : OddLayerEdge k := Sum.inl e

/-- The first marked label in the network with the added path. -/
def oddFirstMark (k : ℕ) : OddLayerEdge k := oddLabel (firstMark k)

/-- The last marked label in the network with the added path. -/
def oddLastMark (k : ℕ) : OddLayerEdge k := oddLabel (lastMark k)

theorem oddLabel_injective {k : ℕ} :
    Function.Injective (@oddLabel k) := fun _ _ h => Sum.inl.inj h

theorem map_link {k : ℕ} {e : LayerEdge k} {x y : LayerVertex k}
    (h : Link (layeredNetwork k) e x y) :
    Link (oddLayeredNetwork k) (oddLabel e) (Sum.inl x) (Sum.inl y) := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst x <;> subst y
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

/-- Embed an old walk in the network with the added path. -/
def mapWalk {k : ℕ} {x y : LayerVertex k}
    (p : LabelledWalk (layeredNetwork k) x y) :
    LabelledWalk (oddLayeredNetwork k) (Sum.inl x) (Sum.inl y) :=
  match p with
  | .nil _ => .nil _
  | .cons e h p => .cons (oddLabel e) (map_link h) (mapWalk p)

@[simp] theorem edges_mapWalk {k : ℕ} {x y : LayerVertex k}
    (p : LabelledWalk (layeredNetwork k) x y) :
    (mapWalk p).edges = p.edges.map oddLabel := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapWalk, ih]

@[simp] theorem support_mapWalk {k : ℕ} {x y : LayerVertex k}
    (p : LabelledWalk (layeredNetwork k) x y) :
    (mapWalk p).support = p.support.map (Sum.inl : LayerVertex k → OddLayerVertex k) := by
  induction p with
  | nil => rfl
  | cons e h p ih => simp [mapWalk, ih]

theorem mapWalk_support_nodup {k : ℕ} {x y : LayerVertex k}
    (p : LabelledWalk (layeredNetwork k) x y) (hp : p.support.Nodup) :
    (mapWalk p).support.Nodup := by
  rw [support_mapWalk]
  exact hp.map (fun _ _ h => Sum.inl.inj h)

/-- The path on an old straight rail in the network with the added path. -/
def oddStraightPath (k : ℕ) (j : Fin 2) :
    LabelledPath (oddLayeredNetwork k) Finset.univ (Sum.inl (0, j))
      (Sum.inl (Fin.last k, j)) where
  walk := mapWalk (straightRail k j)
  vertices_nodup := mapWalk_support_nodup _ (straightRail_support_nodup k j)
  labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup
    (mapWalk_support_nodup _ (straightRail_support_nodup k j))
  labels_subset := by simp

@[simp] theorem edges_oddStraightPath_length (k : ℕ) (j : Fin 2) :
    (oddStraightPath k j).walk.edges.length = k := by
  simp [oddStraightPath]

/-- Layer index on the extended vertex type; the added vertex lies at zero. -/
def oddLayerIndex {k : ℕ} : OddLayerVertex k → ℕ
  | Sum.inl x => x.1.val
  | Sum.inr _ => 0

/-- The layer-index bound also holds after adding the extra vertex. -/
theorem odd_layer_le_add_edges_length {k : ℕ} {x y : OddLayerVertex k}
    (p : LabelledWalk (oddLayeredNetwork k) x y) :
    oddLayerIndex y ≤
      oddLayerIndex x + p.edges.length := by
  have hstep : ∀ {e : OddLayerEdge k} {x y : OddLayerVertex k},
      Link (oddLayeredNetwork k) e x y →
        oddLayerIndex y ≤
        oddLayerIndex x + 1 := by
    intro e x y h
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst x <;> subst y
    all_goals rcases e with e | j
    · exact layer_le_of_link (Or.inl ⟨rfl, rfl⟩)
    · fin_cases j <;> simp [oddLayeredNetwork, oddLayerIndex]
    · exact layer_le_of_link (Or.inr ⟨rfl, rfl⟩)
    · fin_cases j <;> simp [oddLayeredNetwork, oddLayerIndex]
  induction p with
  | nil => simp
  | cons e h p ih =>
      have hs := hstep h
      simp only [Circuit.LabelledWalk.edges_cons, List.length_cons]
      omega

/-- The odd-vertex embedding does not change the marked endpoint distance. -/
theorem endpointDist_oddLayeredNetwork (k : ℕ) :
    EndpointDist (oddLayeredNetwork k) (oddFirstMark k) (oddLastMark k) k := by
  rw [BlockDistanceBase.endpointDist_iff_shortest_path]
  refine ⟨Finset.univ, Sum.inl (0, 0), Sum.inl (Fin.last k, 0), oddStraightPath k 0,
    Or.inl rfl, Or.inr rfl, edges_oddStraightPath_length k 0, ?_⟩
  intro T a b q ha hb
  have ha0 : oddLayerIndex a = 0 := by
    rcases a with a | u
    · apply layer_eq_zero_of_incident_first
      rcases ha with ha | ha
      · exact Or.inl (Sum.inl.inj ha)
      · exact Or.inr (Sum.inl.inj ha)
    · rcases ha with ha | ha <;> simp [oddFirstMark, oddLabel, oddLayeredNetwork] at ha
  have hbk : oddLayerIndex b = k := by
    rcases b with b | u
    · apply layer_eq_last_of_incident_last
      rcases hb with hb | hb
      · exact Or.inl (Sum.inl.inj hb)
      · exact Or.inr (Sum.inl.inj hb)
    · rcases hb with hb | hb <;> simp [oddLastMark, oddLabel, oddLayeredNetwork] at hb
  have hbound := odd_layer_le_add_edges_length q.walk
  rcases a with a | u <;> rcases b with b | v <;> simp only [oddLayerIndex] at ha0 hbk hbound <;> omega

/-- The even Hamiltonian marked cycle, embedded in the odd network. -/
def oddSpanningOldCycle (k : ℕ) :
    SimpleCycle (oddLayeredNetwork k)
      (oddFirstMark k :: (mapWalk (cycleArc k)).edges).toFinset where
  start := Sum.inl (0, 0)
  finish := Sum.inl (0, 1)
  closing := oddFirstMark k
  closing_mem := by simp
  closing_link := map_link (firstMark_link k)
  path := {
    walk := mapWalk (cycleArc k)
    vertices_nodup := mapWalk_support_nodup _ (cycleArc_support_nodup k)
    labels_nodup := Circuit.LabelledWalk.edges_nodup_of_support_nodup
      (mapWalk_support_nodup _ (cycleArc_support_nodup k))
    labels_subset := by
      intro e he
      exact List.mem_toFinset.2 (List.mem_cons_of_mem _ he) }
  closing_not_mem := by
    intro h
    rw [edges_mapWalk] at h
    obtain ⟨e, he, heq⟩ := List.mem_map.1 h
    have heq' : e = firstMark k := oddLabel_injective heq
    subst e
    exact firstMark_not_mem_cycleArc k he

@[simp] theorem oddFirstMark_mem_oddSpanningOldCycle (k : ℕ) :
    oddFirstMark k ∈ (oddSpanningOldCycle k).labelFinset := by
  simp [oddSpanningOldCycle, SimpleCycle.labelFinset, SimpleCycle.labels]

@[simp] theorem oddLastMark_mem_oddSpanningOldCycle (k : ℕ) :
    oddLastMark k ∈ (oddSpanningOldCycle k).labelFinset := by
  simp [oddSpanningOldCycle, SimpleCycle.labelFinset, SimpleCycle.labels,
    cycleArc, oddLastMark, oddLabel]

/-- The two marks still lie on a common cycle through every old vertex. -/
theorem commonCycle_oddLayeredNetwork (k : ℕ) :
    CommonCycle (oddLayeredNetwork k) (oddFirstMark k) (oddLastMark k) :=
  ⟨(oddSpanningOldCycle k).labelFinset, (oddSpanningOldCycle k).isCircuit,
    oddFirstMark_mem_oddSpanningOldCycle k, oddLastMark_mem_oddSpanningOldCycle k⟩

/-- Every original vertex occurs in the embedded common marked cycle. -/
theorem mem_oddSpanningOldCycle_support (k : ℕ) (x : LayerVertex k) :
    Sum.inl x ∈ (oddSpanningOldCycle k).path.walk.support := by
  change Sum.inl x ∈ (mapWalk (cycleArc k)).support
  rw [support_mapWalk]
  exact List.mem_map.2 ⟨x, mem_spanningCycle_support k x, rfl⟩

end LargeFugacity.SharpGeometry
