module

public import LargeFugacity.CubicSplice
public import Mathlib.Combinatorics.SimpleGraph.Girth

/-!
# Girth under splicing punctured graphs
-/

set_option autoImplicit false

@[expose] public section

namespace LargeFugacity.SpliceGirth

private noncomputable def leftHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) :
    (CubicSplice.splice G H v w e).induce {z | ∃ a, z = Sum.inl a} →g G where
  toFun z := (Classical.choose z.2).1
  map_rel' := by
    rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩ h
    have ha' := Classical.choose_spec (⟨Sum.inl a, ⟨a, rfl⟩⟩ :
      {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inl a}).2
    have hb' := Classical.choose_spec (⟨Sum.inl b, ⟨b, rfl⟩⟩ :
      {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inl a}).2
    rw [show (Classical.choose (⟨Sum.inl a, ⟨a, rfl⟩⟩ :
        {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inl a}).2).1 = a.1 from
      congrArg Subtype.val (Sum.inl.inj ha').symm]
    rw [show (Classical.choose (⟨Sum.inl b, ⟨b, rfl⟩⟩ :
        {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inl a}).2).1 = b.1 from
      congrArg Subtype.val (Sum.inl.inj hb').symm]
    exact h

private noncomputable def rightHom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) :
    (CubicSplice.splice G H v w e).induce {z | ∃ a, z = Sum.inr a} →g H where
  toFun z := (Classical.choose z.2).1
  map_rel' := by
    rintro ⟨x, a, rfl⟩ ⟨y, b, rfl⟩ h
    have ha' := Classical.choose_spec (⟨Sum.inr a, ⟨a, rfl⟩⟩ :
      {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inr a}).2
    have hb' := Classical.choose_spec (⟨Sum.inr b, ⟨b, rfl⟩⟩ :
      {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inr a}).2
    rw [show (Classical.choose (⟨Sum.inr a, ⟨a, rfl⟩⟩ :
        {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inr a}).2).1 = a.1 from
      congrArg Subtype.val (Sum.inr.inj ha').symm]
    rw [show (Classical.choose (⟨Sum.inr b, ⟨b, rfl⟩⟩ :
        {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inr a}).2).1 = b.1 from
      congrArg Subtype.val (Sum.inr.inj hb').symm]
    exact h

private theorem leftHom_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (z : {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inl a})
    (a : {x : V // x ≠ v}) (hz : z.1 = Sum.inl a) : leftHom e z = a.1 := by
  exact congrArg Subtype.val (Sum.inl.inj ((Classical.choose_spec z.2).symm.trans hz))

private theorem rightHom_apply {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (z : {z : CubicSplice.Vertex v w // ∃ a, z = Sum.inr a})
    (a : {y : W // y ≠ w}) (hz : z.1 = Sum.inr a) : rightHom e z = a.1 := by
  exact congrArg Subtype.val (Sum.inr.inj ((Classical.choose_spec z.2).symm.trans hz))

private theorem leftHom_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) :
    Function.Injective (leftHom e) := by
  intro x y hxy
  apply Subtype.ext
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  rw [leftHom_apply e x a ha, leftHom_apply e y b hb] at hxy
  rw [ha, hb]
  congr
  exact Subtype.ext hxy

private theorem rightHom_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) :
    Function.Injective (rightHom e) := by
  intro x y hxy
  apply Subtype.ext
  obtain ⟨a, ha⟩ := x.2
  obtain ⟨b, hb⟩ := y.2
  rw [rightHom_apply e x a ha, rightHom_apply e y b hb] at hxy
  rw [ha, hb]
  congr
  exact Subtype.ext hxy

private theorem exists_left_trail
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) {x y : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x y) (hq : q.IsTrail)
    (hmem : ∀ z ∈ q.support, ∃ c, z = Sum.inl c) {a b : {x : V // x ≠ v}}
    (hx : x = Sum.inl a) (hy : y = Sum.inl b) :
    ∃ p : G.Walk a.1 b.1, p.IsTrail ∧ p.length = q.length ∧ v ∉ p.support := by
  let q' := q.induce {z | ∃ c, z = Sum.inl c} hmem
  have heq : (q'.map (SimpleGraph.Embedding.induce _).toHom) = q := by
    dsimp only [q']
    apply SimpleGraph.Walk.map_induce
  have hq'trail : q'.IsTrail := by
    apply SimpleGraph.Walk.IsTrail.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    rw [heq]
    exact hq
  have hlen : q'.length = q.length := by
    calc
      q'.length = (q'.map (SimpleGraph.Embedding.induce _).toHom).length :=
        (SimpleGraph.Walk.length_map (p := q') (f := (SimpleGraph.Embedding.induce _).toHom)).symm
      _ = q.length := congrArg SimpleGraph.Walk.length heq
  have hstart : leftHom e ⟨x, hmem x q.start_mem_support⟩ = a.1 :=
    leftHom_apply e _ a hx
  have hend : leftHom e ⟨y, hmem y q.end_mem_support⟩ = b.1 :=
    leftHom_apply e _ b hy
  let p' := q'.map (leftHom e)
  refine ⟨(p'.copy hstart hend), ?_, ?_, ?_⟩
  · simpa only [p', SimpleGraph.Walk.isTrail_copy] using hq'trail.map (leftHom_injective e)
  · simp only [SimpleGraph.Walk.length_copy, p', SimpleGraph.Walk.length_map, hlen]
  · intro hmem'
    simp only [p', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hmem'
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem'
    obtain ⟨c, hc⟩ := z.2
    have hval := leftHom_apply e z c hc
    exact c.2 (hval.symm.trans hzv)

private theorem exists_right_trail
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) {x y : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x y) (hq : q.IsTrail)
    (hmem : ∀ z ∈ q.support, ∃ c, z = Sum.inr c) {a b : {y : W // y ≠ w}}
    (hx : x = Sum.inr a) (hy : y = Sum.inr b) :
    ∃ p : H.Walk a.1 b.1, p.IsTrail ∧ p.length = q.length ∧ w ∉ p.support := by
  let q' := q.induce {z | ∃ c, z = Sum.inr c} hmem
  have heq : (q'.map (SimpleGraph.Embedding.induce _).toHom) = q := by
    dsimp only [q']
    apply SimpleGraph.Walk.map_induce
  have hq'trail : q'.IsTrail := by
    apply SimpleGraph.Walk.IsTrail.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    rw [heq]
    exact hq
  have hlen : q'.length = q.length := by
    calc
      q'.length = (q'.map (SimpleGraph.Embedding.induce _).toHom).length :=
        (SimpleGraph.Walk.length_map (p := q') (f := (SimpleGraph.Embedding.induce _).toHom)).symm
      _ = q.length := congrArg SimpleGraph.Walk.length heq
  have hstart : rightHom e ⟨x, hmem x q.start_mem_support⟩ = a.1 :=
    rightHom_apply e _ a hx
  have hend : rightHom e ⟨y, hmem y q.end_mem_support⟩ = b.1 :=
    rightHom_apply e _ b hy
  let p' := q'.map (rightHom e)
  refine ⟨(p'.copy hstart hend), ?_, ?_, ?_⟩
  · simpa only [p', SimpleGraph.Walk.isTrail_copy] using hq'trail.map (rightHom_injective e)
  · simp only [SimpleGraph.Walk.length_copy, p', SimpleGraph.Walk.length_map, hlen]
  · intro hmem'
    simp only [p', SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map] at hmem'
    obtain ⟨z, hz, hzv⟩ := List.mem_map.mp hmem'
    obtain ⟨c, hc⟩ := z.2
    have hval := rightHom_apply e z c hc
    exact c.2 (hval.symm.trans hzv)

/-- The first position at which a Boolean list predicate holds. -/
private theorem first_true_index {α : Type*} (p : α → Bool) (l : List α)
    (h : ∃ x ∈ l, p x = true) :
    ∃ n, ∃ hn : n < l.length, p l[n] = true ∧
      ∀ m (hm : m < n), p l[m] = false := by
  have hn : l.findIdx p < l.length := List.findIdx_lt_length_of_exists h
  exact ⟨l.findIdx p, hn, List.findIdx_getElem,
    fun _ hm => List.not_of_lt_findIdx hm⟩

private def crossingPair {V W : Type*} {v : V} {w : W} :
    CubicSplice.Vertex v w → CubicSplice.Vertex v w → Bool
  | Sum.inl _, Sum.inl _ => false
  | Sum.inr _, Sum.inr _ => false
  | _, _ => true

private def crossing {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {v : V} {w : W} {e : G.neighborSet v ≃ H.neighborSet w}
    (d : (CubicSplice.splice G H v w e).Dart) : Bool :=
  crossingPair d.fst d.snd

private theorem left_support_of_not_crossing
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {e : G.neighborSet v ≃ H.neighborSet w} {x y : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x y) (hx : ∃ a, x = Sum.inl a)
    (hq : ∀ d ∈ q.darts, crossing d = false) :
    ∀ z ∈ q.support, ∃ a, z = Sum.inl a := by
  induction q with
  | @nil u =>
      intro z hz
      have hzu : z = u := by simpa using hz
      subst z
      exact hx
  | @cons x y z hxy q ih =>
      have hhead := hq ⟨(x, y), hxy⟩ (by simp)
      have hy : ∃ a, y = Sum.inl a := by
        rcases hx with ⟨a, rfl⟩
        cases y with
        | inl b => exact ⟨b, rfl⟩
        | inr b => simp [crossing, crossingPair] at hhead
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hx
      · exact ih hy (fun d hd => hq d (List.mem_cons_of_mem _ hd)) t ht

private theorem right_support_of_not_crossing
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {e : G.neighborSet v ≃ H.neighborSet w} {x y : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x y) (hx : ∃ b, x = Sum.inr b)
    (hq : ∀ d ∈ q.darts, crossing d = false) :
    ∀ z ∈ q.support, ∃ b, z = Sum.inr b := by
  induction q with
  | @nil u =>
      intro z hz
      have hzu : z = u := by simpa using hz
      subst z
      exact hx
  | @cons x y z hxy q ih =>
      have hhead := hq ⟨(x, y), hxy⟩ (by simp)
      have hy : ∃ b, y = Sum.inr b := by
        rcases hx with ⟨b, rfl⟩
        cases y with
        | inl a => simp [crossing, crossingPair] at hhead
        | inr c => exact ⟨c, rfl⟩
      intro t ht
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ht
      rcases ht with rfl | ht
      · exact hx
      · exact ih hy (fun d hd => hq d (List.mem_cons_of_mem _ hd)) t ht

private theorem idxOf_getVert_of_isCycle
    {V : Type*} {G : SimpleGraph V} [DecidableEq V] {x : V} {c : G.Walk x x}
    (hc : c.IsCycle) {i : ℕ} (hi : i < c.length) :
    c.support.idxOf (c.getVert i) = i := by
  have hlen : c.support.dropLast.length = c.length := by
    rw [List.length_dropLast, SimpleGraph.Walk.length_support]
    omega
  have hget : c.support.dropLast[i]'(by omega) = c.getVert i := by
    rw [List.getElem_dropLast]
    exact (c.getVert_eq_support_getElem hi.le).symm
  have hmem : c.getVert i ∈ c.support.dropLast := by
    rw [← hget]
    exact List.getElem_mem _
  rw [← (List.dropLast_prefix c.support).idxOf_eq_of_mem hmem, ← hget]
  exact hc.nodup_dropLast_support.idxOf_getElem _ _

private theorem getVert_one_rotate_getVert
    {V : Type*} {G : SimpleGraph V} [DecidableEq V] {x : V} {c : G.Walk x x}
    (hc : c.IsCycle) {i : ℕ} (hi : i < c.length)
    (hu : c.getVert i ∈ c.support) :
    (c.rotate (c.getVert i) hu).getVert 1 = c.getVert (i + 1) := by
  rw [SimpleGraph.Walk.rotate, SimpleGraph.Walk.getVert_append']
  split_ifs with h
  · rw [SimpleGraph.Walk.dropUntil_eq_drop, SimpleGraph.Walk.getVert_copy,
      SimpleGraph.Walk.drop_getVert, idxOf_getVert_of_isCycle (c := c) hc hi]
  · rw [SimpleGraph.Walk.length_dropUntil,
      idxOf_getVert_of_isCycle (c := c) hc hi] at h
    omega

private theorem normalized_cycle_of_left_right
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {e : G.neighborSet v ≃ H.neighborSet w} {x : CubicSplice.Vertex v w}
    (c : (CubicSplice.splice G H v w e).Walk x x) (hc : c.IsCycle)
    {i : ℕ} (hi : i < c.length) (a : {z : V // z ≠ v}) (b : {z : W // z ≠ w})
    (h0 : c.getVert i = Sum.inl a) (h1 : c.getVert (i + 1) = Sum.inr b) :
    ∃ (y : CubicSplice.Vertex v w) (d : (CubicSplice.splice G H v w e).Walk y y), d.IsCycle ∧
      d.length = c.length ∧ ∃ a' b', d.getVert 0 = Sum.inl a' ∧ d.getVert 1 = Sum.inr b' := by
  classical
  have hu : c.getVert i ∈ c.support := SimpleGraph.Walk.getVert_mem_support _ _
  refine ⟨c.getVert i, c.rotate (c.getVert i) hu, hc.rotate hu,
    SimpleGraph.Walk.length_rotate _ _ _, a, b, ?_, ?_⟩
  · simpa only [SimpleGraph.Walk.getVert_zero] using h0
  · exact (getVert_one_rotate_getVert (c := c) hc hi hu).trans h1

private theorem normalized_cycle_of_crossing
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {e : G.neighborSet v ≃ H.neighborSet w} {x : CubicSplice.Vertex v w}
    (c : (CubicSplice.splice G H v w e).Walk x x) (hc : c.IsCycle)
    {i : ℕ} (hi : i < c.darts.length) (hcross : crossing c.darts[i] = true) :
    ∃ (y : CubicSplice.Vertex v w) (d : (CubicSplice.splice G H v w e).Walk y y), d.IsCycle ∧
      d.length = c.length ∧ ∃ a b, d.getVert 0 = Sum.inl a ∧ d.getVert 1 = Sum.inr b := by
  have hi' : i < c.length := by simpa using hi
  rw [c.darts_getElem_eq_getVert i hi] at hcross
  change crossingPair (c.getVert i) (c.getVert (i + 1)) = true at hcross
  cases h0 : c.getVert i with
  | inl a =>
      cases h1 : c.getVert (i + 1) with
      | inl a' => simp [crossingPair, h0, h1] at hcross
      | inr b => exact normalized_cycle_of_left_right c hc hi' a b h0 h1
  | inr b =>
      cases h1 : c.getVert (i + 1) with
      | inl a =>
          let r := c.reverse
          let j := c.length - (i + 1)
          have hj : j < r.length := by simp only [r, j, SimpleGraph.Walk.length_reverse]; omega
          have hr0 : r.getVert j = Sum.inl a := by
            simp only [r, SimpleGraph.Walk.getVert_reverse]
            rw [show c.length - j = i + 1 by dsimp only [j]; omega]
            exact h1
          have hr1 : r.getVert (j + 1) = Sum.inr b := by
            simp only [r, SimpleGraph.Walk.getVert_reverse]
            rw [show c.length - (j + 1) = i by dsimp only [j]; omega]
            exact h0
          obtain ⟨y, d, hd, hlen, a', b', hd0, hd1⟩ :=
            normalized_cycle_of_left_right r hc.reverse hj a b hr0 hr1
          exact ⟨y, d, hd, by simpa only [r, SimpleGraph.Walk.length_reverse] using hlen,
            a', b', hd0, hd1⟩
      | inr b' => simp [crossingPair, h0, h1] at hcross

private theorem exists_left_cycle
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) {x : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x x) (hq : q.IsCycle)
    (hmem : ∀ z ∈ q.support, ∃ c, z = Sum.inl c) (a : {x : V // x ≠ v})
    (hx : x = Sum.inl a) :
    ∃ p : G.Walk a.1 a.1, p.IsCycle ∧ p.length = q.length := by
  let q' := q.induce {z | ∃ c, z = Sum.inl c} hmem
  have heq : (q'.map (SimpleGraph.Embedding.induce _).toHom) = q := by
    dsimp only [q']
    apply SimpleGraph.Walk.map_induce
  have hq'cycle : q'.IsCycle := by
    apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    rw [heq]
    exact hq
  have hlen : q'.length = q.length := by
    calc
      q'.length = (q'.map (SimpleGraph.Embedding.induce _).toHom).length :=
        (SimpleGraph.Walk.length_map (p := q') (f := (SimpleGraph.Embedding.induce _).toHom)).symm
      _ = q.length := congrArg SimpleGraph.Walk.length heq
  have hstart : leftHom e ⟨x, hmem x q.start_mem_support⟩ = a.1 :=
    leftHom_apply e _ a hx
  let p' := q'.map (leftHom e)
  refine ⟨(p'.copy hstart hstart), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_copy]
    exact hq'cycle.map (leftHom_injective e)
  · simp only [SimpleGraph.Walk.length_copy, p', SimpleGraph.Walk.length_map, hlen]

private theorem exists_right_cycle
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) {x : CubicSplice.Vertex v w}
    (q : (CubicSplice.splice G H v w e).Walk x x) (hq : q.IsCycle)
    (hmem : ∀ z ∈ q.support, ∃ c, z = Sum.inr c) (b : {y : W // y ≠ w})
    (hx : x = Sum.inr b) :
    ∃ p : H.Walk b.1 b.1, p.IsCycle ∧ p.length = q.length := by
  let q' := q.induce {z | ∃ c, z = Sum.inr c} hmem
  have heq : (q'.map (SimpleGraph.Embedding.induce _).toHom) = q := by
    dsimp only [q']
    apply SimpleGraph.Walk.map_induce
  have hq'cycle : q'.IsCycle := by
    apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    rw [heq]
    exact hq
  have hlen : q'.length = q.length := by
    calc
      q'.length = (q'.map (SimpleGraph.Embedding.induce _).toHom).length :=
        (SimpleGraph.Walk.length_map (p := q') (f := (SimpleGraph.Embedding.induce _).toHom)).symm
      _ = q.length := congrArg SimpleGraph.Walk.length heq
  have hstart : rightHom e ⟨x, hmem x q.start_mem_support⟩ = b.1 :=
    rightHom_apply e _ b hx
  let p' := q'.map (rightHom e)
  refine ⟨(p'.copy hstart hstart), ?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_copy]
    exact hq'cycle.map (rightHom_injective e)
  · simp only [SimpleGraph.Walk.length_copy, p', SimpleGraph.Walk.length_map, hlen]

/-- Closing a trail by two edges through a vertex absent from its support
adds exactly two edges to the lower girth bound. -/
theorem length_sub_two_le_of_isTrail_of_notMem_support
    {V : Type*} {G : SimpleGraph V} {g : ℕ} (hG : (g : ℕ∞) ≤ G.egirth)
    {v a b : V} (p : G.Walk a b) (hp : p.IsTrail)
    (hv : v ∉ p.support) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    g - 2 ≤ p.length := by
  have hva : s(v, a) ∉ p.edges := by
    intro hmem
    exact hv (p.fst_mem_support_of_mem_edges hmem)
  have hbv : s(b, v) ∉ p.edges := by
    intro hmem
    exact hv (p.snd_mem_support_of_mem_edges hmem)
  have hne : s(v, a) ≠ s(b, v) := by
    intro heq
    have hamem : a ∈ s(b, v) := by
      rw [← heq]
      simp
    have hor : a = b ∨ a = v := by simpa using hamem
    rcases hor with h | h
    · exact hab h
    · subst a
      exact G.loopless.irrefl v ha
  have hcons : (p.cons ha).IsTrail := hp.cons ha hva
  have hlast : s(b, v) ∉ (p.cons ha).edges := by
    simpa only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] using ⟨hne.symm, hbv⟩
  let q : G.Walk v v := (p.cons ha).concat hb.symm
  have hq : q.IsCircuit := by
    refine ⟨hcons.concat hb.symm hlast, ?_⟩
    intro hnil
    have hlen : q.length = 0 := hnil ▸ rfl
    simp only [q, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hlen
    omega
  have hlen := hG.trans hq.egirth_le_length
  simp only [q, SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons] at hlen
  apply Nat.sub_le_iff_le_add.mpr
  exact_mod_cast hlen

/-- The same lower bound for simple paths. -/
theorem length_sub_two_le_of_isPath_of_notMem_support
    {V : Type*} {G : SimpleGraph V} {g : ℕ} (hG : (g : ℕ∞) ≤ G.egirth)
    {v a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hv : v ∉ p.support) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    g - 2 ≤ p.length :=
  length_sub_two_le_of_isTrail_of_notMem_support hG p hp.isTrail hv ha hb hab

/-- A path between two terminals in the subgraph obtained by deleting `v`
has length at least `g - 2`. -/
theorem punctured_length_sub_two_le
    {V : Type*} {G : SimpleGraph V} {g : ℕ} (hG : (g : ℕ∞) ≤ G.egirth)
    {v : V} {a b : {x : V // x ≠ v}} (p : (G.induce {x | x ≠ v}).Walk a b)
    (hp : p.IsPath) (ha : G.Adj v a.1) (hb : G.Adj v b.1) (hab : a ≠ b) :
    g - 2 ≤ p.length := by
  let f : G.induce {x | x ≠ v} →g G := ⟨Subtype.val, fun h => h⟩
  have hv : v ∉ (p.map f).support := by
    intro hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hmem
    exact x.2 hxv
  have hlen := length_sub_two_le_of_isPath_of_notMem_support hG (p.map f)
    (hp.map Subtype.val_injective) hv ha hb (fun h => hab (Subtype.ext h))
  simpa using hlen

private theorem length_of_left_right_cycle
    {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {v : V} {w : W}
    {e : G.neighborSet v ≃ H.neighborSet w} {g : ℕ} (hH : (g : ℕ∞) ≤ H.egirth)
    {x : CubicSplice.Vertex v w} (c : (CubicSplice.splice G H v w e).Walk x x)
    (hc : c.IsCycle) (a : {z : V // z ≠ v}) (b : {z : W // z ≠ w})
    (h0 : c.getVert 0 = Sum.inl a) (h1 : c.getVert 1 = Sum.inr b) :
    g ≤ c.length := by
  classical
  have hpos : 0 < c.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp hc.not_nil
  have hx : x = Sum.inl a := by simpa only [← c.getVert_zero] using h0
  have hfirst : (CubicSplice.splice G H v w e).Adj (Sum.inl a) (Sum.inr b) := by
    have h := c.adj_snd hc.not_nil
    simpa only [← c.getVert_zero, h0, h1] using h
  have hb : H.Adj w b.1 := by
    have hfirst' := hfirst
    rcases hfirst' with ⟨ha, hbmatch⟩
    rw [hbmatch]
    exact (e ⟨a.1, ha⟩).2
  have hnext : ∃ d ∈ c.tail.darts, crossing d = true := by
    by_contra! hn
    have hright := right_support_of_not_crossing c.tail ⟨b, h1⟩
      (fun d hd => Bool.eq_false_of_ne_true (hn d hd))
    obtain ⟨b', hx'⟩ := hright x c.tail.end_mem_support
    rw [hx] at hx'
    simp at hx'
  obtain ⟨n, hn, hncross, hbefore⟩ := first_true_index crossing c.tail.darts hnext
  have hnlen : n < c.tail.length := by simpa using hn
  have hnedge : n + 1 < c.length := by
    rw [SimpleGraph.Walk.length_darts, SimpleGraph.Walk.length_tail] at hn
    omega
  let q := c.tail.take n
  have hqdarts : q.darts = c.tail.darts.take n := by
    simp only [q, SimpleGraph.Walk.darts_take]
  have hqnot : ∀ d ∈ q.darts, crossing d = false := by
    intro d hd
    rw [hqdarts, List.mem_take_iff_getElem] at hd
    obtain ⟨m, hm, hdm⟩ := hd
    rw [← hdm]
    exact hbefore m (by omega)
  have hqmem : ∀ z ∈ q.support, ∃ b, z = Sum.inr b :=
    right_support_of_not_crossing q ⟨b, h1⟩ hqnot
  obtain ⟨b', hb'q⟩ := hqmem _ q.end_mem_support
  have hEnd : c.getVert (n + 1) = Sum.inr b' := by
    simpa only [SimpleGraph.Walk.getVert_tail] using hb'q
  rw [c.tail.darts_getElem_eq_getVert n hn] at hncross
  simp only [SimpleGraph.Walk.getVert_tail] at hncross
  change crossingPair (c.getVert (n + 1)) (c.getVert (n + 1 + 1)) = true at hncross
  cases hsecond : c.getVert (n + 1 + 1) with
  | inr b'' => simp [crossingPair, hEnd, hsecond] at hncross
  | inl a' =>
      have hsecondAdj : (CubicSplice.splice G H v w e).Adj (Sum.inr b') (Sum.inl a') := by
        have h := c.adj_getVert_succ hnedge
        simpa only [hEnd, hsecond] using h
      have hb' : H.Adj w b'.1 := by
        have hsecondAdj' := hsecondAdj
        rcases hsecondAdj' with ⟨hb', _⟩
        exact hb'
      have hne : b ≠ b' := by
        intro hbb
        subst b'
        have haa : a = a' := CubicSplice.matched_left_unique G H e b hfirst hsecondAdj.symm
        have hlen0 : 0 < c.edges.length := by simpa using hpos
        have hlenN : n + 1 < c.edges.length := by simpa using hnedge
        have hedge : c.edges[0] = c.edges[n + 1] := by
          rw [SimpleGraph.Walk.getElem_edges hlen0, SimpleGraph.Walk.getElem_edges hlenN]
          simp only [h0, h1, hEnd, hsecond, ← haa, Sym2.eq_swap]
        have hidx := (hc.edges_nodup.getElem_inj_iff (i := 0) (j := n + 1)).mp hedge
        omega
      have hqpath : q.IsPath := hc.isPath_tail.take n
      obtain ⟨p, hp, hplen, hwmem⟩ := exists_right_trail e q hqpath.isTrail hqmem h1 hb'q
      have hqlen : q.length = n := by
        simp only [q, SimpleGraph.Walk.take_length, inf_eq_left]
        exact hnlen.le
      have hbound := length_sub_two_le_of_isTrail_of_notMem_support hH p hp hwmem hb hb'
        (fun h => hne (Subtype.ext h))
      rw [hplen, hqlen] at hbound
      have hg : g ≤ n + 2 := Nat.sub_le_iff_le_add.mp hbound
      omega

/-- Splicing along matched neighbours preserves a lower bound on graph girth. -/
theorem le_egirth_splice
    {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) {g : ℕ}
    (hG : (g : ℕ∞) ≤ G.egirth) (hH : (g : ℕ∞) ≤ H.egirth) :
    (g : ℕ∞) ≤ (CubicSplice.splice G H v w e).egirth := by
  classical
  rw [SimpleGraph.le_egirth]
  intro x c hc
  by_cases hleft : ∀ z ∈ c.support, ∃ a, z = Sum.inl a
  · obtain ⟨a, hx⟩ := hleft x c.start_mem_support
    obtain ⟨p, hp, hplen⟩ := exists_left_cycle e c hc hleft a hx
    simpa only [hplen] using hG.trans hp.egirth_le_length
  by_cases hright : ∀ z ∈ c.support, ∃ b, z = Sum.inr b
  · obtain ⟨b, hx⟩ := hright x c.start_mem_support
    obtain ⟨p, hp, hplen⟩ := exists_right_cycle e c hc hright b hx
    simpa only [hplen] using hH.trans hp.egirth_le_length
  have hcross : ∃ d ∈ c.darts, crossing d = true := by
    by_contra! hn
    have hn' : ∀ d ∈ c.darts, crossing d = false :=
      fun d hd => Bool.eq_false_of_ne_true (hn d hd)
    cases x with
    | inl a => exact hleft (left_support_of_not_crossing c ⟨a, rfl⟩ hn')
    | inr b => exact hright (right_support_of_not_crossing c ⟨b, rfl⟩ hn')
  obtain ⟨d, hd, hdcross⟩ := hcross
  obtain ⟨i, hi, hdi⟩ := List.mem_iff_getElem.mp hd
  rw [← hdi] at hdcross
  obtain ⟨y, c', hc', hlen, a, b, hc'0, hc'1⟩ :=
    normalized_cycle_of_crossing c hc hi hdcross
  have hbound := length_of_left_right_cycle hH c' hc' a b hc'0 hc'1
  have hbound' : (g : ℕ∞) ≤ (c'.length : ℕ) := by exact_mod_cast hbound
  simpa only [hlen] using hbound'

end LargeFugacity.SpliceGirth
