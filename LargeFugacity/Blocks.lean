module

public import LargeFugacity.Circuit
import Mathlib.Tactic

/-!
# Blocks of a labelled network

This file develops the ordered-path splice used to prove that lying on a common
simple cycle is transitive on distinct labels.  The explicit paths are useful
again when removing a vertex from a block.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.Blocks

open ForestCorrelations List
open scoped Classical

universe u v

variable {V : Type u} {E : Type v} {G : Network V E}

namespace LabelledWalk

open Circuit

variable {x y z : V}

@[simp] theorem support_append (p : LabelledWalk G x y) (q : LabelledWalk G y z) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  induction p with
  | nil => rfl
  | @cons x w y e h p ih =>
      cases p with
      | nil => rfl
      | cons f hf p =>
          simp only [Circuit.LabelledWalk.append, Circuit.LabelledWalk.support_cons] at ih ⊢
          rw [List.dropLast_cons_cons]
          simp only [List.cons_append, ih]

@[simp] theorem support_reverse (p : LabelledWalk G x y) :
    p.reverse.support = p.support.reverse := by
  induction p with
  | nil => rfl
  | @cons x w y e h p ih =>
      rw [Circuit.LabelledWalk.reverse, support_append, ih]
      change p.support.reverse.dropLast ++ [w, x] = (x :: p.support).reverse
      obtain ⟨l, hl⟩ : ∃ l, p.support = w :: l := by
        cases p <;> simp [Circuit.LabelledWalk.support]
      rw [hl]
      simp

/-- Remove the final segment beginning at a specified visited vertex. -/
def takeUntil {y z : V} : ∀ (p : LabelledWalk G y z) (x : V),
    x ∈ p.support → LabelledWalk G y x
  | .nil y, x, h => by
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at h
      subst x
      exact .nil y
  | .cons e h p, x, hx =>
      if hyx : y = x then by
        subst x
        exact .nil y
      else .cons e h (takeUntil p x <| by
        simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at hx
        exact hx.resolve_left (Ne.symm hyx))

theorem support_takeUntil_sublist {y z : V} (p : LabelledWalk G y z) {x : V}
    (hx : x ∈ p.support) : (takeUntil p x hx).support <+ p.support := by
  induction p with
  | nil =>
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at hx
      subst x
      rfl
  | @cons y w z e he p ih =>
      by_cases h : y = x
      · subst x
        simp [takeUntil]
      · simp only [takeUntil, h]
        exact (ih _).cons_cons _

theorem edges_takeUntil_sublist {y z : V} (p : LabelledWalk G y z) {x : V}
    (hx : x ∈ p.support) : (takeUntil p x hx).edges <+ p.edges := by
  induction p with
  | nil =>
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at hx
      subst x
      rfl
  | @cons y w z e he p ih =>
      by_cases h : y = x
      · subst x
        simp [takeUntil]
      · simp only [takeUntil, h]
        exact (ih _).cons_cons _

@[simp] theorem takeUntil_append_dropUntil {y z : V} (p : LabelledWalk G y z)
    {x : V} (hx : x ∈ p.support) :
    (takeUntil p x hx).append (p.dropUntil x hx) = p := by
  induction p with
  | nil =>
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at hx
      subst x
      rfl
  | @cons y w z e he p ih =>
      simp only [takeUntil, Circuit.LabelledWalk.dropUntil]
      split_ifs with h
      · subst x
        rfl
      · simp only [Circuit.LabelledWalk.append, ih]

@[simp] theorem edges_takeUntil_append_dropUntil {y z : V} (p : LabelledWalk G y z)
    {x : V} (hx : x ∈ p.support) :
    (takeUntil p x hx).edges ++ (p.dropUntil x hx).edges = p.edges := by
  have h := congrArg Circuit.LabelledWalk.edges (takeUntil_append_dropUntil p hx)
  simpa only [Circuit.LabelledWalk.edges_append] using h


/-- Split a walk at an occurrence of a label, retaining both ordered pieces. -/
theorem exists_split_at_edge {y z : V} (p : LabelledWalk G y z) {e : E}
    (he : e ∈ p.edges) :
    ∃ (a b : V) (pre : LabelledWalk G y a) (h : Link G e a b)
      (post : LabelledWalk G b z), pre.append (.cons e h post) = p := by
  induction p with
  | nil => simp at he
  | @cons y w z f hf p ih =>
      by_cases hfe : e = f
      · subst f
        exact ⟨y, w, .nil y, hf, p, rfl⟩
      · have he' : e ∈ p.edges := by
          simp only [Circuit.LabelledWalk.edges_cons, List.mem_cons] at he
          exact he.resolve_left hfe
        obtain ⟨a, b, pre, hlink, post, hsplit⟩ := ih he'
        exact ⟨a, b, .cons f hf pre, hlink, post, by
          simp only [Circuit.LabelledWalk.append, hsplit]⟩

/-- Select the first visited vertex lying in a specified list.  The selected
prefix has no other vertex in that list. -/
theorem exists_first_mem_support {y z : V} (p : LabelledWalk G y z) (A : List V)
    (h : ∃ t ∈ A, t ∈ p.support) :
    ∃ (a : V) (ha : a ∈ p.support), a ∈ A ∧
      ∀ t ∈ (takeUntil p a ha).support, t ∈ A → t = a := by
  induction p with
  | nil =>
      obtain ⟨t, htA, ht⟩ := h
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at ht
      subst t
      exact ⟨_, by simp, htA, by simp [takeUntil]⟩
  | @cons y w z e he p ih =>
      by_cases hy : y ∈ A
      · refine ⟨y, Circuit.LabelledWalk.start_mem_support _, hy, ?_⟩
        simp [takeUntil, hy]
      · obtain ⟨t, htA, ht⟩ := h
        have ht' : t ∈ p.support := by
          simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at ht
          exact ht.resolve_left (fun hty => hy (hty ▸ htA))
        obtain ⟨a, ha, haA, hfirst⟩ := ih ⟨t, htA, ht'⟩
        have hya : y ≠ a := by
          intro hya
          subst a
          exact hy haA
        have haFull : a ∈ (LabelledWalk.cons e he p).support := by simp [ha]
        refine ⟨a, haFull, haA, ?_⟩
        have htake : takeUntil (LabelledWalk.cons e he p) a haFull =
            .cons e he (takeUntil p a ha) := by
          simp only [takeUntil]
          split_ifs with h'
          · exact (hya h').elim
          · rfl
        rw [htake]
        simp only [Circuit.LabelledWalk.support_cons, List.mem_cons]
        intro t ht htA
        rcases ht with hty | ht
        · exact (hy (hty ▸ htA)).elim
        · exact hfirst t ht htA

/-- Select the last visited vertex lying in a specified list.  Simplicity of
the walk makes the selected suffix meet the list only at its first vertex. -/
theorem exists_last_mem_support {y z : V} (p : LabelledWalk G y z) (A : List V)
    (hp : p.support.Nodup) (h : ∃ t ∈ A, t ∈ p.support) :
    ∃ (a : V) (ha : a ∈ p.support), a ∈ A ∧
      ∀ t ∈ (p.dropUntil a ha).support, t ∈ A → t = a := by
  induction p with
  | nil =>
      obtain ⟨t, htA, ht⟩ := h
      simp only [Circuit.LabelledWalk.support_nil, List.mem_singleton] at ht
      subst t
      exact ⟨_, by simp, htA, by simp [Circuit.LabelledWalk.dropUntil]⟩
  | @cons y w z e he p ih =>
      rw [Circuit.LabelledWalk.support_cons, List.nodup_cons] at hp
      by_cases htail : ∃ t ∈ A, t ∈ p.support
      · obtain ⟨a, ha, haA, hlast⟩ := ih hp.2 htail
        have hya : y ≠ a := by
          intro hya
          subst a
          exact hp.1 ha
        have ha' : a ∈ (LabelledWalk.cons e he p).support := by simp [ha]
        refine ⟨a, ha', haA, ?_⟩
        have hEq : (LabelledWalk.cons e he p).dropUntil a ha' = p.dropUntil a ha := by
          simp only [Circuit.LabelledWalk.dropUntil]
          split_ifs with h'
          · exact (hya h').elim
          · rfl
        rw [hEq]
        exact hlast
      · refine ⟨y, Circuit.LabelledWalk.start_mem_support _, ?_, ?_⟩
        · obtain ⟨t, htA, ht⟩ := h
          simp only [Circuit.LabelledWalk.support_cons, List.mem_cons] at ht
          rcases ht with rfl | ht
          · exact htA
          · exact (htail ⟨t, htA, ht⟩).elim
        · have hdrop : (LabelledWalk.cons e he p).dropUntil y
              (Circuit.LabelledWalk.start_mem_support _) = .cons e he p := by
            simp [Circuit.LabelledWalk.dropUntil]
          simp only [hdrop, Circuit.LabelledWalk.support_cons, List.mem_cons]
          intro t ht htA
          rcases ht with rfl | ht
          · rfl
          · exact (htail ⟨t, htA, ht⟩).elim


@[simp] theorem append_assoc {x y z w : V} (p : LabelledWalk G x y)
    (q : LabelledWalk G y z) (r : LabelledWalk G z w) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp only [Circuit.LabelledWalk.append, ih]

theorem support_prefix_append {x y z : V} (p : LabelledWalk G x y)
    (q : LabelledWalk G y z) : p.support <+: (p.append q).support := by
  induction p with
  | nil => cases q <;> simp [Circuit.LabelledWalk.append, Circuit.LabelledWalk.support]
  | cons _ _ _ ih => exact List.cons_prefix_cons.mpr ⟨rfl, ih q⟩

theorem support_suffix_append {x y z : V} (p : LabelledWalk G x y)
    (q : LabelledWalk G y z) : q.support <:+ (p.append q).support :=
  ⟨p.support.dropLast, (support_append p q).symm⟩

theorem support_sublist_middle {x y z w : V} (preOutside : LabelledWalk G x y)
    (middle : LabelledWalk G y z) (suffix : LabelledWalk G z w)
    (p : LabelledWalk G x w) (hp : preOutside.append (middle.append suffix) = p) :
    middle.support <+ p.support := by
  rw [← hp]
  exact (support_prefix_append middle suffix).sublist.trans
    (support_suffix_append preOutside (middle.append suffix)).sublist

theorem edges_sublist_middle {x y z w : V} (preOutside : LabelledWalk G x y)
    (middle : LabelledWalk G y z) (suffix : LabelledWalk G z w)
    (p : LabelledWalk G x w) (hp : preOutside.append (middle.append suffix) = p) :
    middle.edges <+ p.edges := by
  rw [← hp]
  simp only [Circuit.LabelledWalk.edges_append]
  exact (List.prefix_append middle.edges suffix.edges).sublist.trans
    (List.suffix_append preOutside.edges (middle.edges ++ suffix.edges)).sublist

/-- The robust excursion used in block transitivity.  Split at the requested
label, then stop at the last contact before it and the first contact after it.
The resulting simple path retains the label and meets `A` only at its ends. -/
theorem exists_excursion_path {S : Finset E} {u v : V} (p : LabelledPath G S u v)
    (A : List V) (hu : u ∈ A) (hv : v ∈ A) {g : E} (hg : g ∈ p.walk.edges) :
    ∃ (a b : V) (q : LabelledPath G S a b), g ∈ q.walk.edges ∧
      a ∈ A ∧ b ∈ A ∧ q.walk.support <+ p.walk.support ∧
      ∀ t ∈ q.walk.support, t ∈ A → t = a ∨ t = b := by
  obtain ⟨x, y, pre, hlink, post, hsplit⟩ := LabelledWalk.exists_split_at_edge p.walk hg
  obtain ⟨a, ha, haA, hlast⟩ := LabelledWalk.exists_last_mem_support pre A
    (p.vertices_nodup.sublist (by
      have hpre : pre.support <+ p.walk.support := by
        rw [← hsplit]
        exact (support_prefix_append pre (.cons g hlink post)).sublist
      exact hpre)) ⟨u, hu, Circuit.LabelledWalk.start_mem_support pre⟩
  obtain ⟨b, hb, hbA, hfirst⟩ := LabelledWalk.exists_first_mem_support post A
    ⟨v, hv, Circuit.LabelledWalk.end_mem_support post⟩
  let left := pre.dropUntil a ha
  let right := takeUntil post b hb
  let middle := left.append (.cons g hlink right)
  let preOutside := takeUntil pre a ha
  let suffix := post.dropUntil b hb
  have hpre : preOutside.append left = pre := takeUntil_append_dropUntil pre ha
  have hpost : right.append suffix = post := takeUntil_append_dropUntil post hb
  have hmiddle : preOutside.append (middle.append suffix) = p.walk := by
    rw [← hsplit, ← hpre, ← hpost]
    simp only [middle, append_assoc, Circuit.LabelledWalk.append]
  have hsupport : middle.support <+ p.walk.support :=
    support_sublist_middle preOutside middle suffix p.walk hmiddle
  have hedges : middle.edges <+ p.walk.edges :=
    edges_sublist_middle preOutside middle suffix p.walk hmiddle
  have hmiddle_nodup : middle.support.Nodup := p.vertices_nodup.sublist hsupport
  have hmiddle_edges_nodup : middle.edges.Nodup := p.labels_nodup.sublist hedges
  have hmem : g ∈ middle.edges := by
    simp [middle, left, right]
  have hcontact : ∀ t ∈ middle.support, t ∈ A → t = a ∨ t = b := by
    intro t ht htA
    change t ∈ (left.append (.cons g hlink right)).support at ht
    rw [support_append, Circuit.LabelledWalk.support_cons, List.mem_append,
      List.mem_cons] at ht
    rcases ht with ht | hx | ht
    · exact Or.inl (hlast t ((List.dropLast_sublist _).subset ht) htA)
    · have hxA : x ∈ A := hx ▸ htA
      exact Or.inl (hx.trans (hlast x (Circuit.LabelledWalk.end_mem_support left) hxA))
    · exact Or.inr (hfirst t ht htA)
  exact ⟨a, b, {
    walk := middle
    vertices_nodup := hmiddle_nodup
    labels_nodup := hmiddle_edges_nodup
    labels_subset := fun k hk => p.labels_subset k (hedges.subset hk) },
    hmem, haA, hbA, hsupport, hcontact⟩

end LabelledWalk

open Circuit

/-- Two labels are in the same block when they coincide or occur on one
ordered labelled simple cycle. -/
def SameBlock (G : Network V E) (e f : E) : Prop :=
  e = f ∨ ∃ (S : Finset E) (c : SimpleCycle G S), e ∈ c.labelFinset ∧ f ∈ c.labelFinset

@[refl] theorem sameBlock_refl (G : Network V E) (e : E) : SameBlock G e e := Or.inl rfl

@[symm] theorem sameBlock_symm {e f : E} (h : SameBlock G e f) : SameBlock G f e := by
  rcases h with rfl | ⟨S, c, he, hf⟩
  · exact sameBlock_refl G e
  · exact Or.inr ⟨S, c, hf, he⟩

theorem sameBlock_of_commonCycle {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {e f : E₀}
    (h : LargeFugacity.CommonCycle G₀ e f) : SameBlock G₀ e f := by
  obtain ⟨S, hS, he, hf⟩ := h
  obtain ⟨c, hc⟩ := (Circuit.circuit_iff_simpleCycle G₀).mp hS
  have he' : e ∈ c.labelFinset := by rw [hc]; exact he
  have hf' : f ∈ c.labelFinset := by rw [hc]; exact hf
  exact Or.inr ⟨S, c, he', hf'⟩

theorem commonCycle_of_sameBlock {V₀ E₀ : Type} {G₀ : Network V₀ E₀} {e f : E₀}
    (hef : e ≠ f) (h : SameBlock G₀ e f) : LargeFugacity.CommonCycle G₀ e f := by
  rcases h with rfl | ⟨S, c, he, hf⟩
  · exact (hef rfl).elim
  · exact ⟨c.labelFinset, c.isCircuit, he, hf⟩

/-- Assemble the two arcs between a pair of distinct vertices.  The support
hypothesis is exactly the absence of a repeated vertex in the assembled arc;
it is normally obtained from internal disjointness of the two input paths. -/
def cycleOfCons {a b w : V} (e : E) (h : Link G e a w)
    (p : LabelledWalk G w b) (q : LabelledWalk G b a)
    (hp : p.support.Nodup) (hq : q.support.Nodup)
    (hpq : List.Disjoint p.support.dropLast q.support)
    (hedges : (e :: (p.edges ++ q.edges)).Nodup) :
    SimpleCycle G (e :: (p.edges ++ q.edges)).toFinset where
  start := a
  finish := w
  closing := e
  closing_mem := by simp
  closing_link := h
  path := {
    walk := p.append q
    vertices_nodup := by
      rw [LabelledWalk.support_append, List.nodup_append']
      exact ⟨(List.dropLast_sublist _).nodup hp, hq, hpq⟩
    labels_nodup := by
      simpa only [Circuit.LabelledWalk.edges_append] using (List.nodup_cons.mp hedges).2
    labels_subset := by
      simp only [Circuit.LabelledWalk.edges_append, List.mem_toFinset,
        List.mem_cons, List.mem_append]
      intro g hg
      exact Or.inr hg }
  closing_not_mem := by
    simpa only [Circuit.LabelledWalk.edges_append, List.mem_append] using (List.nodup_cons.mp hedges).1

@[simp] theorem mem_cycleOfCons_left {a b w : V} (e : E) (h : Link G e a w)
    (p : LabelledWalk G w b) (q : LabelledWalk G b a)
    (hp : p.support.Nodup) (hq : q.support.Nodup)
    (hpq : List.Disjoint p.support.dropLast q.support)
    (hedges : (e :: (p.edges ++ q.edges)).Nodup) :
    e ∈ (cycleOfCons e h p q hp hq hpq hedges).labelFinset := by
  change e ∈ (e :: (p.append q).edges).toFinset
  simp

@[simp] theorem mem_cycleOfCons_right {a b w : V} {e g : E} (h : Link G e a w)
    (p : LabelledWalk G w b) (q : LabelledWalk G b a)
    (hp : p.support.Nodup) (hq : q.support.Nodup)
    (hpq : List.Disjoint p.support.dropLast q.support)
    (hedges : (e :: (p.edges ++ q.edges)).Nodup)
    (hg : g = e ∨ g ∈ p.edges ∨ g ∈ q.edges) :
    g ∈ (cycleOfCons e h p q hp hq hpq hedges).labelFinset := by
  change g ∈ (e :: (p.append q).edges).toFinset
  simpa only [List.mem_toFinset, Circuit.LabelledWalk.edges_append, List.mem_cons,
    List.mem_append] using hg

end LargeFugacity.Blocks
