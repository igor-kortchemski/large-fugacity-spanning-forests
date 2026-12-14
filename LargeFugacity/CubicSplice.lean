module

public import LargeFugacity.CubicCuts
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic

/-!
# Splicing two punctured cubic graphs

The vertex set is the sum of the two subtypes obtained by deleting one vertex.
An equivalence between the two deleted vertices' neighbor sets supplies the
three new edges.  Since the construction returns a `SimpleGraph`, there are no
parallel edges; the internal and crossing adjacency relations are also given
explicitly below.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CubicSplice

open SimpleGraph
open scoped Classical

variable {V W : Type*}

/-- The sum of the vertex types remaining after deleting `v` and `w`. -/
abbrev Vertex (v : V) (w : W) := {x : V // x ≠ v} ⊕ {y : W // y ≠ w}

/-- The right-hand endpoint matched to a neighbor `a` of the deleted vertex. -/
def matchedRight (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (a : V) (ha : G.Adj v a) :
    {y : W // y ≠ w} :=
  ⟨(e ⟨a, ha⟩).1, (e ⟨a, ha⟩).2.ne'⟩

/-- The left-hand endpoint matched to a neighbor `b` of the deleted vertex. -/
def matchedLeft (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (b : W) (hb : H.Adj w b) :
    {x : V // x ≠ v} :=
  ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2.ne'⟩

/-- Splice two graphs after deleting `v` and `w`, using `e` to match neighbors. -/
def splice (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) : SimpleGraph (Vertex v w) where
  Adj
    | Sum.inl a, Sum.inl b => G.Adj a.1 b.1
    | Sum.inr a, Sum.inr b => H.Adj a.1 b.1
    | Sum.inl a, Sum.inr b => ∃ ha : G.Adj v a.1, b.1 = (matchedRight G H e a.1 ha).1
    | Sum.inr b, Sum.inl a => ∃ hb : H.Adj w b.1, a.1 = (matchedLeft G H e b.1 hb).1
  symm := ⟨by
    intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b => exact hxy.symm
      | inr b =>
        rcases hxy with ⟨ha, hab⟩
        have hb : H.Adj w b.1 := by
          rw [hab]
          exact (e ⟨a.1, ha⟩).2
        refine ⟨hb, ?_⟩
        have heq : (⟨b.1, hb⟩ : H.neighborSet w) = e ⟨a.1, ha⟩ :=
          Subtype.ext hab
        change a.1 = (e.symm ⟨b.1, hb⟩).1
        rw [heq, e.symm_apply_apply]
    | inr b =>
      cases y with
      | inl a =>
        rcases hxy with ⟨hb, hba⟩
        have ha : G.Adj v a.1 := by
          rw [hba]
          exact (e.symm ⟨b.1, hb⟩).2
        refine ⟨ha, ?_⟩
        have heq : (⟨a.1, ha⟩ : G.neighborSet v) = e.symm ⟨b.1, hb⟩ :=
          Subtype.ext hba
        change b.1 = (e ⟨a.1, ha⟩).1
        rw [heq, e.apply_symm_apply]
      | inr c => exact hxy.symm⟩
  loopless := ⟨by
    rintro (a | b) h
    · exact G.loopless.irrefl a.1 h
    · exact H.loopless.irrefl b.1 h⟩

@[simp] theorem splice_adj_inl_inl (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (a b : {x : V // x ≠ v}) :
    (splice G H v w e).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a.1 b.1 := Iff.rfl

@[simp] theorem splice_adj_inr_inr (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (a b : {y : W // y ≠ w}) :
    (splice G H v w e).Adj (Sum.inr a) (Sum.inr b) ↔ H.Adj a.1 b.1 := Iff.rfl

/-- A left vertex has at most one matched right neighbor. -/
theorem matched_right_unique (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (a : {x : V // x ≠ v}) {b c : {y : W // y ≠ w}}
    (hb : (splice G H v w e).Adj (Sum.inl a) (Sum.inr b))
    (hc : (splice G H v w e).Adj (Sum.inl a) (Sum.inr c)) : b = c := by
  rcases hb with ⟨ha, hb⟩
  rcases hc with ⟨ha', hc⟩
  exact Subtype.ext (hb.trans hc.symm)

/-- A right vertex has at most one matched left neighbor. -/
theorem matched_left_unique (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w)
    (b : {y : W // y ≠ w}) {a c : {x : V // x ≠ v}}
    (ha : (splice G H v w e).Adj (Sum.inl a) (Sum.inr b))
    (hc : (splice G H v w e).Adj (Sum.inl c) (Sum.inr b)) : a = c := by
  rcases ha with ⟨hav, ha⟩
  rcases hc with ⟨hcv, hc⟩
  have heq : (⟨a.1, hav⟩ : G.neighborSet v) = ⟨c.1, hcv⟩ := by
    apply e.injective
    exact Subtype.ext (ha.symm.trans hc)
  have hval : a.1 = c.1 := congrArg (fun z : G.neighborSet v => z.1) heq
  exact Subtype.ext hval

private def leftInternal (G : SimpleGraph V) (_H : SimpleGraph W) {v : V} {w : W}
    (a : {x : V // x ≠ v}) [Fintype (G.neighborSet v)]
    [Fintype (G.neighborSet a)] :
    Finset (Vertex v w) :=
  ((G.neighborFinset a.1).erase v).attach.map
    ⟨fun b => Sum.inl ⟨b.1, (Finset.mem_erase.mp b.2).1⟩, by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : Vertex v w => match z with
        | Sum.inl q => q.1
        | Sum.inr _ => x.1) hxy⟩

private def leftCross (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (a : {x : V // x ≠ v}) :
    Finset (Vertex v w) :=
  if ha : G.Adj v a.1 then {Sum.inr (matchedRight G H e a.1 ha)} else ∅

private def rightInternal (_G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (b : {y : W // y ≠ w}) [Fintype (H.neighborSet w)]
    [Fintype (H.neighborSet b)] :
    Finset (Vertex v w) :=
  ((H.neighborFinset b.1).erase w).attach.map
    ⟨fun a => Sum.inr ⟨a.1, (Finset.mem_erase.mp a.2).1⟩, by
      intro x y hxy
      apply Subtype.ext
      exact congrArg (fun z : Vertex v w => match z with
        | Sum.inl _ => x.1
        | Sum.inr q => q.1) hxy⟩

private def rightCross (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (b : {y : W // y ≠ w}) :
    Finset (Vertex v w) :=
  if hb : H.Adj w b.1 then {Sum.inl (matchedLeft G H e b.1 hb)} else ∅

private theorem disjoint_leftInternal_leftCross (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) (a : {x : V // x ≠ v})
    [Fintype (G.neighborSet v)] [Fintype (G.neighborSet a)] :
    Disjoint (leftInternal G H a) (leftCross G H e a) := by
  apply Finset.disjoint_left.mpr
  rintro (b | b) hb hc
  · by_cases ha : G.Adj v a.1 <;> simp [leftCross, ha] at hc
  · simp [leftInternal] at hb

private theorem disjoint_rightInternal_rightCross (G : SimpleGraph V) (H : SimpleGraph W)
    {v : V} {w : W} (e : G.neighborSet v ≃ H.neighborSet w) (b : {y : W // y ≠ w})
    [Fintype (H.neighborSet w)] [Fintype (H.neighborSet b)] :
    Disjoint (rightInternal G H b) (rightCross G H e b) := by
  apply Finset.disjoint_left.mpr
  rintro (a | a) ha hc
  · simp [rightInternal] at ha
  · by_cases hb : H.Adj w b.1 <;> simp [rightCross, hb] at hc

private theorem neighborFinset_splice_inl (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (a : {x : V // x ≠ v})
    [Fintype (G.neighborSet v)] [Fintype (G.neighborSet a)] :
    (splice G H v w e).neighborFinset (Sum.inl a) =
      leftInternal G H a ∪ leftCross G H e a := by
  let _ : (splice G H v w e).LocallyFinite := fun _ => Fintype.ofFinite _
  ext z
  cases z with
  | inl b =>
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      apply Finset.mem_union_left
      rw [leftInternal, Finset.mem_map]
      refine ⟨⟨b.1, Finset.mem_erase.mpr ⟨b.2,
        (SimpleGraph.mem_neighborFinset G a.1 b.1).mpr h⟩⟩, Finset.mem_attach _ _, ?_⟩
      rfl
    · intro h
      rcases Finset.mem_union.mp h with hi | hc
      · rw [leftInternal, Finset.mem_map] at hi
        rcases hi with ⟨x, hx, hxb⟩
        have hxval : x.1 = b.1 := congrArg (fun z : Vertex v w => match z with
          | Sum.inl q => q.1
          | Sum.inr _ => x.1) hxb
        change G.Adj a.1 b.1
        rw [← hxval]
        exact (SimpleGraph.mem_neighborFinset G a.1 x.1).mp (Finset.mem_erase.mp x.2).2
      · by_cases ha : G.Adj v a.1 <;> simp [leftCross, ha] at hc
  | inr b =>
    rw [SimpleGraph.mem_neighborFinset]
    by_cases ha : G.Adj v a.1
    · simp [leftInternal, leftCross, splice, matchedRight, Subtype.ext_iff, ha]
    · simp [leftInternal, leftCross, splice, ha]

private theorem neighborFinset_splice_inr (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (b : {y : W // y ≠ w})
    [Fintype (H.neighborSet w)] [Fintype (H.neighborSet b)] :
    (splice G H v w e).neighborFinset (Sum.inr b) =
      rightInternal G H b ∪ rightCross G H e b := by
  let _ : (splice G H v w e).LocallyFinite := fun _ => Fintype.ofFinite _
  ext z
  cases z with
  | inl a =>
    rw [SimpleGraph.mem_neighborFinset]
    by_cases hb : H.Adj w b.1
    · simp [rightInternal, rightCross, splice, matchedLeft, Subtype.ext_iff, hb]
    · simp [rightInternal, rightCross, splice, hb]
  | inr a =>
    rw [SimpleGraph.mem_neighborFinset]
    constructor
    · intro h
      apply Finset.mem_union_left
      rw [rightInternal, Finset.mem_map]
      refine ⟨⟨a.1, Finset.mem_erase.mpr ⟨a.2,
        (SimpleGraph.mem_neighborFinset H b.1 a.1).mpr h⟩⟩, Finset.mem_attach _ _, ?_⟩
      rfl
    · intro h
      rcases Finset.mem_union.mp h with hi | hc
      · rw [rightInternal, Finset.mem_map] at hi
        rcases hi with ⟨x, hx, hxa⟩
        have hxval : x.1 = a.1 := congrArg (fun z : Vertex v w => match z with
          | Sum.inl _ => x.1
          | Sum.inr q => q.1) hxa
        change H.Adj b.1 a.1
        rw [← hxval]
        exact (SimpleGraph.mem_neighborFinset H b.1 x.1).mp (Finset.mem_erase.mp x.2).2
      · by_cases hb : H.Adj w b.1 <;> simp [rightCross, hb] at hc

/-- Splicing two finite cubic graphs yields a cubic graph. -/
theorem splice_isCubic (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    [Fintype V] [Fintype W] (e : G.neighborSet v ≃ H.neighborSet w)
    (hG : CubicCuts.IsCubic G) (hH : CubicCuts.IsCubic H) :
    CubicCuts.IsCubic (splice G H v w e) := by
  let _ : (splice G H v w e).LocallyFinite := fun _ => Fintype.ofFinite _
  rintro (a | b)
  · rw [neighborFinset_splice_inl,
      Finset.card_union_of_disjoint (disjoint_leftInternal_leftCross G H e a)]
    by_cases ha : G.Adj v a.1
    · have hv : v ∈ G.neighborFinset a.1 := (SimpleGraph.mem_neighborFinset G a.1 v).mpr ha.symm
      simp [leftInternal, leftCross, ha, Finset.card_erase_of_mem hv, hG a.1]
    · have hv : v ∉ G.neighborFinset a.1 := by
        simpa [SimpleGraph.mem_neighborFinset] using fun h => ha h.symm
      simp [leftInternal, leftCross, ha, Finset.erase_eq_of_notMem hv, hG a.1]
  · rw [neighborFinset_splice_inr,
      Finset.card_union_of_disjoint (disjoint_rightInternal_rightCross G H e b)]
    by_cases hb : H.Adj w b.1
    · have hw : w ∈ H.neighborFinset b.1 := (SimpleGraph.mem_neighborFinset H b.1 w).mpr hb.symm
      simp [rightInternal, rightCross, hb, Finset.card_erase_of_mem hw, hH b.1]
    · have hw : w ∉ H.neighborFinset b.1 := by
        simpa [SimpleGraph.mem_neighborFinset] using fun h => hb h.symm
      simp [rightInternal, rightCross, hb, Finset.erase_eq_of_notMem hw, hH b.1]

/-- The shore consisting of all surviving vertices from the left graph. -/
def leftShore [Fintype V] [Fintype W] (v : V) (w : W) : Finset (Vertex v w) := by
  classical
  exact Finset.univ.map ⟨Sum.inl, fun _ _ h => by injection h⟩

/-- The shore consisting of all surviving vertices from the right graph. -/
def rightShore [Fintype V] [Fintype W] (v : V) (w : W) : Finset (Vertex v w) := by
  classical
  exact Finset.univ.map ⟨Sum.inr, fun _ _ h => by injection h⟩

@[simp] theorem inl_mem_leftShore [Fintype V] [Fintype W] (v : V) (w : W)
    (a : {x : V // x ≠ v}) : Sum.inl a ∈ leftShore v w := by
  rw [leftShore]
  exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩

@[simp] theorem not_inr_mem_leftShore [Fintype V] [Fintype W] (v : V) (w : W)
    (b : {y : W // y ≠ w}) : Sum.inr b ∉ leftShore v w := by
  rw [leftShore, Finset.mem_map]
  rintro ⟨a, ha, h⟩
  injection h

@[simp] theorem inr_mem_rightShore [Fintype V] [Fintype W] (v : V) (w : W)
    (b : {y : W // y ≠ w}) : Sum.inr b ∈ rightShore v w := by
  rw [rightShore]
  exact Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩

@[simp] theorem not_inl_mem_rightShore [Fintype V] [Fintype W] (v : V) (w : W)
    (a : {x : V // x ≠ v}) : Sum.inl a ∉ rightShore v w := by
  rw [rightShore, Finset.mem_map]
  rintro ⟨b, hb, h⟩
  injection h


private theorem neighborCount_leftShore_inr (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) (b : {y : W // y ≠ w}) :
    CubicCuts.neighborCount (splice G H v w e) (leftShore v w) (Sum.inr b) =
      if H.Adj w b.1 then 1 else 0 := by
  classical
  let _ : (splice G H v w e).LocallyFinite := fun _ => Fintype.ofFinite _
  unfold CubicCuts.neighborCount
  rw [neighborFinset_splice_inr]
  by_cases hb : H.Adj w b.1
  · rw [ite_eq_left hb, Finset.card_eq_one]
    refine ⟨Sum.inl (matchedLeft G H e b.1 hb), ?_⟩
    ext z
    cases z with
    | inl a => simp [rightInternal, rightCross, hb, Subtype.ext_iff]
    | inr a => simp [rightInternal, rightCross, hb]
  · rw [ite_eq_right hb]
    apply Finset.card_eq_zero.mpr
    ext z
    cases z <;> simp [rightInternal, rightCross, hb]

private def terminalSubtypeEquiv (H : SimpleGraph W) [Fintype W] (w : W) :
    {b : {y : W // y ≠ w} // H.Adj w b.1} ≃ H.neighborSet w where
  toFun b := ⟨b.1.1, b.2⟩
  invFun b := ⟨⟨b.1, b.2.ne'⟩, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- There are exactly three surviving right-side terminal indicators in a cubic graph. -/
theorem sum_rightTerminalIndicators (H : SimpleGraph W) [Fintype W] (w : W)
    (hH : CubicCuts.IsCubic H) :
    ∑ b : {y : W // y ≠ w}, (if H.Adj w b.1 then 1 else 0) = 3 := by
  classical
  simp only [Finset.sum_boole]
  rw [← Fintype.card_subtype]
  calc
    Fintype.card {b : {y : W // y ≠ w} // H.Adj w b.1} =
        Fintype.card (H.neighborSet w) := Fintype.card_congr (terminalSubtypeEquiv H w)
    _ = H.degree w := SimpleGraph.card_neighborSet_eq_degree H w
    _ = 3 := hH w

/-- The two splice shores have exactly three edges between them. -/
theorem crossCount_splice_shores (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) (hH : CubicCuts.IsCubic H) :
    CubicCuts.crossCount (splice G H v w e) (leftShore v w) (rightShore v w) = 3 := by
  classical
  let _ : (splice G H v w e).LocallyFinite := fun _ => Fintype.ofFinite _
  rw [CubicCuts.crossCount]
  calc
    (∑ x ∈ rightShore v w,
        CubicCuts.neighborCount (splice G H v w e) (leftShore v w) x) =
        ∑ b : {y : W // y ≠ w},
          CubicCuts.neighborCount (splice G H v w e) (leftShore v w) (Sum.inr b) := by
      rw [rightShore, Finset.sum_map]
      rfl
    _ = ∑ b : {y : W // y ≠ w}, (if H.Adj w b.1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro b hb
      exact neighborCount_leftShore_inr G H v w e b
    _ = 3 := sum_rightTerminalIndicators H w hH


private theorem terminal_colors_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) : b ≠ d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- The two proper colorings combine when the deleted vertices have different colors. -/
def spliceColoring (G : SimpleGraph V) (H : SimpleGraph W) {v : V} {w : W}
    (e : G.neighborSet v ≃ H.neighborSet w) (cG : G.Coloring Bool)
    (cH : H.Coloring Bool) (hvw : cG v ≠ cH w) :
    (splice G H v w e).Coloring Bool :=
  SimpleGraph.Coloring.mk
    (fun z => match z with | Sum.inl a => cG a.1 | Sum.inr b => cH b.1) (by
      rintro (a | b) (c | d) h
      · exact cG.valid (splice_adj_inl_inl G H e a c |>.mp h)
      · rcases h with ⟨ha, had⟩
        have hd : H.Adj w d.1 := by
          rw [had]
          exact (e ⟨a.1, ha⟩).2
        exact terminal_colors_ne (cG.valid ha) (cH.valid hd) hvw
      · rcases h with ⟨hb, hbc⟩
        have hc : G.Adj v c.1 := by
          rw [hbc]
          exact (e.symm ⟨b.1, hb⟩).2
        exact (terminal_colors_ne (cG.valid hc) (cH.valid hb) hvw).symm
      · exact cH.valid (splice_adj_inr_inr G H e b d |>.mp h))

/-- Complementation of a Boolean proper coloring. -/
def complementColoring {G : SimpleGraph V} (c : G.Coloring Bool) : G.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun x => !(c x)) (by
    intro x y hxy h
    apply c.valid hxy
    cases hx : c x <;> cases hy : c y <;> simp_all)

/-- Any two Boolean proper colorings can be combined, after flipping one if needed. -/
theorem exists_spliceColoring (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) (cG : G.Coloring Bool)
    (cH : H.Coloring Bool) : Nonempty ((splice G H v w e).Coloring Bool) := by
  by_cases hvw : cG v = cH w
  · refine ⟨spliceColoring G H e cG (complementColoring cH) ?_⟩
    change cG v ≠ !(cH w)
    cases hv : cG v <;> cases hw : cH w <;> simp_all
  · exact ⟨spliceColoring G H e cG cH hvw⟩

end LargeFugacity.CubicSplice
