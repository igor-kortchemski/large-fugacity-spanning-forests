module

public import LargeFugacity.CubicSplice
public import LargeFugacity.CubicCuts
import Mathlib.Tactic

/-!
# Edge cuts of a splice

This module formalizes the cut argument in `large_fugacity.tex`, lines
947--956.  The restored-cut identities are stated separately so that the same
counting interface can be used by later splice constructions.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.SpliceCuts

open SimpleGraph
open scoped Classical BigOperators

open LargeFugacity.CubicCuts
open LargeFugacity.CubicSplice

variable {V W : Type*} [Fintype V] [Fintype W]

private theorem neighborCount_eq_sum (G : SimpleGraph V) (s : Finset V) (v : V) :
    neighborCount G s v = ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
  unfold neighborCount
  rw [Finset.card_eq_sum_ones]
  simp only [neighborFinset_eq_filter, Finset.filter_filter, Finset.sum_filter]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext w
  simp [and_comm]

private theorem sum_finset_eq_sum_univ (s : Finset V) (f : V → ℕ) :
    ∑ v ∈ s, f v = ∑ v : V, if v ∈ s then f v else 0 := by
  calc
    ∑ v ∈ s, f v = ∑ v ∈ s, if v ∈ s then f v else 0 := by simp
    _ = ∑ v : V, if v ∈ s then f v else 0 := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro v _ hv
      simp [hv]

private theorem edgeCutCard_eq_sum (G : SimpleGraph V) (s : Finset V) :
    edgeCutCard G s = ∑ v : V, ∑ w : V,
      if w ∈ s ∧ v ∉ s ∧ G.Adj v w then 1 else 0 := by
  unfold edgeCutCard crossCount
  simp_rw [neighborCount_eq_sum]
  rw [sum_finset_eq_sum_univ sᶜ]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hvs : v ∈ sᶜ
  · simp only [hvs, ite_true]
    rw [sum_finset_eq_sum_univ s]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hws : w ∈ s <;> simp_all
  · have hv : v ∈ s := by simpa using hvs
    simp [hvs, hv]

private theorem crossCount_comm (G : SimpleGraph V) (s t : Finset V) :
    crossCount G s t = crossCount G t s := by
  simp_rw [crossCount, neighborCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj v w
  · simp [h, h.symm]
  · have h' : ¬G.Adj w v := fun h' => h h'.symm
    simp [h, h']

private theorem crossCount_union_right (G : SimpleGraph V) {s t u : Finset V}
    (htu : Disjoint t u) :
    crossCount G s (t ∪ u) = crossCount G s t + crossCount G s u := by
  simpa [crossCount] using
    (Finset.sum_union (f := fun v => neighborCount G s v) htu)

private theorem crossCount_insert_right (G : SimpleGraph V) {s t : Finset V}
    {v : V} (hvt : v ∉ t) :
    crossCount G s (insert v t) = neighborCount G s v + crossCount G s t := by
  classical
  simp [crossCount, hvt]

private theorem crossCount_insert_left (G : SimpleGraph V) {s t : Finset V}
    {v : V} (hvs : v ∉ s) :
    crossCount G (insert v s) t = neighborCount G t v + crossCount G s t := by
  rw [crossCount_comm, crossCount_insert_right G hvs, crossCount_comm G t s]

private theorem neighborCount_union (G : SimpleGraph V) {s t : Finset V} (v : V)
    (hst : Disjoint s t) :
    neighborCount G (s ∪ t) v = neighborCount G s v + neighborCount G t v := by
  unfold neighborCount
  have hfilter :
      (G.neighborFinset v).filter (· ∈ s ∪ t) =
        (G.neighborFinset v).filter (· ∈ s) ∪
          (G.neighborFinset v).filter (· ∈ t) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hfilter]
  apply Finset.card_union_of_disjoint
  simp only [Finset.disjoint_left, Finset.mem_filter]
  intro w hws hwt
  exact Finset.disjoint_left.mp hst hws.2 hwt.2

private theorem neighborCount_add_compl (G : SimpleGraph V) (hg : IsCubic G)
    (s : Finset V) (v : V) :
    neighborCount G s v + neighborCount G sᶜ v = 3 := by
  calc
    neighborCount G s v + neighborCount G sᶜ v = neighborCount G Finset.univ v := by
      simp only [neighborCount_eq_sum]
      rw [add_comm, Finset.sum_compl_add_sum]
    _ = 3 := by simpa [neighborCount] using hg v

/-- Surviving left vertices lying in a splice cut. -/
def leftSide {w : W} (v : V) (S : Finset (Vertex v w)) : Finset {x : V // x ≠ v} :=
  Finset.univ.filter fun a => Sum.inl a ∈ S

/-- Surviving right vertices lying in a splice cut. -/
def rightSide {v : V} (w : W) (S : Finset (Vertex v w)) : Finset {y : W // y ≠ w} :=
  Finset.univ.filter fun b => Sum.inr b ∈ S

/-- The left shore of a splice cut, viewed in the original graph. -/
def leftCut {w : W} (v : V) (S : Finset (Vertex v w)) : Finset V :=
  (leftSide v S).map ⟨fun a => a.1, fun _ _ h => Subtype.ext h⟩

/-- The right shore of a splice cut, viewed in the original graph. -/
def rightCut {v : V} (w : W) (S : Finset (Vertex v w)) : Finset W :=
  (rightSide w S).map ⟨fun b => b.1, fun _ _ h => Subtype.ext h⟩

omit [Fintype W] in
@[simp] theorem mem_leftSide {v : V} {w : W} {S : Finset (Vertex v w)} {a : {x : V // x ≠ v}} :
    a ∈ leftSide v S ↔ Sum.inl a ∈ S := by
  simp [leftSide]

omit [Fintype V] in
@[simp] theorem mem_rightSide {v : V} {w : W} {S : Finset (Vertex v w)} {b : {y : W // y ≠ w}} :
    b ∈ rightSide w S ↔ Sum.inr b ∈ S := by
  simp [rightSide]

omit [Fintype W] in
@[simp] theorem mem_leftCut_subtype {v : V} {w : W} {S : Finset (Vertex v w)}
    {a : {x : V // x ≠ v}} : a.1 ∈ leftCut v S ↔ Sum.inl a ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨b, hb, hba⟩
    have hba' : b = a := Subtype.ext hba
    subst b
    exact mem_leftSide.mp hb
  · intro h
    exact Finset.mem_map.mpr ⟨a, mem_leftSide.mpr h, rfl⟩

omit [Fintype V] in
@[simp] theorem mem_rightCut_subtype {v : V} {w : W} {S : Finset (Vertex v w)}
    {b : {y : W // y ≠ w}} : b.1 ∈ rightCut w S ↔ Sum.inr b ∈ S := by
  constructor
  · intro h
    rcases Finset.mem_map.mp h with ⟨a, ha, hab⟩
    have hab' : a = b := Subtype.ext hab
    subst a
    exact mem_rightSide.mp ha
  · intro h
    exact Finset.mem_map.mpr ⟨b, mem_rightSide.mpr h, rfl⟩

omit [Fintype W] in
@[simp] theorem not_mem_leftCut {w : W} (v : V) (S : Finset (Vertex v w)) : v ∉ leftCut v S := by
  intro h
  rcases Finset.mem_map.mp h with ⟨a, _, ha⟩
  exact a.2 ha

omit [Fintype V] in
@[simp] theorem not_mem_rightCut {v : V} (w : W) (S : Finset (Vertex v w)) : w ∉ rightCut w S := by
  intro h
  rcases Finset.mem_map.mp h with ⟨b, _, hb⟩
  exact b.2 hb

private theorem leftOutside_union_singleton {w : W} (v : V) (S : Finset (Vertex v w)) :
    leftCut v Sᶜ ∪ {v} = (leftCut v S)ᶜ := by
  ext x
  by_cases hx : x = v
  · subst x
    simp
  · constructor
    · intro h
      simp only [Finset.mem_union, Finset.mem_singleton, hx, or_false] at h
      rcases Finset.mem_map.mp h with ⟨a, ha, hax⟩
      have hax' : a.1 = x := hax
      subst x
      simp only [Finset.mem_compl]
      intro hmem
      have hSa : Sum.inl a ∈ S := mem_leftCut_subtype.mp hmem
      have hSc : Sum.inl a ∈ Sᶜ := mem_leftSide.mp ha
      exact (Finset.mem_compl.mp hSc) hSa
    · intro h
      simp only [Finset.mem_compl] at h
      have hxa : Sum.inl (⟨x, hx⟩ : {x : V // x ≠ v}) ∉ S := by
        intro hmem
        exact h (mem_leftCut_subtype.mpr hmem)
      apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      exact ⟨⟨x, hx⟩, mem_leftSide.mpr (Finset.mem_compl.mpr hxa), rfl⟩

private theorem rightOutside_union_singleton {v : V} (w : W) (S : Finset (Vertex v w)) :
    rightCut w Sᶜ ∪ {w} = (rightCut w S)ᶜ := by
  ext x
  by_cases hx : x = w
  · subst x
    simp
  · constructor
    · intro h
      simp only [Finset.mem_union, Finset.mem_singleton, hx, or_false] at h
      rcases Finset.mem_map.mp h with ⟨b, hb, hbx⟩
      have hbx' : b.1 = x := hbx
      subst x
      simp only [Finset.mem_compl]
      intro hmem
      have hSb : Sum.inr b ∈ S := mem_rightCut_subtype.mp hmem
      have hSc : Sum.inr b ∈ Sᶜ := mem_rightSide.mp hb
      exact (Finset.mem_compl.mp hSc) hSb
    · intro h
      simp only [Finset.mem_compl] at h
      have hxb : Sum.inr (⟨x, hx⟩ : {y : W // y ≠ w}) ∉ S := by
        intro hmem
        exact h (mem_rightCut_subtype.mpr hmem)
      apply Finset.mem_union_left
      apply Finset.mem_map.mpr
      exact ⟨⟨x, hx⟩, mem_rightSide.mpr (Finset.mem_compl.mpr hxb), rfl⟩

private theorem insert_leftCut_compl {w : W} (v : V) (S : Finset (Vertex v w)) :
    (insert v (leftCut v S))ᶜ = leftCut v Sᶜ := by
  have h := leftOutside_union_singleton v S
  ext x
  by_cases hx : x = v
  · subst x
    simp
  · have hx' : x ∈ (leftCut v S)ᶜ ↔ x ∈ leftCut v Sᶜ := by
      rw [← h]
      simp [hx]
    simp [hx, hx']

private theorem insert_rightCut_compl {v : V} (w : W) (S : Finset (Vertex v w)) :
    (insert w (rightCut w S))ᶜ = rightCut w Sᶜ := by
  have h := rightOutside_union_singleton w S
  ext x
  by_cases hx : x = w
  · subst x
    simp
  · have hx' : x ∈ (rightCut w S)ᶜ ↔ x ∈ rightCut w Sᶜ := by
      rw [← h]
      simp [hx]
    simp [hx, hx']

/-- Internal left edges of a splice cut. -/
def leftInternal {w : W} (G : SimpleGraph V) (v : V) (S : Finset (Vertex v w)) : ℕ :=
  crossCount G (leftCut v S) (leftCut v Sᶜ)

/-- Internal right edges of a splice cut. -/
def rightInternal {v : V} (H : SimpleGraph W) (w : W) (S : Finset (Vertex v w)) : ℕ :=
  crossCount H (rightCut w S) (rightCut w Sᶜ)

/-- Matching edges whose left endpoint is in the cut and whose right endpoint is outside. -/
def interfaceOut (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) (S : Finset (Vertex v w)) : ℕ :=
  ∑ a ∈ leftSide v S, if ha : G.Adj v a.1 then
    if Sum.inr (matchedRight G H e a.1 ha) ∈ Sᶜ then 1 else 0 else 0

/-- Matching edges whose left endpoint is outside and whose right endpoint is in the cut. -/
def interfaceIn (G : SimpleGraph V) (H : SimpleGraph W) (v : V) (w : W)
    (e : G.neighborSet v ≃ H.neighborSet w) (S : Finset (Vertex v w)) : ℕ :=
  ∑ a ∈ leftSide v Sᶜ, if ha : G.Adj v a.1 then
    if Sum.inr (matchedRight G H e a.1 ha) ∈ S then 1 else 0 else 0

private theorem leftInternal_eq_sum {w : W} (G : SimpleGraph V) (v : V)
    (S : Finset (Vertex v w)) :
    leftInternal G v S = ∑ a : {x : V // x ≠ v}, ∑ b : {x : V // x ≠ v},
      if Sum.inl b ∈ S ∧ Sum.inl a ∉ S ∧ G.Adj a.1 b.1 then 1 else 0 := by
  simp only [leftInternal, crossCount, leftCut, Finset.sum_map]
  rw [sum_finset_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ leftSide v Sᶜ
  · simp only [ha, ite_true]
    rw [neighborCount_eq_sum]
    simp only [Finset.sum_map]
    rw [sum_finset_eq_sum_univ]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ leftSide v S
    · have haS : Sum.inl a ∉ S := Finset.mem_compl.mp (mem_leftSide.mp ha)
      have hbS : Sum.inl b ∈ S := mem_leftSide.mp hb
      simp only [hb, ite_true]
      change (if G.Adj a.1 b.1 then 1 else 0) = _
      simp [haS, hbS]
    · have hbS : Sum.inl b ∉ S := fun h => hb (mem_leftSide.mpr h)
      simp only [hb, ite_false]
      simp [hbS]
  · have haS : Sum.inl a ∈ S := by
      by_contra h
      exact ha (mem_leftSide.mpr (Finset.mem_compl.mpr h))
    simp [ha, haS]

private theorem rightInternal_eq_sum {v : V} (H : SimpleGraph W) (w : W)
    (S : Finset (Vertex v w)) :
    rightInternal H w S = ∑ a : {y : W // y ≠ w}, ∑ b : {y : W // y ≠ w},
      if Sum.inr b ∈ S ∧ Sum.inr a ∉ S ∧ H.Adj a.1 b.1 then 1 else 0 := by
  simp only [rightInternal, crossCount, rightCut, Finset.sum_map]
  rw [sum_finset_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ rightSide w Sᶜ
  · simp only [ha, ite_true]
    rw [neighborCount_eq_sum]
    simp only [Finset.sum_map]
    rw [sum_finset_eq_sum_univ]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ rightSide w S
    · have haS : Sum.inr a ∉ S := Finset.mem_compl.mp (mem_rightSide.mp ha)
      have hbS : Sum.inr b ∈ S := mem_rightSide.mp hb
      simp only [hb, ite_true]
      change (if H.Adj a.1 b.1 then 1 else 0) = _
      simp [haS, hbS]
    · have hbS : Sum.inr b ∉ S := fun h => hb (mem_rightSide.mpr h)
      simp only [hb, ite_false]
      simp [hbS]
  · have haS : Sum.inr a ∈ S := by
      by_contra h
      exact ha (mem_rightSide.mpr (Finset.mem_compl.mpr h))
    simp [ha, haS]

private theorem interfaceIn_eq_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) :
    interfaceIn G H v w e S = ∑ a : {x : V // x ≠ v}, ∑ b : {y : W // y ≠ w},
      if Sum.inr b ∈ S ∧ Sum.inl a ∉ S ∧ (splice G H v w e).Adj (Sum.inl a) (Sum.inr b)
      then 1 else 0 := by
  rw [interfaceIn, sum_finset_eq_sum_univ]
  apply Finset.sum_congr rfl
  intro a _
  by_cases haS : Sum.inl a ∈ Sᶜ
  · have haSide : a ∈ leftSide v Sᶜ := mem_leftSide.mpr haS
    simp only [haSide, ite_true, Finset.mem_compl] at haS ⊢
    by_cases ha : G.Adj v a.1
    · simp only [ha, dite_eq_left]
      rw [Finset.sum_eq_single (matchedRight G H e a.1 ha)]
      · have hstd : (splice G H v w e).Adj (Sum.inl a)
            (Sum.inr (matchedRight G H e a.1 ha)) := ⟨ha, rfl⟩
        simp [haS, hstd]
      · intro b _ hb
        have hnot : ¬(splice G H v w e).Adj (Sum.inl a) (Sum.inr b) := by
          intro hab
          exact hb (matched_right_unique G H e a hab ⟨ha, rfl⟩)
        simp [hnot]
      · simp
    · simp [ha, splice]
  · have haSide : a ∉ leftSide v Sᶜ := fun h => haS (mem_leftSide.mp h)
    have haS' : Sum.inl a ∈ S := by simpa using haS
    simp [haSide, haS']

private theorem interfaceOut_eq_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) :
    interfaceOut G H v w e S = ∑ b : {y : W // y ≠ w}, ∑ a : {x : V // x ≠ v},
      if Sum.inl a ∈ S ∧ Sum.inr b ∉ S ∧ (splice G H v w e).Adj (Sum.inr b) (Sum.inl a)
      then 1 else 0 := by
  rw [interfaceOut, sum_finset_eq_sum_univ, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases haS : Sum.inl a ∈ S
  · have haSide : a ∈ leftSide v S := mem_leftSide.mpr haS
    simp only [haSide, ite_true]
    by_cases ha : G.Adj v a.1
    · simp only [ha, dite_eq_left]
      rw [Finset.sum_eq_single (matchedRight G H e a.1 ha)]
      · have hstd : (splice G H v w e).Adj (Sum.inl a)
            (Sum.inr (matchedRight G H e a.1 ha)) := ⟨ha, rfl⟩
        simp [haS, SimpleGraph.adj_comm, hstd]
      · intro b _ hb
        have hnot : ¬(splice G H v w e).Adj (Sum.inl a) (Sum.inr b) := by
          intro hab
          exact hb (matched_right_unique G H e a hab ⟨ha, rfl⟩)
        simp [SimpleGraph.adj_comm, hnot]
      · simp
    · simp [ha, splice, SimpleGraph.adj_comm]
  · have haSide : a ∉ leftSide v S := fun h => haS (mem_leftSide.mp h)
    simp [haSide, haS]

/-- Decompose a splice cut into two internal parts and the matching interface. -/
theorem edgeCutCard_splice_decompose (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) :
    edgeCutCard (splice G H v w e) S =
      leftInternal G v S + rightInternal H w S + interfaceOut G H v w e S +
        interfaceIn G H v w e S := by
  rw [edgeCutCard_eq_sum]
  simp only [Fintype.sum_sum_type, splice_adj_inl_inl, splice_adj_inr_inr,
    Finset.sum_add_distrib]
  rw [← leftInternal_eq_sum G v S]
  rw [← rightInternal_eq_sum H w S]
  calc
    _ = leftInternal G v S + interfaceOut G H v w e S +
        (interfaceIn G H v w e S + rightInternal H w S) := by
      congr 1
      · congr 1
        symm
        convert interfaceOut_eq_sum G H v w e S using 1
        apply Finset.sum_congr (by ext; simp)
        intro b _
        apply Finset.sum_congr (by ext; simp)
        intro a _
        by_cases h : Sum.inl a ∈ S ∧ Sum.inr b ∉ S ∧
          (splice G H v w e).Adj (Sum.inr b) (Sum.inl a) <;> simp [h]
      · congr 1
        symm
        convert interfaceIn_eq_sum G H v w e S using 1
        apply Finset.sum_congr (by ext; simp)
        intro a _
        apply Finset.sum_congr (by ext; simp)
        intro b _
        by_cases h : Sum.inr b ∈ S ∧ Sum.inl a ∉ S ∧
          (splice G H v w e).Adj (Sum.inl a) (Sum.inr b) <;> simp [h]
    _ = _ := by omega

/-- Restoring the deleted left vertex outside the cut adds exactly its neighbors in the cut. -/
theorem edgeCutCard_restore_left_outside {w : W} (G : SimpleGraph V) (v : V)
    (S : Finset (Vertex v w)) :
    edgeCutCard G (leftCut v S) =
      leftInternal G v S + neighborCount G (leftCut v S) v := by
  unfold edgeCutCard
  rw [← leftOutside_union_singleton v S, crossCount_union_right]
  · rfl
  · simp [Finset.disjoint_singleton_right]

/-- Restoring the deleted left vertex inside the cut adds exactly its neighbors outside. -/
theorem edgeCutCard_restore_left_inside {w : W} (G : SimpleGraph V) (v : V)
    (S : Finset (Vertex v w)) :
    edgeCutCard G (insert v (leftCut v S)) =
      leftInternal G v S + neighborCount G (leftCut v Sᶜ) v := by
  unfold edgeCutCard
  rw [insert_leftCut_compl, crossCount_insert_left G (not_mem_leftCut v S)]
  exact add_comm _ _

/-- Restoring the deleted right vertex outside the cut adds exactly its neighbors in the cut. -/
theorem edgeCutCard_restore_right_outside {v : V} (H : SimpleGraph W) (w : W)
    (S : Finset (Vertex v w)) :
    edgeCutCard H (rightCut w S) =
      rightInternal H w S + neighborCount H (rightCut w S) w := by
  unfold edgeCutCard
  rw [← rightOutside_union_singleton w S, crossCount_union_right]
  · rfl
  · simp [Finset.disjoint_singleton_right]

/-- Restoring the deleted right vertex inside the cut adds exactly its neighbors outside. -/
theorem edgeCutCard_restore_right_inside {v : V} (H : SimpleGraph W) (w : W)
    (S : Finset (Vertex v w)) :
    edgeCutCard H (insert w (rightCut w S)) =
      rightInternal H w S + neighborCount H (rightCut w Sᶜ) w := by
  unfold edgeCutCard
  rw [insert_rightCut_compl, crossCount_insert_left H (not_mem_rightCut w S)]
  exact add_comm _ _

omit [Fintype W] in
private theorem leftProper {w : W} (v : V) (S : Finset (Vertex v w)) : leftCut v S ≠ Finset.univ := by
  intro h
  exact not_mem_leftCut v S (h ▸ Finset.mem_univ v)

omit [Fintype V] in
private theorem rightProper {v : V} (w : W) (S : Finset (Vertex v w)) : rightCut w S ≠ Finset.univ := by
  intro h
  exact not_mem_rightCut w S (h ▸ Finset.mem_univ w)

private theorem insertLeftProper {v : V} {w : W} {S : Finset (Vertex v w)}
    (hout : (leftSide v Sᶜ).Nonempty) : insert v (leftCut v S) ≠ Finset.univ := by
  intro h
  obtain ⟨a, ha⟩ := hout
  have ha' : a.1 ∈ insert v (leftCut v S) := h ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp ha' with hav | haS
  · exact a.2 hav
  · have hSa : Sum.inl a ∈ S := mem_leftCut_subtype.mp haS
    exact (Finset.mem_compl.mp (mem_leftSide.mp ha)) hSa

private theorem insertRightProper {v : V} {w : W} {S : Finset (Vertex v w)}
    (hout : (rightSide w Sᶜ).Nonempty) : insert w (rightCut w S) ≠ Finset.univ := by
  intro h
  obtain ⟨b, hb⟩ := hout
  have hb' : b.1 ∈ insert w (rightCut w S) := h ▸ Finset.mem_univ _
  rcases Finset.mem_insert.mp hb' with hbw | hbS
  · exact b.2 hbw
  · have hSb : Sum.inr b ∈ S := mem_rightCut_subtype.mp hbS
    exact (Finset.mem_compl.mp (mem_rightSide.mp hb)) hSb

omit [Fintype W] in
private theorem leftCut_nonempty {v : V} {w : W} {S : Finset (Vertex v w)}
    (h : (leftSide v S).Nonempty) : (leftCut v S).Nonempty := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a.1, mem_leftCut_subtype.mpr (mem_leftSide.mp ha)⟩

omit [Fintype V] in
private theorem rightCut_nonempty {v : V} {w : W} {S : Finset (Vertex v w)}
    (h : (rightSide w S).Nonempty) : (rightCut w S).Nonempty := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b.1, mem_rightCut_subtype.mpr (mem_rightSide.mp hb)⟩

private theorem neighborCount_left_outside_add {w : W} (G : SimpleGraph V) (hg : IsCubic G)
    (v : V) (S : Finset (Vertex v w)) :
    neighborCount G (leftCut v S) v + neighborCount G (leftCut v Sᶜ) v = 3 := by
  have h := neighborCount_add_compl G hg (leftCut v S) v
  rw [← leftOutside_union_singleton v S, neighborCount_union] at h
  · have hself : neighborCount G {v} v = 0 := by simp [neighborCount_eq_sum]
    rw [hself, add_zero] at h
    exact h
  · simp [Finset.disjoint_singleton_right]

private theorem neighborCount_right_outside_add {v : V} (H : SimpleGraph W) (hg : IsCubic H)
    (w : W) (S : Finset (Vertex v w)) :
    neighborCount H (rightCut w S) w + neighborCount H (rightCut w Sᶜ) w = 3 := by
  have h := neighborCount_add_compl H hg (rightCut w S) w
  rw [← rightOutside_union_singleton w S, neighborCount_union] at h
  · have hself : neighborCount H {w} w = 0 := by simp [neighborCount_eq_sum]
    rw [hself, add_zero] at h
    exact h
  · simp [Finset.disjoint_singleton_right]

/-- A split left part contributes at least two internal edges after majority restoration. -/
theorem two_le_leftInternal {w : W} (G : SimpleGraph V) (v : V) (S : Finset (Vertex v w))
    (hg : IsCubic G) (hc : HasThreeEdgeCuts G)
    (hin : (leftSide v S).Nonempty) (hout : (leftSide v Sᶜ).Nonempty) :
    2 ≤ leftInternal G v S := by
  by_cases hmaj : 2 ≤ neighborCount G (leftCut v S) v
  · have hcut := hc (insert v (leftCut v S)) (Finset.insert_nonempty _ _)
      (insertLeftProper hout)
    rw [edgeCutCard_restore_left_inside] at hcut
    have hsum := neighborCount_left_outside_add G hg v S
    omega
  · have hcut := hc (leftCut v S) (leftCut_nonempty hin) (leftProper v S)
    rw [edgeCutCard_restore_left_outside] at hcut
    omega

/-- A split right part contributes at least two internal edges after majority restoration. -/
theorem two_le_rightInternal {v : V} (H : SimpleGraph W) (w : W) (S : Finset (Vertex v w))
    (hg : IsCubic H) (hc : HasThreeEdgeCuts H)
    (hin : (rightSide w S).Nonempty) (hout : (rightSide w Sᶜ).Nonempty) :
    2 ≤ rightInternal H w S := by
  by_cases hmaj : 2 ≤ neighborCount H (rightCut w S) w
  · have hcut := hc (insert w (rightCut w S)) (Finset.insert_nonempty _ _)
      (insertRightProper hout)
    rw [edgeCutCard_restore_right_inside] at hcut
    have hsum := neighborCount_right_outside_add H hg w S
    omega
  · have hcut := hc (rightCut w S) (rightCut_nonempty hin) (rightProper w S)
    rw [edgeCutCard_restore_right_outside] at hcut
    omega

private theorem interfaceOut_eq_neighborCount_left (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w S = ∅) :
    interfaceOut G H v w e S = neighborCount G (leftCut v S) v := by
  rw [neighborCount_eq_sum]
  simp only [leftCut, Finset.sum_map]
  unfold interfaceOut
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : G.Adj v a.1
  · have hn : Sum.inr (matchedRight G H e a.1 h) ∉ S := by
      intro hmem
      have hb : matchedRight G H e a.1 h ∈ rightSide w S := mem_rightSide.mpr hmem
      rw [hR] at hb
      exact Finset.notMem_empty _ hb
    have hm : Sum.inr (matchedRight G H e a.1 h) ∈ Sᶜ := Finset.mem_compl.mpr hn
    change (if h' : G.Adj v a.1 then
      (if Sum.inr (matchedRight G H e a.1 h') ∈ Sᶜ then 1 else 0) else 0) =
        if G.Adj v a.1 then 1 else 0
    simp [h, hm]
  · change (if h' : G.Adj v a.1 then
      (if Sum.inr (matchedRight G H e a.1 h') ∈ Sᶜ then 1 else 0) else 0) =
        if G.Adj v a.1 then 1 else 0
    simp [h]

private theorem interfaceIn_eq_neighborCount_left (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w Sᶜ = ∅) :
    interfaceIn G H v w e S = neighborCount G (leftCut v Sᶜ) v := by
  rw [neighborCount_eq_sum]
  simp only [leftCut, Finset.sum_map]
  unfold interfaceIn
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : G.Adj v a.1
  · have hm : Sum.inr (matchedRight G H e a.1 h) ∈ S := by
      by_contra hn
      have hb : matchedRight G H e a.1 h ∈ rightSide w Sᶜ :=
        mem_rightSide.mpr (Finset.mem_compl.mpr hn)
      rw [hR] at hb
      exact Finset.notMem_empty _ hb
    change (if h' : G.Adj v a.1 then
      (if Sum.inr (matchedRight G H e a.1 h') ∈ S then 1 else 0) else 0) =
        if G.Adj v a.1 then 1 else 0
    simp [h, hm]
  · change (if h' : G.Adj v a.1 then
      (if Sum.inr (matchedRight G H e a.1 h') ∈ S then 1 else 0) else 0) =
        if G.Adj v a.1 then 1 else 0
    simp [h]

private theorem interfaceOut_zero (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v S = ∅) :
    interfaceOut G H v w e S = 0 := by
  simp [interfaceOut, hL]

private theorem interfaceIn_zero (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v Sᶜ = ∅) :
    interfaceIn G H v w e S = 0 := by
  simp [interfaceIn, hL]

private theorem interfaceOut_zero_of_right (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w Sᶜ = ∅) :
    interfaceOut G H v w e S = 0 := by
  unfold interfaceOut
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : G.Adj v a.1
  · have hm : Sum.inr (matchedRight G H e a.1 h) ∈ S := by
      by_contra hn
      have hb : matchedRight G H e a.1 h ∈ rightSide w Sᶜ :=
        mem_rightSide.mpr (Finset.mem_compl.mpr hn)
      rw [hR] at hb
      exact Finset.notMem_empty _ hb
    simp [h, hm]
  · simp [h]

private theorem interfaceIn_zero_of_right (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w S = ∅) :
    interfaceIn G H v w e S = 0 := by
  unfold interfaceIn
  apply Finset.sum_eq_zero
  intro a ha
  by_cases h : G.Adj v a.1
  · have hm : Sum.inr (matchedRight G H e a.1 h) ∉ S := by
      intro hmem
      have hb : matchedRight G H e a.1 h ∈ rightSide w S := mem_rightSide.mpr hmem
      rw [hR] at hb
      exact Finset.notMem_empty _ hb
    simp [h, hm]
  · simp [h]

private theorem leftInternal_zero {w : W} (G : SimpleGraph V) (v : V)
    (S : Finset (Vertex v w)) (hL : leftSide v S = ∅) : leftInternal G v S = 0 := by
  have hc : leftCut v S = ∅ := by simp [leftCut, hL]
  simp [leftInternal, hc, crossCount, neighborCount]

private theorem rightInternal_zero {v : V} (H : SimpleGraph W) (w : W)
    (S : Finset (Vertex v w)) (hR : rightSide w S = ∅) : rightInternal H w S = 0 := by
  have hc : rightCut w S = ∅ := by simp [rightCut, hR]
  simp [rightInternal, hc, crossCount, neighborCount]

/-- If the right part is empty, restoring left outside compares the two cuts exactly. -/
theorem edgeCutCard_splice_restore_left_outside (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w S = ∅) :
    edgeCutCard (splice G H v w e) S = edgeCutCard G (leftCut v S) := by
  rw [edgeCutCard_splice_decompose, edgeCutCard_restore_left_outside,
    rightInternal_zero H w S hR, interfaceOut_eq_neighborCount_left G H v w e S hR,
    interfaceIn_zero_of_right G H v w e S hR]
  omega

/-- If the right part is full, restoring left inside compares the two cuts exactly. -/
theorem edgeCutCard_splice_restore_left_inside (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hR : rightSide w Sᶜ = ∅) :
    edgeCutCard (splice G H v w e) S = edgeCutCard G (insert v (leftCut v S)) := by
  rw [edgeCutCard_splice_decompose, edgeCutCard_restore_left_inside]
  have hc : rightCut w Sᶜ = ∅ := by simp [rightCut, hR]
  have hz : rightInternal H w S = 0 := by
    simp [rightInternal, hc, crossCount, neighborCount]
  rw [hz, interfaceOut_zero_of_right G H v w e S hR,
    interfaceIn_eq_neighborCount_left G H v w e S hR]
  omega

private theorem interfaceIn_card (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) :
    interfaceIn G H v w e S = ((leftSide v Sᶜ).filter (fun a =>
      ∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ S)).card := by
  rw [show interfaceIn G H v w e S = ∑ a ∈ leftSide v Sᶜ,
      if (∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ S) then 1 else 0 by
    unfold interfaceIn
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : G.Adj v a.1 <;> simp [h]]
  rw [Finset.sum_boole]
  congr 1

private theorem interfaceOut_card (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) :
    interfaceOut G H v w e S = ((leftSide v S).filter (fun a =>
      ∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ Sᶜ)).card := by
  rw [show interfaceOut G H v w e S = ∑ a ∈ leftSide v S,
      if (∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ Sᶜ) then 1 else 0 by
    unfold interfaceOut
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : G.Adj v a.1 <;> simp [h]]
  rw [Finset.sum_boole]
  congr 1

omit [Fintype V] in
private theorem neighborCount_rightCut_card {v : V} (H : SimpleGraph W) (w : W)
    (B : Finset (Vertex v w)) :
    neighborCount H (rightCut w B) w = ((rightSide w B).filter (fun b => H.Adj w b.1)).card := by
  rw [neighborCount_eq_sum]
  simp only [rightCut, Finset.sum_boole, Finset.filter_map, Finset.card_map,
    Function.comp_def]
  congr 1

private theorem matched_card_eq (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (A B : Finset (Vertex v w)) (hA : leftSide v Aᶜ = ∅) :
    ((leftSide v A).filter (fun a =>
      ∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ B)).card =
      ((rightSide w B).filter (fun b => H.Adj w b.1)).card := by
  apply Finset.card_bij (fun a ha =>
    matchedRight G H e a.1 (Classical.choose (Finset.mem_filter.mp ha).2))
  · intro a ha
    have haP := (Classical.choose_spec (Finset.mem_filter.mp ha).2)
    have haAdj := Classical.choose (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    exact ⟨mem_rightSide.mpr haP, (e ⟨a.1, haAdj⟩).2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := Classical.choose (Finset.mem_filter.mp ha₁).2
    have h₂ := Classical.choose (Finset.mem_filter.mp ha₂).2
    have he : (⟨a₁.1, h₁⟩ : G.neighborSet v) = ⟨a₂.1, h₂⟩ := by
      apply e.injective
      apply Subtype.ext
      exact congrArg (fun b : {y : W // y ≠ w} => b.1) heq
    exact Subtype.ext (congrArg (fun a : G.neighborSet v => a.1) he)
  · intro b hb
    have hbB : Sum.inr b ∈ B := mem_rightSide.mp (Finset.mem_filter.mp hb).1
    have hbAdj : H.Adj w b.1 := (Finset.mem_filter.mp hb).2
    let a : {x : V // x ≠ v} := matchedLeft G H e b.1 hbAdj
    have haAdj : G.Adj v a.1 := (e.symm ⟨b.1, hbAdj⟩).2
    have hab : matchedRight G H e a.1 haAdj = b := by
      apply Subtype.ext
      exact congrArg (fun x : H.neighborSet w => x.1) (e.apply_symm_apply ⟨b.1, hbAdj⟩)
    have haA : Sum.inl a ∈ A := by
      by_contra hn
      have haout : a ∈ leftSide v Aᶜ := mem_leftSide.mpr (Finset.mem_compl.mpr hn)
      rw [hA] at haout
      exact Finset.notMem_empty _ haout
    have ha : a ∈ (leftSide v A).filter (fun a =>
      ∃ ha : G.Adj v a.1, Sum.inr (matchedRight G H e a.1 ha) ∈ B) := by
      apply Finset.mem_filter.mpr
      exact ⟨mem_leftSide.mpr haA, ⟨haAdj, hab ▸ hbB⟩⟩
    refine ⟨a, ha, ?_⟩
    exact hab

private theorem interfaceIn_eq_neighborCount_right (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v S = ∅) :
    interfaceIn G H v w e S = neighborCount H (rightCut w S) w := by
  rw [interfaceIn_card, neighborCount_rightCut_card]
  apply matched_card_eq G H v w e
  simpa using hL

private theorem interfaceOut_eq_neighborCount_right (G : SimpleGraph V)
    (H : SimpleGraph W) (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v Sᶜ = ∅) :
    interfaceOut G H v w e S = neighborCount H (rightCut w Sᶜ) w := by
  rw [interfaceOut_card, neighborCount_rightCut_card]
  exact matched_card_eq G H v w e S Sᶜ hL

/-- If the left part is empty, restoring right outside compares the two cuts exactly. -/
theorem edgeCutCard_splice_restore_right_outside (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v S = ∅) :
    edgeCutCard (splice G H v w e) S = edgeCutCard H (rightCut w S) := by
  rw [edgeCutCard_splice_decompose, edgeCutCard_restore_right_outside,
    leftInternal_zero G v S hL, interfaceOut_zero G H v w e S hL,
    interfaceIn_eq_neighborCount_right G H v w e S hL]
  omega

/-- If the left part is full, restoring right inside compares the two cuts exactly. -/
theorem edgeCutCard_splice_restore_right_inside (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hL : leftSide v Sᶜ = ∅) :
    edgeCutCard (splice G H v w e) S = edgeCutCard H (insert w (rightCut w S)) := by
  rw [edgeCutCard_splice_decompose, edgeCutCard_restore_right_inside]
  have hc : leftCut v Sᶜ = ∅ := by simp [leftCut, hL]
  have hz : leftInternal G v S = 0 := by
    simp [leftInternal, hc, crossCount, neighborCount]
  rw [hz, interfaceIn_zero G H v w e S hL,
    interfaceOut_eq_neighborCount_right G H v w e S hL]
  omega

/-- The cut between the two untouched splice parts has exactly three edges. -/
theorem edgeCutCard_splice_shores (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (hH : IsCubic H) : edgeCutCard (splice G H v w e) (leftShore v w) = 3 := by
  unfold edgeCutCard
  rw [← crossCount_splice_shores G H v w e hH]
  apply congrArg (crossCount (splice G H v w e) (leftShore v w))
  ext z
  cases z <;> simp

private theorem edgeCutCard_compl (G : SimpleGraph V) (s : Finset V) :
    edgeCutCard G sᶜ = edgeCutCard G s := by
  unfold edgeCutCard
  rw [compl_compl]
  exact crossCount_comm G sᶜ s

theorem edgeCutCard_splice_rightShore (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (hH : IsCubic H) : edgeCutCard (splice G H v w e) (rightShore v w) = 3 := by
  let _ : DecidableEq (Vertex v w) := Classical.decEq _
  have hc : rightShore v w = (leftShore v w)ᶜ := by
    ext z
    cases z <;> simp
  calc
    edgeCutCard (splice G H v w e) (rightShore v w) =
        edgeCutCard (splice G H v w e) (leftShore v w)ᶜ :=
      congrArg (edgeCutCard (splice G H v w e)) hc
    _ = edgeCutCard (splice G H v w e) (leftShore v w) :=
      edgeCutCard_compl (splice G H v w e) (leftShore v w)
    _ = 3 := edgeCutCard_splice_shores G H v w e hH

private theorem cut_eq_empty_of_empty_sides {v : V} {w : W} {S : Finset (Vertex v w)}
    (hL : leftSide v S = ∅) (hR : rightSide w S = ∅) : S = ∅ := by
  ext z
  cases z with
  | inl a =>
      have h : Sum.inl a ∉ S := by
        intro hm
        have ha : a ∈ leftSide v S := mem_leftSide.mpr hm
        rw [hL] at ha
        exact Finset.notMem_empty _ ha
      simp [h]
  | inr b =>
      have h : Sum.inr b ∉ S := by
        intro hm
        have hb : b ∈ rightSide w S := mem_rightSide.mpr hm
        rw [hR] at hb
        exact Finset.notMem_empty _ hb
      simp [h]

private theorem cut_eq_univ_of_full_sides {v : V} {w : W} {S : Finset (Vertex v w)}
    (hL : leftSide v Sᶜ = ∅) (hR : rightSide w Sᶜ = ∅) : S = Finset.univ := by
  ext z
  cases z with
  | inl a =>
      have h : Sum.inl a ∈ S := by
        by_contra hn
        have ha : a ∈ leftSide v Sᶜ := mem_leftSide.mpr (Finset.mem_compl.mpr hn)
        rw [hL] at ha
        exact Finset.notMem_empty _ ha
      simp [h]
  | inr b =>
      have h : Sum.inr b ∈ S := by
        by_contra hn
        have hb : b ∈ rightSide w Sᶜ := mem_rightSide.mpr (Finset.mem_compl.mpr hn)
        rw [hR] at hb
        exact Finset.notMem_empty _ hb
      simp [h]

private theorem cut_eq_leftShore {v : V} {w : W} {S : Finset (Vertex v w)}
    (hL : leftSide v Sᶜ = ∅) (hR : rightSide w S = ∅) : S = leftShore v w := by
  ext z
  cases z with
  | inl a =>
      have h : Sum.inl a ∈ S := by
        by_contra hn
        have ha : a ∈ leftSide v Sᶜ := mem_leftSide.mpr (Finset.mem_compl.mpr hn)
        rw [hL] at ha
        exact Finset.notMem_empty _ ha
      simp [h]
  | inr b =>
      have h : Sum.inr b ∉ S := by
        intro hm
        have hb : b ∈ rightSide w S := mem_rightSide.mpr hm
        rw [hR] at hb
        exact Finset.notMem_empty _ hb
      simp [h]

private theorem cut_eq_rightShore {v : V} {w : W} {S : Finset (Vertex v w)}
    (hL : leftSide v S = ∅) (hR : rightSide w Sᶜ = ∅) : S = rightShore v w := by
  ext z
  cases z with
  | inl a =>
      have h : Sum.inl a ∉ S := by
        intro hm
        have ha : a ∈ leftSide v S := mem_leftSide.mpr hm
        rw [hL] at ha
        exact Finset.notMem_empty _ ha
      simp [h]
  | inr b =>
      have h : Sum.inr b ∈ S := by
        by_contra hn
        have hb : b ∈ rightSide w Sᶜ := mem_rightSide.mpr (Finset.mem_compl.mpr hn)
        rw [hR] at hb
        exact Finset.notMem_empty _ hb
      simp [h]

/-- When both punctured parts are split, their two internal contributions already suffice. -/
theorem three_le_edgeCutCard_of_both_split (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hgG : IsCubic G) (hgH : IsCubic H)
    (hcG : HasThreeEdgeCuts G) (hcH : HasThreeEdgeCuts H)
    (hL : (leftSide v S).Nonempty ∧ (leftSide v Sᶜ).Nonempty)
    (hR : (rightSide w S).Nonempty ∧ (rightSide w Sᶜ).Nonempty) :
    3 ≤ edgeCutCard (splice G H v w e) S := by
  rw [edgeCutCard_splice_decompose]
  have hLi := two_le_leftInternal G v S hgG hcG hL.1 hL.2
  have hRi := two_le_rightInternal H w S hgH hcH hR.1 hR.2
  omega

/-- When only the left part is split, restore its deleted vertex on the unsplit right side. -/
theorem three_le_edgeCutCard_of_left_split (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hcG : HasThreeEdgeCuts G)
    (hL : (leftSide v S).Nonempty ∧ (leftSide v Sᶜ).Nonempty)
    (hR : rightSide w S = ∅ ∨ rightSide w Sᶜ = ∅) :
    3 ≤ edgeCutCard (splice G H v w e) S := by
  rcases hR with hR | hR
  · calc
      3 ≤ edgeCutCard G (leftCut v S) :=
        hcG _ (leftCut_nonempty hL.1) (leftProper v S)
      _ = edgeCutCard (splice G H v w e) S :=
        (edgeCutCard_splice_restore_left_outside G H v w e S hR).symm
  · calc
      3 ≤ edgeCutCard G (insert v (leftCut v S)) :=
        hcG _ (Finset.insert_nonempty _ _) (insertLeftProper hL.2)
      _ = edgeCutCard (splice G H v w e) S :=
        (edgeCutCard_splice_restore_left_inside G H v w e S hR).symm

/-- When only the right part is split, restore its deleted vertex on the unsplit left side. -/
theorem three_le_edgeCutCard_of_right_split (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hcH : HasThreeEdgeCuts H)
    (hR : (rightSide w S).Nonempty ∧ (rightSide w Sᶜ).Nonempty)
    (hL : leftSide v S = ∅ ∨ leftSide v Sᶜ = ∅) :
    3 ≤ edgeCutCard (splice G H v w e) S := by
  rcases hL with hL | hL
  · calc
      3 ≤ edgeCutCard H (rightCut w S) :=
        hcH _ (rightCut_nonempty hR.1) (rightProper w S)
      _ = edgeCutCard (splice G H v w e) S :=
        (edgeCutCard_splice_restore_right_outside G H v w e S hL).symm
  · calc
      3 ≤ edgeCutCard H (insert w (rightCut w S)) :=
        hcH _ (Finset.insert_nonempty _ _) (insertRightProper hR.2)
      _ = edgeCutCard (splice G H v w e) S :=
        (edgeCutCard_splice_restore_right_inside G H v w e S hL).symm

/-- A nontrivial cut that splits neither part is precisely one of the two splice shores. -/
theorem three_le_edgeCutCard_of_unsplit (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (S : Finset (Vertex v w)) (hgH : IsCubic H) (hS : S.Nonempty) (hSne : S ≠ Finset.univ)
    (hL : leftSide v S = ∅ ∨ leftSide v Sᶜ = ∅)
    (hR : rightSide w S = ∅ ∨ rightSide w Sᶜ = ∅) :
    3 ≤ edgeCutCard (splice G H v w e) S := by
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · have hs := cut_eq_empty_of_empty_sides hL hR
    rw [hs] at hS
    exact (Finset.not_nonempty_empty hS).elim
  · have hs := cut_eq_rightShore hL hR
    rw [hs, edgeCutCard_splice_rightShore G H v w e hgH]
  · have hs := cut_eq_leftShore hL hR
    rw [hs, edgeCutCard_splice_shores G H v w e hgH]
  · have hs := cut_eq_univ_of_full_sides hL hR
    exact (hSne hs).elim

private theorem left_unsplit_of_not_split {v : V} {w : W} {S : Finset (Vertex v w)}
    (h : ¬((leftSide v S).Nonempty ∧ (leftSide v Sᶜ).Nonempty)) :
    leftSide v S = ∅ ∨ leftSide v Sᶜ = ∅ := by
  by_cases hi : (leftSide v S).Nonempty
  · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp (fun ho => h ⟨hi, ho⟩))
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hi)

private theorem right_unsplit_of_not_split {v : V} {w : W} {S : Finset (Vertex v w)}
    (h : ¬((rightSide w S).Nonempty ∧ (rightSide w Sᶜ).Nonempty)) :
    rightSide w S = ∅ ∨ rightSide w Sᶜ = ∅ := by
  by_cases hi : (rightSide w S).Nonempty
  · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp (fun ho => h ⟨hi, ho⟩))
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hi)

/-- Splicing preserves the property that every proper nonempty cut has at least three edges. -/
theorem hasThreeEdgeCuts_splice (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) (e : G.neighborSet v ≃ H.neighborSet w)
    (hgG : IsCubic G) (hgH : IsCubic H)
    (hcG : HasThreeEdgeCuts G) (hcH : HasThreeEdgeCuts H) :
    HasThreeEdgeCuts (splice G H v w e) := by
  intro S hS hSne
  by_cases hL : (leftSide v S).Nonempty ∧ (leftSide v Sᶜ).Nonempty
  · by_cases hR : (rightSide w S).Nonempty ∧ (rightSide w Sᶜ).Nonempty
    · exact three_le_edgeCutCard_of_both_split G H v w e S hgG hgH hcG hcH hL hR
    · exact three_le_edgeCutCard_of_left_split G H v w e S hcG hL
        (right_unsplit_of_not_split hR)
  · by_cases hR : (rightSide w S).Nonempty ∧ (rightSide w Sᶜ).Nonempty
    · exact three_le_edgeCutCard_of_right_split G H v w e S hcH hR
        (left_unsplit_of_not_split hL)
    · exact three_le_edgeCutCard_of_unsplit G H v w e S hgH hS hSne
        (left_unsplit_of_not_split hL) (right_unsplit_of_not_split hR)

end LargeFugacity.SpliceCuts
