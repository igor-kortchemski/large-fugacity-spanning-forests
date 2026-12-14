module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

/-!
# Edge cuts and vertex cuts in cubic graphs

This module formalizes the counting argument from `large_fugacity.tex`, lines
1043--1049: a finite simple cubic graph all of whose proper nonempty edge cuts
have at least three edges remains connected after deleting any set of at most
two vertices.

For a finset `s`, `edgeCutCard G s` counts crossing edges by their endpoint in
`s`.  Thus every edge is counted once, without division by two.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CubicCuts

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The number of neighbors of `v` lying in `s`. -/
def neighborCount (G : SimpleGraph V) (s : Finset V) (v : V) : ℕ := by
  classical
  exact ((G.neighborFinset v).filter (· ∈ s)).card

/-- The number of edges with one endpoint in `s` and the other in `t`. -/
def crossCount (G : SimpleGraph V) (s t : Finset V) : ℕ := by
  classical
  exact ∑ v ∈ t, neighborCount G s v

/-- The cardinality of the edge boundary of `s`. -/
def edgeCutCard (G : SimpleGraph V) (s : Finset V) : ℕ := by
  classical
  exact crossCount G s sᶜ

/-- Every proper nonempty edge cut has at least three edges. -/
def HasThreeEdgeCuts (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ → 3 ≤ edgeCutCard G s

/-- Every vertex has exactly three neighbors. -/
def IsCubic (G : SimpleGraph V) : Prop :=
  ∀ v, (G.neighborFinset v).card = 3

private theorem neighborCount_eq_sum (G : SimpleGraph V) (s : Finset V) (v : V) :
    neighborCount G s v = ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
  classical
  unfold neighborCount
  rw [Finset.card_eq_sum_ones]
  simp only [neighborFinset_eq_filter, Finset.filter_filter, Finset.sum_filter]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext w
  simp [and_comm]

private theorem crossCount_comm (G : SimpleGraph V) (s t : Finset V) :
    crossCount G s t = crossCount G t s := by
  classical
  simp_rw [crossCount, neighborCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : G.Adj v w
  · have h' : G.Adj w v := h.symm
    simp [h, h']
  · have h' : ¬G.Adj w v := fun h' => h h'.symm
    simp [h, h']

private theorem crossCount_union_right (G : SimpleGraph V) {s t u : Finset V}
    (htu : Disjoint t u) :
    crossCount G s (t ∪ u) = crossCount G s t + crossCount G s u := by
  classical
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
  classical
  rw [crossCount_comm, crossCount_insert_right G hvs, crossCount_comm G t s]

private theorem edgeCutCard_eq_crossCount (G : SimpleGraph V) {s t : Finset V}
    (hst : Disjoint s t) (hcover : s ∪ t = Finset.univ) :
    edgeCutCard G s = crossCount G s t := by
  classical
  unfold edgeCutCard
  congr 1
  ext v
  have hv := Finset.ext_iff.mp hcover v
  simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hv
  simp only [Finset.mem_compl]
  constructor
  · intro hvs
    exact hv.resolve_left hvs
  · intro hvt hvs
    exact Finset.disjoint_left.mp hst hvs hvt

private theorem neighborCount_union (G : SimpleGraph V) {s t : Finset V} (v : V)
    (hst : Disjoint s t) :
    neighborCount G (s ∪ t) v = neighborCount G s v + neighborCount G t v := by
  classical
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

private theorem neighborCount_eq_three_add (G : SimpleGraph V) (hg : IsCubic G)
    {s t : Finset V} (v : V) (hst : Disjoint s t)
    (hcover : s ∪ t = Finset.univ) :
    neighborCount G s v + neighborCount G t v = 3 := by
  classical
  rw [← neighborCount_union G v hst, hcover]
  simpa [neighborCount] using hg v

private theorem neighborCount_singleton (G : SimpleGraph V) (v w : V) :
    neighborCount G {v} w = if G.Adj w v then 1 else 0 := by
  classical
  rw [neighborCount_eq_sum, Finset.sum_singleton]

private theorem crossCount_eq_zero_of_not_adj (G : SimpleGraph V) {s t : Finset V}
    (h : ∀ v ∈ s, ∀ w ∈ t, ¬G.Adj v w) : crossCount G s t = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro w hwt
  unfold neighborCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv hvs
  exact h v hvs w hwt ((SimpleGraph.mem_neighborFinset G w v).mp hv).symm


private theorem edgeCutCard_restore (G : SimpleGraph V) {C R : Finset V} {x y : V}
    (hxy : x ≠ y) (hxC : x ∉ C) (hyC : y ∉ C) (hxR : x ∉ R) (hyR : y ∉ R)
    (hCR : Disjoint C R) (hcover : C ∪ R ∪ {x, y} = Finset.univ)
    (hsep : ∀ c ∈ C, ∀ r ∈ R, ¬G.Adj c r) (hxyAdj : ¬G.Adj x y) :
    edgeCutCard G (insert x C) = neighborCount G R x + neighborCount G C y := by
  classical
  have hdis : Disjoint (insert x C) (insert y R) := by
    simp only [Finset.disjoint_left, Finset.mem_insert]
    intro v hvA hvB
    rcases hvA with rfl | hvC <;> rcases hvB with rfl | hvR
    · exact hxy rfl
    · exact hxR hvR
    · exact hyC hvC
    · exact Finset.disjoint_left.mp hCR hvC hvR
  have hcover' : insert x C ∪ insert y R = Finset.univ := by
    ext v
    have hv := Finset.ext_iff.mp hcover v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true] at hv ⊢
    tauto
  rw [edgeCutCard_eq_crossCount G hdis hcover', crossCount_insert_left G hxC,
    crossCount_insert_right G (s := C) hyR, crossCount_eq_zero_of_not_adj G hsep]
  have hyR' : Disjoint ({y} : Finset V) R := by simp [hyR]
  rw [show insert y R = {y} ∪ R from rfl, neighborCount_union G x hyR',
    neighborCount_singleton]
  simp [hxyAdj]

/-- Two deleted vertices cannot separate a cubic graph with three-edge cuts.
If they are adjacent, at most four edges leave them.  Otherwise each shore has
exactly three boundary edges, and restoring a vertex on a majority shore gives
a cut of size at most two. -/
theorem no_separation_pair (G : SimpleGraph V) (hg : IsCubic G)
    (hc : HasThreeEdgeCuts G) {C R : Finset V} {x y : V} (hxy : x ≠ y)
    (hCR : Disjoint C R) (hCD : Disjoint C {x, y}) (hRD : Disjoint R {x, y})
    (hcover : C ∪ R ∪ {x, y} = Finset.univ) (hC : C.Nonempty) (hR : R.Nonempty)
    (hsep : ∀ c ∈ C, ∀ r ∈ R, ¬G.Adj c r) : False := by
  classical
  have hxC : x ∉ C := by simp only [Finset.disjoint_left, Finset.mem_insert,
    Finset.mem_singleton] at hCD; exact fun h => hCD h (Or.inl rfl)
  have hyC : y ∉ C := by simp only [Finset.disjoint_left, Finset.mem_insert,
    Finset.mem_singleton] at hCD; exact fun h => hCD h (Or.inr rfl)
  have hxR : x ∉ R := by simp only [Finset.disjoint_left, Finset.mem_insert,
    Finset.mem_singleton] at hRD; exact fun h => hRD h (Or.inl rfl)
  have hyR : y ∉ R := by simp only [Finset.disjoint_left, Finset.mem_insert,
    Finset.mem_singleton] at hRD; exact fun h => hRD h (Or.inr rfl)
  have hCdis : Disjoint C (R ∪ {x, y}) := Finset.disjoint_union_right.mpr ⟨hCR, hCD⟩
  have hRdis : Disjoint R (C ∪ {x, y}) :=
    Finset.disjoint_union_right.mpr ⟨hCR.symm, hRD⟩
  have hCcover : C ∪ (R ∪ {x, y}) = Finset.univ := by
    simpa only [Finset.union_assoc] using hcover
  have hRcover : R ∪ (C ∪ {x, y}) = Finset.univ := by
    ext v
    have hv := Finset.ext_iff.mp hcover v
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_univ, iff_true] at hv ⊢
    tauto
  have hCne : C ≠ Finset.univ := by
    intro h
    obtain ⟨r, hr⟩ := hR
    have : r ∈ C := by rw [h]; exact Finset.mem_univ r
    exact Finset.disjoint_left.mp hCR this hr
  have hRne : R ≠ Finset.univ := by
    intro h
    obtain ⟨c, hc'⟩ := hC
    have : c ∈ R := by rw [h]; exact Finset.mem_univ c
    exact Finset.disjoint_left.mp hCR hc' this
  have hcutC := hc C hC hCne
  have hcutR := hc R hR hRne
  have hcutCeq : edgeCutCard G C = neighborCount G C x + neighborCount G C y := by
    rw [edgeCutCard_eq_crossCount G hCdis hCcover,
      crossCount_union_right G hRD, crossCount_eq_zero_of_not_adj G hsep,
      crossCount_insert_right G (s := C) (t := ({y} : Finset V)) (by simp [hxy])]
    simp [crossCount]
  have hcutReq : edgeCutCard G R = neighborCount G R x + neighborCount G R y := by
    rw [edgeCutCard_eq_crossCount G hRdis hRcover,
      crossCount_union_right G hCD,
      crossCount_eq_zero_of_not_adj G (fun r hr c hc' hadj => hsep c hc' r hr hadj.symm),
      crossCount_insert_right G (s := R) (t := ({y} : Finset V)) (by simp [hxy])]
    simp [crossCount]
  have hx3 := neighborCount_eq_three_add G hg x hCdis hCcover
  have hy3 := neighborCount_eq_three_add G hg y hCdis hCcover
  rw [neighborCount_union G x hRD] at hx3
  rw [neighborCount_union G y hRD] at hy3
  have hxx : neighborCount G {x, y} x = if G.Adj x y then 1 else 0 := by
    rw [show ({x, y} : Finset V) = {x} ∪ {y} from rfl,
      neighborCount_union G x (by simp [hxy]), neighborCount_singleton,
      neighborCount_singleton]
    simp
  have hyy : neighborCount G {x, y} y = if G.Adj y x then 1 else 0 := by
    rw [show ({x, y} : Finset V) = {x} ∪ {y} from rfl,
      neighborCount_union G y (by simp [hxy]), neighborCount_singleton,
      neighborCount_singleton]
    simp
  rw [hxx] at hx3
  rw [hyy] at hy3
  by_cases hxyAdj : G.Adj x y
  · simp [hxyAdj, hxyAdj.symm] at hx3 hy3
    omega
  · have hxyAdj' : ¬G.Adj y x := fun h => hxyAdj h.symm
    simp [hxyAdj, hxyAdj'] at hx3 hy3
    have hcutCthree : edgeCutCard G C = 3 := by omega
    have hcutRthree : edgeCutCard G R = 3 := by omega
    have hmajor : 2 ≤ neighborCount G C x ∨ 2 ≤ neighborCount G R x := by omega
    rcases hmajor with hmajor | hmajor
    · have hrestore := edgeCutCard_restore G hxy hxC hyC hxR hyR hCR hcover hsep hxyAdj
      have hS : (insert x C).Nonempty := Finset.insert_nonempty _ _
      have hT : (insert y R).Nonempty := Finset.insert_nonempty _ _
      have hdis : Disjoint (insert x C) (insert y R) := by
        simp only [Finset.disjoint_left, Finset.mem_insert]
        intro v hvA hvB
        rcases hvA with rfl | hvC <;> rcases hvB with rfl | hvR
        · exact hxy rfl
        · exact hxR hvR
        · exact hyC hvC
        · exact Finset.disjoint_left.mp hCR hvC hvR
      have hSne : insert x C ≠ Finset.univ := by
        intro h
        obtain ⟨r, hr⟩ := hT
        have : r ∈ insert x C := by rw [h]; exact Finset.mem_univ r
        exact Finset.disjoint_left.mp hdis this hr
      have := hc (insert x C) hS hSne
      omega
    · have hrestore := edgeCutCard_restore G hxy hxR hyR hxC hyC hCR.symm
        (by simpa only [Finset.union_comm C R] using hcover)
        (fun r hr c hc' hadj => hsep c hc' r hr hadj.symm) hxyAdj
      have hS : (insert x R).Nonempty := Finset.insert_nonempty _ _
      have hT : (insert y C).Nonempty := Finset.insert_nonempty _ _
      have hdis : Disjoint (insert x R) (insert y C) := by
        simp only [Finset.disjoint_left, Finset.mem_insert]
        intro v hvA hvB
        rcases hvA with rfl | hvR <;> rcases hvB with rfl | hvC
        · exact hxy rfl
        · exact hxC hvC
        · exact hyR hvR
        · exact Finset.disjoint_left.mp hCR hvC hvR
      have hSne : insert x R ≠ Finset.univ := by
        intro h
        obtain ⟨c, hc'⟩ := hT
        have : c ∈ insert x R := by rw [h]; exact Finset.mem_univ c
        exact Finset.disjoint_left.mp hdis this hc'
      have := hc (insert x R) hS hSne
      omega


private theorem no_separation_singleton (G : SimpleGraph V) (hg : IsCubic G)
    (hc : HasThreeEdgeCuts G) {C R : Finset V} {x : V}
    (hCR : Disjoint C R) (hCD : Disjoint C {x}) (hRD : Disjoint R {x})
    (hcover : C ∪ R ∪ {x} = Finset.univ) (hC : C.Nonempty) (hR : R.Nonempty)
    (hsep : ∀ c ∈ C, ∀ r ∈ R, ¬G.Adj c r) : False := by
  classical
  have hCdis : Disjoint C (R ∪ {x}) := Finset.disjoint_union_right.mpr ⟨hCR, hCD⟩
  have hRdis : Disjoint R (C ∪ {x}) :=
    Finset.disjoint_union_right.mpr ⟨hCR.symm, hRD⟩
  have hCcover : C ∪ (R ∪ {x}) = Finset.univ := by
    simpa only [Finset.union_assoc] using hcover
  have hRcover : R ∪ (C ∪ {x}) = Finset.univ := by
    ext v
    have hv := Finset.ext_iff.mp hcover v
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_univ, iff_true] at hv ⊢
    tauto
  have hCne : C ≠ Finset.univ := by
    intro h
    obtain ⟨r, hr⟩ := hR
    have hrC : r ∈ C := by rw [h]; exact Finset.mem_univ r
    exact Finset.disjoint_left.mp hCR hrC hr
  have hRne : R ≠ Finset.univ := by
    intro h
    obtain ⟨c, hc'⟩ := hC
    have hcR : c ∈ R := by rw [h]; exact Finset.mem_univ c
    exact Finset.disjoint_left.mp hCR hc' hcR
  have hcutC := hc C hC hCne
  have hcutR := hc R hR hRne
  have hcutCeq : edgeCutCard G C = neighborCount G C x := by
    rw [edgeCutCard_eq_crossCount G hCdis hCcover,
      crossCount_union_right G hRD, crossCount_eq_zero_of_not_adj G hsep]
    simp [crossCount]
  have hcutReq : edgeCutCard G R = neighborCount G R x := by
    rw [edgeCutCard_eq_crossCount G hRdis hRcover,
      crossCount_union_right G hCD,
      crossCount_eq_zero_of_not_adj G (fun r hr c hc' hadj => hsep c hc' r hr hadj.symm)]
    simp [crossCount]
  have hx3 := neighborCount_eq_three_add G hg x hCdis hCcover
  rw [neighborCount_union G x hRD] at hx3
  have hxx : neighborCount G {x} x = 0 := by simp [neighborCount_singleton]
  rw [hxx] at hx3
  omega

/-- Deleting at most two vertices cannot create two nonempty shores with no
edge between them. -/
theorem no_separation_of_card_le_two (G : SimpleGraph V) (hg : IsCubic G)
    (hc : HasThreeEdgeCuts G) {D C R : Finset V} (hD : D.card ≤ 2)
    (hCR : Disjoint C R) (hCD : Disjoint C D) (hRD : Disjoint R D)
    (hcover : C ∪ R ∪ D = Finset.univ) (hC : C.Nonempty) (hR : R.Nonempty)
    (hsep : ∀ c ∈ C, ∀ r ∈ R, ¬G.Adj c r) : False := by
  classical
  have hcases : D.card = 0 ∨ D.card = 1 ∨ D.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hCD hcover
    have hcu : C ≠ Finset.univ := by
      intro h
      obtain ⟨r, hr⟩ := hR
      have hrC : r ∈ C := by rw [h]; exact Finset.mem_univ r
      exact Finset.disjoint_left.mp hCR hrC hr
    have hcut := hc C hC hcu
    have hcover' : C ∪ R = Finset.univ := by simpa using hcover
    rw [edgeCutCard_eq_crossCount G hCR hcover', crossCount_eq_zero_of_not_adj G hsep] at hcut
    omega
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    exact no_separation_singleton G hg hc hCR hCD hRD hcover hC hR hsep
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
    exact no_separation_pair G hg hc hxy hCR hCD hRD hcover hC hR hsep

end LargeFugacity.CubicCuts
