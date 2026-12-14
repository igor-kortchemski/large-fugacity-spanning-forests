module

public import LargeFugacity.CayleyGirth
public import LargeFugacity.CubicCuts
import Mathlib.Tactic

/-!
# Edge connectivity of finite cubic vertex-transitive graphs

This module follows the minimum-cut argument in `large_fugacity.tex`, lines
937--945.  An automorphism translate of a smallest minimum-cut shore which
meets it must equal it.  Consequently the stabilizer is transitive on the
shore, which forces a cut of size at most two to have at most two vertices.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CayleyCuts

open SimpleGraph
open scoped Classical BigOperators

open LargeFugacity.CubicCuts

variable {V : Type*} [Fintype V]

/-- Every ordered pair of vertices is joined by a graph automorphism. -/
def IsVertexTransitive (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ f : G ≃g G, f u = v

/-- The image of a finite vertex set under a permutation. -/
def translate (f : V ≃ V) (s : Finset V) : Finset V := s.map f.toEmbedding

omit [Fintype V] in
@[simp] theorem mem_translate {f : V ≃ V} {s : Finset V} {v : V} :
    v ∈ translate f s ↔ f.symm v ∈ s := by
  simp [translate]

omit [Fintype V] in
@[simp] theorem card_translate (f : V ≃ V) (s : Finset V) :
    (translate f s).card = s.card := by
  simp [translate]

theorem translate_compl (f : V ≃ V) (s : Finset V) :
    translate f sᶜ = (translate f s)ᶜ := by
  ext v
  simp only [mem_translate, Finset.mem_compl]

theorem neighborCount_eq_sum (G : SimpleGraph V) (s : Finset V) (v : V) :
    neighborCount G s v = ∑ w ∈ s, if G.Adj v w then 1 else 0 := by
  unfold neighborCount
  rw [Finset.card_eq_sum_ones]
  simp only [neighborFinset_eq_filter, Finset.filter_filter, Finset.sum_filter]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  ext w
  simp [and_comm]

theorem neighborCount_translate (G : SimpleGraph V) (f : G ≃g G)
    (s : Finset V) (v : V) :
    neighborCount G (translate f s) (f v) = neighborCount G s v := by
  simp only [neighborCount_eq_sum, translate, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro w _
  change (if G.Adj (f v) (f w) then 1 else 0) = _
  rw [f.map_adj_iff]

/-- Edge-boundary cardinality is invariant under graph automorphisms. -/
theorem edgeCutCard_translate (G : SimpleGraph V) (f : G ≃g G) (s : Finset V) :
    edgeCutCard G (translate f s) = edgeCutCard G s := by
  unfold edgeCutCard crossCount
  rw [← translate_compl]
  simp only [translate, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro v _
  change neighborCount G (translate f.toEquiv s) (f v) = _
  exact neighborCount_translate G f s v

/-- Extend a finite sum to all vertices with a zero outside its domain. -/
theorem sum_finset_eq_sum_univ (s : Finset V) (f : V → ℕ) :
    ∑ v ∈ s, f v = ∑ v : V, if v ∈ s then f v else 0 := by
  calc
    ∑ v ∈ s, f v = ∑ v ∈ s, if v ∈ s then f v else 0 := by simp
    _ = ∑ v : V, if v ∈ s then f v else 0 := by
      apply Finset.sum_subset (Finset.subset_univ s)
      intro v _ hv
      simp [hv]

/-- The ordered-pair formula for the edge boundary. -/
theorem edgeCutCard_eq_sum (G : SimpleGraph V) (s : Finset V) :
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

/-- Submodularity of edge-boundary cardinality. -/
theorem edgeCutCard_submodular (G : SimpleGraph V) (s t : Finset V) :
    edgeCutCard G (s ∩ t) + edgeCutCard G (s ∪ t) ≤
      edgeCutCard G s + edgeCutCard G t := by
  simp only [edgeCutCard_eq_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  apply Finset.sum_le_sum
  intro w _
  by_cases hvs : v ∈ s <;> by_cases hvt : v ∈ t <;>
    by_cases hws : w ∈ s <;> by_cases hwt : w ∈ t <;> simp_all

omit [Fintype V] in
/-- A walk whose first vertex lies in `s` cannot cross an edge-free boundary. -/
theorem mem_of_reachable_of_boundary_empty {G : SimpleGraph V} {s : Finset V}
    (hsep : ∀ v ∈ s, ∀ w ∉ s, ¬G.Adj v w) {u v : V} (hu : u ∈ s)
    (huv : G.Reachable u v) : v ∈ s := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact hu
  | cons h p ih =>
      apply ih
      by_contra hv
      exact hsep _ hu _ hv h


/-- The two shores of a cut have the same edge boundary. -/
theorem edgeCutCard_compl (G : SimpleGraph V) (s : Finset V) :
    edgeCutCard G sᶜ = edgeCutCard G s := by
  simp only [edgeCutCard_eq_sum, Finset.mem_compl, not_not]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro w _
  by_cases hvs : v ∈ s <;> by_cases hws : w ∈ s <;>
    by_cases hadj : G.Adj v w <;> simp_all [SimpleGraph.adj_comm]

/-- In a connected graph every proper nonempty shore has a crossing edge. -/
theorem edgeCutCard_pos (G : SimpleGraph V) (hG : G.Connected) {s : Finset V}
    (hs : s.Nonempty) (hsne : s ≠ Finset.univ) : 0 < edgeCutCard G s := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ : ∃ b, b ∉ s := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hsne (Finset.eq_univ_iff_forall.mpr h)
  apply Nat.pos_of_ne_zero
  intro hcut
  apply hb
  apply mem_of_reachable_of_boundary_empty (G := G) (s := s) _ ha (hG.preconnected a b)
  intro v hv w hw hadj
  rw [edgeCutCard_eq_sum] at hcut
  have hwzero := (Finset.sum_eq_zero_iff).mp hcut w (Finset.mem_univ w)
  have hwv := (Finset.sum_eq_zero_iff).mp hwzero v (Finset.mem_univ v)
  simp [hv, hw, hadj.symm] at hwv

/-- An intersecting automorphism translate of a smallest minimum-cut shore
is the shore itself.  The half-order hypothesis also makes the union proper. -/
theorem translate_eq_of_intersects (G : SimpleGraph V)
    {m : ℕ} {s : Finset V} (hs : s.Nonempty) (hsne : s ≠ Finset.univ)
    (hscut : edgeCutCard G s = m)
    (hmincut : ∀ t : Finset V, t.Nonempty → t ≠ Finset.univ → m ≤ edgeCutCard G t)
    (hminsize : ∀ t : Finset V, t.Nonempty → t ≠ Finset.univ →
      edgeCutCard G t = m → s.card ≤ t.card)
    (hhalf : 2 * s.card ≤ Fintype.card V) (f : G ≃g G)
    (hinter : (s ∩ translate f s).Nonempty) : translate f s = s := by
  let t := translate f s
  have htne : t.Nonempty := hinter.mono (Finset.inter_subset_right)
  have hune : (s ∪ t).Nonempty := hs.mono (Finset.subset_union_left)
  have htproper : t ≠ Finset.univ := by
    intro ht
    obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hsne (Finset.eq_univ_iff_forall.mpr h)
    have hfv : f v ∉ t := by simp [t, hv]
    exact hfv (by rw [ht]; exact Finset.mem_univ _)
  have hucard : (s ∪ t).card < Fintype.card V := by
    have hcard := Finset.card_union_add_card_inter s t
    obtain ⟨v, hv⟩ := hinter
    have hicard : 0 < (s ∩ t).card := Finset.card_pos.mpr ⟨v, hv⟩
    change 0 < (s ∩ t).card at hicard
    have htc : t.card = s.card := card_translate f s
    rw [htc] at hcard
    omega
  have huneproper : s ∪ t ≠ Finset.univ := by
    intro hu
    rw [hu, Finset.card_univ] at hucard
    exact (Nat.lt_irrefl _ hucard)
  have hic : m ≤ edgeCutCard G (s ∩ t) := by
    apply hmincut _ hinter
    intro hi
    have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
    have : Finset.univ ⊆ s := by rw [← hi]; exact hsub
    exact hsne (Finset.Subset.antisymm (Finset.subset_univ s) this)
  have huc : m ≤ edgeCutCard G (s ∪ t) := hmincut _ hune huneproper
  have hsubmod := edgeCutCard_submodular G s t
  have htcut : edgeCutCard G t = m := by
    simp only [t, edgeCutCard_translate]
    exact hscut
  rw [hscut, htcut] at hsubmod
  have hicut : edgeCutCard G (s ∩ t) = m := by omega
  have hucut : edgeCutCard G (s ∪ t) = m := by omega
  have hicard : s.card ≤ (s ∩ t).card := by
    apply hminsize _ hinter _ hicut
    intro hi
    have hsub : s ∩ t ⊆ s := Finset.inter_subset_left
    have : Finset.univ ⊆ s := by rw [← hi]; exact hsub
    exact hsne (Finset.Subset.antisymm (Finset.subset_univ s) this)
  have hieq : s ∩ t = s :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left hicard
  have hst : s ⊆ t := by
    intro v hv
    have hvi : v ∈ s ∩ t := by rw [hieq]; exact hv
    exact (Finset.mem_inter.mp hvi).2
  exact (Finset.eq_of_subset_of_card_le hst (by simp [t])).symm


/-- The stabilizer of a smallest minimum-cut shore acts transitively on it. -/
theorem neighborCount_compl_eq_of_mem (G : SimpleGraph V)
    (htrans : IsVertexTransitive G) {m : ℕ} {s : Finset V}
    (hs : s.Nonempty) (hsne : s ≠ Finset.univ) (hscut : edgeCutCard G s = m)
    (hmincut : ∀ t : Finset V, t.Nonempty → t ≠ Finset.univ → m ≤ edgeCutCard G t)
    (hminsize : ∀ t : Finset V, t.Nonempty → t ≠ Finset.univ →
      edgeCutCard G t = m → s.card ≤ t.card)
    (hhalf : 2 * s.card ≤ Fintype.card V) {u v : V} (hu : u ∈ s) (hv : v ∈ s) :
    neighborCount G sᶜ u = neighborCount G sᶜ v := by
  obtain ⟨f, hf⟩ := htrans u v
  have hinter : (s ∩ translate f s).Nonempty := by
    refine ⟨v, Finset.mem_inter.mpr ⟨hv, ?_⟩⟩
    exact Finset.mem_map.mpr ⟨u, hu, hf⟩
  have hstable := translate_eq_of_intersects G hs hsne hscut hmincut hminsize hhalf f hinter
  have hn := neighborCount_translate G f sᶜ u
  rw [translate_compl, hstable, hf] at hn
  exact hn.symm

/-- The cut can also be summed over its shore, counting neighbors outside. -/
theorem edgeCutCard_eq_sum_neighborCount_compl (G : SimpleGraph V) (s : Finset V) :
    edgeCutCard G s = ∑ v ∈ s, neighborCount G sᶜ v := by
  rw [← edgeCutCard_compl G s, edgeCutCard_eq_sum, sum_finset_eq_sum_univ s]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ s
  · simp only [hv, ite_true]
    rw [neighborCount_eq_sum, sum_finset_eq_sum_univ sᶜ]
    apply Finset.sum_congr rfl
    intro w _
    by_cases hw : w ∈ sᶜ <;> simp_all
  · simp [hv]

/-- In a cubic graph, the inside and outside neighbor counts sum to three. -/
theorem neighborCount_add_compl (G : SimpleGraph V) (hg : IsCubic G)
    (s : Finset V) (v : V) :
    neighborCount G s v + neighborCount G sᶜ v = 3 := by
  calc
    neighborCount G s v + neighborCount G sᶜ v = neighborCount G Finset.univ v := by
      simp only [neighborCount_eq_sum]
      rw [add_comm, Finset.sum_compl_add_sum]
    _ = 3 := by simpa [neighborCount] using hg v

/-- Every finite connected cubic vertex-transitive graph has edge connectivity
at least three, in the proper-nonempty-shore formulation. -/
theorem hasThreeEdgeCuts (G : SimpleGraph V) (hG : G.Connected) (hg : IsCubic G)
    (htrans : IsVertexTransitive G) : HasThreeEdgeCuts G := by
  by_contra hthree
  unfold HasThreeEdgeCuts at hthree
  push Not at hthree
  obtain ⟨s₀, hs₀, hs₀ne, hs₀cut⟩ := hthree
  let P : ℕ → Prop := fun n => ∃ s : Finset V,
    s.Nonempty ∧ s ≠ Finset.univ ∧ edgeCutCard G s = n
  have hP : ∃ n, P n := ⟨edgeCutCard G s₀, s₀, hs₀, hs₀ne, rfl⟩
  let m := Nat.find hP
  obtain ⟨t, ht, htne, htcut⟩ := Nat.find_spec hP
  have hmincut : ∀ t : Finset V, t.Nonempty → t ≠ Finset.univ →
      m ≤ edgeCutCard G t := by
    intro u hu hune
    exact Nat.find_le (h := hP) ⟨u, hu, hune, rfl⟩
  have hmle : m ≤ 2 := by
    have h := hmincut s₀ hs₀ hs₀ne
    omega
  let Q : ℕ → Prop := fun n => ∃ s : Finset V,
    s.Nonempty ∧ s ≠ Finset.univ ∧ edgeCutCard G s = m ∧ s.card = n
  have hQ : ∃ n, Q n := ⟨t.card, t, ht, htne, htcut, rfl⟩
  let k := Nat.find hQ
  obtain ⟨s, hs, hsne, hscut, hscard⟩ := Nat.find_spec hQ
  have hminsize : ∀ u : Finset V, u.Nonempty → u ≠ Finset.univ →
      edgeCutCard G u = m → s.card ≤ u.card := by
    intro u hu hune hucut
    have h := Nat.find_le (h := hQ) (show Q u.card from ⟨u, hu, hune, hucut, rfl⟩)
    change k ≤ u.card at h
    omega
  have hscomp : sᶜ.Nonempty := by
    obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hsne (Finset.eq_univ_iff_forall.mpr h)
    exact ⟨v, Finset.mem_compl.mpr hv⟩
  have hscompne : sᶜ ≠ Finset.univ := by
    intro h
    obtain ⟨v, hv⟩ := hs
    have hvc : v ∈ sᶜ := by rw [h]; exact Finset.mem_univ v
    exact (Finset.mem_compl.mp hvc) hv
  have hcompmin := hminsize sᶜ hscomp hscompne (by rw [edgeCutCard_compl, hscut])
  have hhalf : 2 * s.card ≤ Fintype.card V := by
    rw [Finset.card_compl] at hcompmin
    omega
  have hs' := hs
  obtain ⟨a, ha⟩ := hs'
  let d := neighborCount G sᶜ a
  have hn : ∀ v ∈ s, neighborCount G sᶜ v = d := by
    intro v hv
    exact neighborCount_compl_eq_of_mem G htrans hs hsne hscut hmincut hminsize hhalf
      (u := a) (v := v) ha hv |>.symm
  have hprod : s.card * d = m := by
    rw [← hscut, edgeCutCard_eq_sum_neighborCount_compl]
    symm
    calc
      ∑ v ∈ s, neighborCount G sᶜ v = ∑ _v ∈ s, d := Finset.sum_congr rfl hn
      _ = s.card * d := by simp
  have hmpos : 0 < m := by rw [← hscut]; exact edgeCutCard_pos G hG hs hsne
  have hdpos : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hd
    rw [hd, mul_zero] at hprod
    omega
  have hcardd : s.card ≤ s.card * d := Nat.le_mul_of_pos_right _ hdpos
  have hcardle : s.card ≤ 2 := by omega
  have hcases : s.card = 1 ∨ s.card = 2 := by
    have hpos := Finset.card_pos.mpr hs
    omega
  rcases hcases with hcard | hcard
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
    have hx3 := neighborCount_add_compl G hg {x} x
    have hxx : neighborCount G ({x} : Finset V) x = 0 := by
      simp [neighborCount_eq_sum]
    rw [edgeCutCard_eq_sum_neighborCount_compl, Finset.sum_singleton] at hscut
    omega
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx3 := neighborCount_add_compl G hg {x, y} x
    have hy3 := neighborCount_add_compl G hg {x, y} y
    have hxle : neighborCount G ({x, y} : Finset V) x ≤ 1 := by
      rw [neighborCount_eq_sum]
      simp only [Finset.sum_insert, Finset.mem_singleton, hxy, not_false_eq_true,
        Finset.sum_singleton, SimpleGraph.irrefl, ite_false, zero_add]
      split_ifs <;> omega
    have hyle : neighborCount G ({x, y} : Finset V) y ≤ 1 := by
      rw [neighborCount_eq_sum]
      simp only [Finset.mem_singleton, Finset.sum_insert, hxy,
        not_false_eq_true, SimpleGraph.irrefl, ite_false, Finset.sum_singleton, add_zero]
      split_ifs <;> omega
    rw [edgeCutCard_eq_sum_neighborCount_compl] at hscut
    simp only [Finset.sum_insert, Finset.mem_singleton, hxy, not_false_eq_true,
      Finset.sum_singleton] at hscut
    omega

/-- The constructed Cayley graph is cubic in the `CubicCuts` interface. -/
theorem cayleyGraph_isCubic {g : ℕ} (hg : 0 < g) :
    IsCubic (CayleyGirth.cayleyGraph g) := by
  intro v
  rw [SimpleGraph.neighborFinset_def, ← Set.ncard_eq_toFinset_card',
    CayleyGirth.neighborSet_eq_range]
  have hinj : Function.Injective
      (fun a => v * CayleyGirth.cayleyGenerator g a) := by
    intro a b h
    apply CayleyGirth.cayleyGenerator_injective hg
    exact mul_left_cancel h
  rw [Set.ncard_range_of_injective hinj]
  simp

/-- Left multiplication makes every `mulCayley` graph vertex-transitive. -/
theorem cayleyGraph_isVertexTransitive (g : ℕ) :
    IsVertexTransitive (CayleyGirth.cayleyGraph g) := by
  intro u v
  let f : CayleyGirth.cayleyGraph g ≃g CayleyGirth.cayleyGraph g :=
    { toEquiv := Equiv.mulLeft (v * u⁻¹)
      map_rel_iff' := by
        intro a b
        exact SimpleGraph.mulCayley_adj_mul_iff_right }
  refine ⟨f, ?_⟩
  change v * u⁻¹ * u = v
  group

/-- The finite cubic Cayley graphs of large girth have three-edge cuts. -/
theorem hasThreeEdgeCuts_cayleyGraph {g : ℕ} (hg : 0 < g) :
    HasThreeEdgeCuts (CayleyGirth.cayleyGraph g) :=
  hasThreeEdgeCuts _ (CayleyGirth.cayleyGraph_connected g)
    (cayleyGraph_isCubic hg) (cayleyGraph_isVertexTransitive g)

end LargeFugacity.CayleyCuts
