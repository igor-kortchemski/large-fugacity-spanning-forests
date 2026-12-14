module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Tactic

/-!
# The completion ring in Lemma `lem:complete`

The free places at a vertex are represented by an actual finite type.  A
`PortCycle` is an enumeration of all free places by an even cycle which
alternates the two old colour classes.  The graph `completion` is explicit:
its edges are the old edges, the spokes, and the edges of the new cycle.

The directed arc boundary counts every undirected crossing edge once, from
its shore of departure.  This makes it possible to keep the three kinds of
edges separate in the cut argument.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CompletionRing

open SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

/-- The number of unused places at a vertex of a subcubic graph. -/
def missingPlaces (G : SimpleGraph V) (v : V) : ℕ := 3 - G.degree v

/-- The number of unused places with both endpoints constrained to `s`. -/
def missingCount (G : SimpleGraph V) (s : Finset V) : ℕ :=
  ∑ v ∈ s, missingPlaces G v

/-- The directed edge boundary.  Every crossing edge occurs exactly once. -/
def arcBoundary (G : SimpleGraph V) (s : Finset V) : Finset (V × V) :=
  Finset.univ.filter fun e => e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2

/-- The number of edges crossing from `s` to its complement. -/
def cutCard (G : SimpleGraph V) (s : Finset V) : ℕ := (arcBoundary G s).card

@[simp] theorem mem_arcBoundary {G : SimpleGraph V} {s : Finset V} {e : V × V} :
    e ∈ arcBoundary G s ↔ e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2 := by
  simp [arcBoundary]

/-- The free places in a subcubic graph, with multiple places at one vertex
kept distinct by their index. -/
def FreeStub (G : SimpleGraph V) := Σ v, Fin (missingPlaces G v)

instance (G : SimpleGraph V) : Fintype (FreeStub G) := by
  unfold FreeStub
  infer_instance

/-- The old vertex carrying a free place. -/
def stubVertex {G : SimpleGraph V} (s : FreeStub G) : V := s.1

/-- The free places based in a given shore. -/
def stubsIn (G : SimpleGraph V) (s : Finset V) : Finset (FreeStub G) :=
  Finset.univ.filter fun p => stubVertex p ∈ s

/-- Every cycle contains at least three degree-two vertices. -/
def HasThreeDegreeTwoOnCycles (G : SimpleGraph V) : Prop :=
  ∀ (n : ℕ) (_ : 3 ≤ n) (f : SimpleGraph.Copy (cycleGraph n) G),
    3 ≤ (Finset.univ.filter fun i => G.degree (f i) = 2).card

private theorem degree_add_missingPlaces {G : SimpleGraph V} {v : V}
    (hv : G.degree v ≤ 3) : G.degree v + missingPlaces G v = 3 := by
  unfold missingPlaces
  omega

private theorem sum_degree_add_missing (G : SimpleGraph V) (s : Finset V)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    (∑ v ∈ s, G.degree v) + missingCount G s = 3 * s.card := by
  rw [missingCount, ← Finset.sum_add_distrib]
  simp_rw [degree_add_missingPlaces (hdeg _)]
  simp [Nat.mul_comm]

private theorem degree_induce_eq_card_filter (G : SimpleGraph V) (s : Finset V)
    (v : s) :
    (G.induce (↑s : Set V)).degree v = ((G.neighborFinset (v : V)).filter (· ∈ s)).card := by
  calc
    (G.induce (↑s : Set V)).degree v = ((G.induce (↑s : Set V)).neighborFinset v).card :=
      ((G.induce (↑s : Set V)).card_neighborFinset_eq_degree (v := v)).symm
    _ = (((G.induce (↑s : Set V)).neighborFinset v).map
        (Function.Embedding.subtype (· ∈ (↑s : Set V)))).card := (Finset.card_map _).symm
    _ = ((G.neighborFinset (v : V)).filter (· ∈ s)).card := by
      convert congrArg Finset.card
        (SimpleGraph.map_neighborFinset_induce (G := G) (s := (↑s : Set V)) v) using 1
      case e'_2 =>
        congr 3
        exact Subsingleton.elim _ _
      case e'_3 =>
        congr 1
        ext x
        simp

private theorem sum_degrees_split (G : SimpleGraph V) (s : Finset V) :
    (∑ v ∈ s, G.degree v) =
      (∑ v : s, (G.induce (↑s : Set V)).degree v) + cutCard G s := by
  classical
  rw [cutCard, arcBoundary]
  have hcut : (Finset.univ.filter fun e : V × V =>
      e.1 ∈ s ∧ e.2 ∉ s ∧ G.Adj e.1 e.2).card =
      ∑ v ∈ s, ((G.neighborFinset v).filter (· ∉ s)).card := by
    simp only [Finset.card_filter, SimpleGraph.neighborFinset_eq_filter,
      Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    rw [← Finset.sum_subset (Finset.subset_univ s) (f := fun v =>
      ∑ w, if v ∈ s ∧ w ∉ s ∧ G.Adj v w then 1 else 0)]
    · apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro w hw
      by_cases hmem : w ∈ s <;> by_cases hadj : G.Adj v w <;>
        simp [hv, hmem, hadj]
    · intro v _ hv
      simp [hv]
  rw [hcut]
  have hsum : ∑ v : s, (G.induce (↑s : Set V)).degree v =
      ∑ v ∈ s, ((G.neighborFinset v).filter (· ∈ s)).card := by
    rw [← Finset.sum_attach s]
    exact Finset.sum_congr rfl fun v _ => degree_induce_eq_card_filter G s v
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  simpa [SimpleGraph.card_neighborFinset_eq_degree] using
    (Finset.card_filter_add_card_filter_not (s := G.neighborFinset v) (p := (· ∈ s))).symm

/-- The arithmetic identity behind equation `eq:deficit`. -/
theorem cut_add_missing_add_twice_edges (G : SimpleGraph V) (s : Finset V)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    cutCard G s + missingCount G s +
        2 * (G.induce (↑s : Set V)).edgeFinset.card = 3 * s.card := by
  have hsplit := sum_degrees_split G s
  have hsum := sum_degree_add_missing G s hdeg
  have hhandshake := (G.induce (↑s : Set V)).sum_degrees_eq_twice_card_edges
  let e : s ≃ (↑s : Set V) :=
    { toFun := fun v => ⟨v, v.2⟩
      invFun := fun v => ⟨v, v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hdegree : (∑ v : s, (G.induce (↑s : Set V)).degree v) =
      ∑ v : (↑s : Set V), (G.induce (↑s : Set V)).degree v := by
    apply Fintype.sum_equiv e
    intro v
    rfl
  omega

private theorem card_edges_lt_of_isAcyclic {W : Type*} [Fintype W]
    (G : SimpleGraph W) (hG : G.IsAcyclic) [Nonempty W] :
    G.edgeFinset.card < Fintype.card W := by
  obtain ⟨T, hGT, hT⟩ :=
    (⊤ : SimpleGraph W).exists_maximal_isAcyclic_of_le_isAcyclic le_top hG
  have hT' : T.IsTree := by
    rw [← maximal_isAcyclic_iff_isTree]
    refine ⟨hT.1.2, ?_⟩
    intro H hH hTH
    exact hT.2 ⟨le_top, hH⟩ hTH
  have hcard := hT'.card_edgeFinset
  have hsub : G.edgeFinset.card ≤ T.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hGT)
  omega

/-- Equation `eq:deficit` from the source condition on cycles. -/
theorem three_le_cut_add_missing (G : SimpleGraph V) (s : Finset V)
    (hs : s.Nonempty) (hdeg : ∀ v, G.degree v ≤ 3)
    (hcycle : HasThreeDegreeTwoOnCycles G) :
    3 ≤ cutCard G s + missingCount G s := by
  classical
  by_cases hac : (G.induce (↑s : Set V)).IsAcyclic
  · let _ : Nonempty s := Finset.nonempty_coe_sort.mpr hs
    have he : (G.induce (↑s : Set V)).edgeFinset.card < s.card := by
      have h := card_edges_lt_of_isAcyclic (G.induce (↑s : Set V)) hac
      convert h using 1
      · congr 1
      · simp
    have hid := cut_add_missing_add_twice_edges G s hdeg
    omega
  · rw [SimpleGraph.isAcyclic_iff_free_cycleGraph] at hac
    push Not at hac
    obtain ⟨n, hn, hf⟩ := hac
    obtain ⟨f⟩ := hf
    let f' : SimpleGraph.Copy (cycleGraph n) G :=
      (SimpleGraph.Copy.induce G (↑s : Set V)).comp f
    have hc := hcycle n hn f'
    have himage : Finset.univ.image (fun i => (f i : V)) ⊆ s := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact (f i).2
    have hcard : (Finset.univ.filter fun i => G.degree (f' i) = 2).card ≤
        missingCount G s := by
      calc
        (Finset.univ.filter fun i => G.degree (f' i) = 2).card =
            ∑ i ∈ Finset.univ.filter (fun i => G.degree (f' i) = 2), 1 := by simp
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i => G.degree (f' i) = 2),
            missingPlaces G (f' i) := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' := (Finset.mem_filter.mp hi).2
          unfold missingPlaces
          omega
        _ ≤ ∑ i, missingPlaces G (f' i) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          simp
        _ = ∑ i, missingPlaces G ((f i : V)) := rfl
        _ = ∑ v ∈ Finset.univ.image (fun i => (f i : V)), missingPlaces G v := by
          rw [Finset.sum_image]
          intro i _ j _ hij
          exact f.injective (Subtype.ext hij)
        _ ≤ missingCount G s := by
          apply Finset.sum_le_sum_of_subset_of_nonneg himage
          simp
    omega

/-- The subtraction form of equation `eq:deficit`. -/
theorem cut_add_missing_eq (G : SimpleGraph V) (s : Finset V)
    (hdeg : ∀ v, G.degree v ≤ 3) :
    cutCard G s + missingCount G s =
      3 * s.card - 2 * (G.induce (↑s : Set V)).edgeFinset.card := by
  have h := cut_add_missing_add_twice_edges G s hdeg
  omega

/-- An alternating enumeration of all free places on an even cycle. -/
structure PortCycle (G : SimpleGraph V) (c : G.Coloring Bool) (b : ℕ) where
  port : Fin b ≃ FreeStub G
  port_color (i : Fin b) : c (stubVertex (port i)) = decide (i.val % 2 = 0)

/-- The explicit old-graph-plus-spokes-plus-cycle construction. -/
def completion (G : SimpleGraph V) {b : ℕ} (port : Fin b ≃ FreeStub G) :
    SimpleGraph (V ⊕ Fin b) where
  Adj x y := match x, y with
    | Sum.inl v, Sum.inl w => G.Adj v w
    | Sum.inl v, Sum.inr j => v = stubVertex (port j)
    | Sum.inr i, Sum.inl w => stubVertex (port i) = w
    | Sum.inr i, Sum.inr j => (cycleGraph b).Adj i j
  symm := ⟨by
    rintro (v | i) (w | j) h
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨by
    rintro (v | i) h
    · exact G.loopless.irrefl v h
    · exact (cycleGraph b).loopless.irrefl i h⟩

@[simp] theorem completion_adj_inl_inl (G : SimpleGraph V) {b : ℕ}
    (port : Fin b ≃ FreeStub G) (v w : V) :
    (completion G port).Adj (Sum.inl v) (Sum.inl w) ↔ G.Adj v w := Iff.rfl

@[simp] theorem completion_adj_inl_inr (G : SimpleGraph V) {b : ℕ}
    (port : Fin b ≃ FreeStub G) (v : V) (j : Fin b) :
    (completion G port).Adj (Sum.inl v) (Sum.inr j) ↔ v = stubVertex (port j) := Iff.rfl

@[simp] theorem completion_adj_inr_inl (G : SimpleGraph V) {b : ℕ}
    (port : Fin b ≃ FreeStub G) (i : Fin b) (w : V) :
    (completion G port).Adj (Sum.inr i) (Sum.inl w) ↔ stubVertex (port i) = w := Iff.rfl

@[simp] theorem completion_adj_inr_inr (G : SimpleGraph V) {b : ℕ}
    (port : Fin b ≃ FreeStub G) (i j : Fin b) :
    (completion G port).Adj (Sum.inr i) (Sum.inr j) ↔ (cycleGraph b).Adj i j := Iff.rfl

/-- The colour opposite to the old endpoint is used at each cycle vertex. -/
def completionColor (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) : V ⊕ Fin b → Bool
  | Sum.inl v => c v
  | Sum.inr i => !(c (stubVertex (P.port i)))

/-- The explicit completion is bipartite with the old colours on old vertices. -/
def completionColoring (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (hb : Even b) : (completion G P.port).Coloring Bool := by
  refine SimpleGraph.Coloring.mk (completionColor G P) ?_
  rintro (v | i) (w | j) hadj
  · change c v ≠ c w
    exact c.valid hadj
  · change c v ≠ !(c (stubVertex (P.port j)))
    change v = stubVertex (P.port j) at hadj
    rw [hadj]
    cases h : c (stubVertex (P.port j)) <;> simp
  · simp only [completionColor]
    change stubVertex (P.port i) = w at hadj
    rw [hadj]
    cases h : c (stubVertex (P.port i)) <;> simp
  · have hc := (cycleGraph.bicoloring_of_even b hb).valid hadj
    simp only [completionColor]
    rw [P.port_color, P.port_color]
    change decide (i.val % 2 = 0) ≠ decide (j.val % 2 = 0) at hc
    cases hi : decide (i.val % 2 = 0) <;> cases hj : decide (j.val % 2 = 0) <;>
      simp_all

/-- Interleave two equal families of free places in alternating colours. -/
noncomputable def interleavePorts (G : SimpleGraph V) {c : G.Coloring Bool}
    {k : ℕ}
    (e₀ : Fin k ≃ {p : FreeStub G // c (stubVertex p) = true})
    (e₁ : Fin k ≃ {p : FreeStub G // ¬c (stubVertex p) = true}) :
    Fin (k * 2) ≃ FreeStub G :=
  finProdFinEquiv.symm.trans <|
    (Equiv.prodComm (Fin k) (Fin 2)).trans <|
    (Equiv.prodCongr finTwoEquiv (Equiv.refl (Fin k))).trans <|
    (Equiv.boolProdEquivSum (Fin k)).trans <|
    (e₀.sumCongr e₁).trans (Equiv.sumCompl _)

theorem interleavePorts_color (G : SimpleGraph V) {c : G.Coloring Bool}
    {k : ℕ}
    (e₀ : Fin k ≃ {p : FreeStub G // c (stubVertex p) = true})
    (e₁ : Fin k ≃ {p : FreeStub G // ¬c (stubVertex p) = true})
    (i : Fin (k * 2)) :
    c (stubVertex (interleavePorts G e₀ e₁ i)) = decide (i.val % 2 = 0) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (finProdFinEquiv (m := k) (n := 2)).surjective i
  fin_cases t
  · have hmod : (⟨2 * j.val, by omega⟩ : Fin (k * 2)).modNat = 0 := by
      apply Fin.ext
      simp
    simp [interleavePorts, finProdFinEquiv, finTwoEquiv, Equiv.boolProdEquivSum, hmod]
    exact (e₀ _).property
  · have hmod : (⟨1 + 2 * j.val, by omega⟩ : Fin (k * 2)).modNat = 1 := by
      apply Fin.ext
      simp [Nat.add_mod]
    simp [interleavePorts, finProdFinEquiv, finTwoEquiv, Equiv.boolProdEquivSum, hmod]
    exact Bool.eq_false_of_not_eq_true (e₁ _).property

/-- The interleaving really is an alternating cycle enumeration. -/
def alternatingPortCycle (G : SimpleGraph V) {c : G.Coloring Bool} {k : ℕ}
    (e₀ : Fin k ≃ {p : FreeStub G // c (stubVertex p) = true})
    (e₁ : Fin k ≃ {p : FreeStub G // ¬c (stubVertex p) = true}) :
    PortCycle G c (k * 2) where
  port := interleavePorts G e₀ e₁
  port_color := interleavePorts_color G e₀ e₁



private theorem exists_arcBoundary_of_walk {W : Type*} [Fintype W]
    (G : SimpleGraph W) (s : Finset W) {u v : W} (p : G.Walk u v) :
    u ∈ s → v ∉ s → ∃ e ∈ arcBoundary G s, True := by
  induction p with
  | nil => intro hu hv; exact (hv hu).elim
  | @cons u v w huv p ih =>
      intro hu hw
      by_cases hv : v ∈ s
      · exact ih hv hw
      · exact ⟨(u, v), by simp [hu, hv, huv], trivial⟩

private theorem two_le_arcBoundary_card_of_not_isBridge {W : Type*} [Fintype W]
    (G : SimpleGraph W) (hG : G.Preconnected)
    (hbridge : ∀ e ∈ G.edgeSet, ¬G.IsBridge e)
    (s : Finset W) (hs : s.Nonempty) (hsne : s ≠ Finset.univ) :
    2 ≤ (arcBoundary G s).card := by
  classical
  obtain ⟨u, hu⟩ := hs
  have hex : ∃ w, w ∉ s := by
    by_contra h
    push Not at h
    exact hsne (Finset.eq_univ_of_forall h)
  obtain ⟨w, hw⟩ := hex
  obtain ⟨e, he, _⟩ := exists_arcBoundary_of_walk G s (hG u w).some hu hw
  by_contra htwo
  have hone : (arcBoundary G s).card ≤ 1 := by omega
  have huniq : ∀ a ∈ arcBoundary G s, a = e :=
    fun a ha => Finset.card_le_one.mp hone a ha e he
  have hbr : G.IsBridge s(e.1, e.2) := by
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    obtain ⟨p⟩ := hreach
    let H := G.deleteEdges {s(e.1, e.2)}
    obtain ⟨a, ha, _⟩ := exists_arcBoundary_of_walk H s p
      (mem_arcBoundary.mp he).1 (mem_arcBoundary.mp he).2.1
    have haG : a ∈ arcBoundary G s := by
      have ha' := mem_arcBoundary.mp ha
      exact mem_arcBoundary.mpr ⟨ha'.1, ha'.2.1, SimpleGraph.deleteEdges_le _ ha'.2.2⟩
    have hae := huniq a haG
    subst a
    exact (SimpleGraph.deleteEdges_adj.mp (mem_arcBoundary.mp ha).2.2).2 (by simp)
  have hadj : G.Adj e.1 e.2 := (mem_arcBoundary.mp he).2.2
  exact hbridge s(e.1, e.2) (by simpa) hbr

private theorem not_isBridge_cycleGraph {b : ℕ} (hb : 3 ≤ b)
    {e : Sym2 (Fin b)} (_he : e ∈ (cycleGraph b).edgeSet) :
    ¬(cycleGraph b).IsBridge e := by
  intro h
  exact h.not_isHamiltonian (SimpleGraph.isHamiltonian_cycleGraph hb)

/-- Old vertices carried by a shore of a completed graph. -/
def oldSide {b : ℕ} (s : Finset (V ⊕ Fin b)) : Finset V :=
  Finset.univ.filter fun v => Sum.inl v ∈ s

@[simp] theorem mem_oldSide {b : ℕ} {s : Finset (V ⊕ Fin b)} {v : V} :
    v ∈ oldSide s ↔ Sum.inl v ∈ s := by simp [oldSide]

private theorem card_stubsIn (G : SimpleGraph V) (s : Finset V) :
    (stubsIn G s).card = missingCount G s := by
  classical
  unfold stubsIn missingCount FreeStub stubVertex
  rw [Finset.card_filter, Fintype.sum_sigma]
  calc
    (∑ v, ∑ _, if v ∈ s then 1 else 0) =
        ∑ v, if v ∈ s then missingPlaces G v else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ s <;> simp [hv]
    _ = ∑ v ∈ s, missingPlaces G v := by
      rw [← Finset.sum_filter]
      simp


/-- A cut leaving the new cycle outside contains disjoint images of the old
edge boundary and all free spokes based on its old shore. -/
theorem three_le_arcBoundary_card_of_new_outside (G : SimpleGraph V)
    {c : G.Coloring Bool} {b : ℕ} (P : PortCycle G c b)
    (s : Finset (V ⊕ Fin b)) (hs : (oldSide s).Nonempty)
    (hnew : ∀ i, Sum.inr i ∉ s) (hdeg : ∀ v, G.degree v ≤ 3)
    (hcycle : HasThreeDegreeTwoOnCycles G) :
    3 ≤ (arcBoundary (completion G P.port) s).card := by
  classical
  let O := (arcBoundary G (oldSide s)).image fun e =>
    ((Sum.inl e.1, Sum.inl e.2) : (V ⊕ Fin b) × (V ⊕ Fin b))
  let B := (stubsIn G (oldSide s)).image fun p =>
    ((Sum.inl (stubVertex p), Sum.inr (P.port.symm p)) :
      (V ⊕ Fin b) × (V ⊕ Fin b))
  have hsub : O ∪ B ⊆ arcBoundary (completion G P.port) s := by
    intro e he
    rcases Finset.mem_union.mp he with heO | heB
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heO
      have ha' := mem_arcBoundary.mp ha
      exact mem_arcBoundary.mpr ⟨by simpa only [mem_oldSide] using ha'.1,
        by simpa only [mem_oldSide] using ha'.2.1, ha'.2.2⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp heB
      have hp' := Finset.mem_filter.mp hp
      exact mem_arcBoundary.mpr ⟨by simpa only [mem_oldSide] using hp'.2,
        hnew _, congrArg stubVertex (P.port.apply_symm_apply p).symm⟩
  have hdisj : Disjoint O B := by
    apply Finset.disjoint_left.mpr
    intro e heO heB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp heO
    obtain ⟨p, _, h⟩ := Finset.mem_image.mp heB
    simp at h
  have hO : O.card = (arcBoundary G (oldSide s)).card := by
    dsimp [O]
    apply Finset.card_image_of_injective
    intro a b hab
    cases a
    cases b
    simp_all
  have hB : B.card = missingCount G (oldSide s) := by
    dsimp [B]
    rw [Finset.card_image_of_injective]
    · exact card_stubsIn G (oldSide s)
    · intro p q hpq
      apply P.port.symm.injective
      exact Sum.inr.inj (congrArg Prod.snd hpq)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hO, hB] at hcard
  have hdeficit : 3 ≤ (arcBoundary G (oldSide s)).card + missingCount G (oldSide s) := by
    exact three_le_cut_add_missing G (oldSide s) hs hdeg hcycle
  exact hdeficit.trans hcard


/-- Cycle vertices carried by a shore of a completed graph. -/
def newSide {b : ℕ} (s : Finset (V ⊕ Fin b)) : Finset (Fin b) :=
  Finset.univ.filter fun i => Sum.inr i ∈ s

omit [Fintype V] in
@[simp] theorem mem_newSide {b : ℕ} {s : Finset (V ⊕ Fin b)} {i : Fin b} :
    i ∈ newSide s ↔ Sum.inr i ∈ s := by simp [newSide]

/-- A cut splitting the new cycle contains its two cycle edges and a third
edge forced by connectedness of the old graph. -/
theorem three_le_arcBoundary_card_of_cycle_split (G : SimpleGraph V) (hG : G.Connected)
    {c : G.Coloring Bool} {b : ℕ} (P : PortCycle G c b) (hb : 4 ≤ b)
    (s : Finset (V ⊕ Fin b)) (hs : (newSide s).Nonempty)
    (hsne : newSide s ≠ Finset.univ) :
    3 ≤ (arcBoundary (completion G P.port) s).card := by
  classical
  let C := (arcBoundary (cycleGraph b) (newSide s)).image fun e =>
    ((Sum.inr e.1, Sum.inr e.2) : (V ⊕ Fin b) × (V ⊕ Fin b))
  have hCsub : C ⊆ arcBoundary (completion G P.port) s := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha
    have he' := mem_arcBoundary.mp he
    exact mem_arcBoundary.mpr ⟨by simpa only [mem_newSide] using he'.1,
      by simpa only [mem_newSide] using he'.2.1, he'.2.2⟩
  have hCcard : C.card = (arcBoundary (cycleGraph b) (newSide s)).card := by
    dsimp [C]
    apply Finset.card_image_of_injective
    intro a b hab
    cases a
    cases b
    simp_all
  have htwo : 2 ≤ C.card := by
    rw [hCcard]
    apply two_le_arcBoundary_card_of_not_isBridge (cycleGraph b)
      SimpleGraph.preconnected_cycleGraph _ _ hs hsne
    intro e he
    exact not_isBridge_cycleGraph (by omega) he
  let NonCycleArc : ((V ⊕ Fin b) × (V ⊕ Fin b)) → Prop := fun a =>
    (∃ v, a.1 = Sum.inl v) ∨ (∃ v, a.2 = Sum.inl v)
  have hthird : ∃ a ∈ arcBoundary (completion G P.port) s, NonCycleArc a := by
    by_contra h
    push Not at h
    have holdAdj : ∀ v w, G.Adj v w → (Sum.inl v ∈ s ↔ Sum.inl w ∈ s) := by
      intro v w hvw
      constructor
      · intro hv
        by_contra hw
        exact h (Sum.inl v, Sum.inl w)
          (mem_arcBoundary.mpr ⟨hv, hw, hvw⟩) (Or.inl ⟨v, rfl⟩)
      · intro hw
        by_contra hv
        exact h (Sum.inl w, Sum.inl v)
          (mem_arcBoundary.mpr ⟨hw, hv, hvw.symm⟩) (Or.inl ⟨w, rfl⟩)
    have hold : ∀ v w, G.Reachable v w → (Sum.inl v ∈ s ↔ Sum.inl w ∈ s) := by
      intro v w hvw
      obtain ⟨p⟩ := hvw
      induction p with
      | nil => rfl
      | cons hadj p ih => exact (holdAdj _ _ hadj).trans ih
    have hspoke : ∀ i, (Sum.inl (stubVertex (P.port i)) ∈ s ↔ Sum.inr i ∈ s) := by
      intro i
      constructor
      · intro hi
        by_contra hj
        exact h (Sum.inl (stubVertex (P.port i)), Sum.inr i)
          (mem_arcBoundary.mpr ⟨hi, hj, rfl⟩) (Or.inl ⟨stubVertex (P.port i), rfl⟩)
      · intro hj
        by_contra hi
        exact h (Sum.inr i, Sum.inl (stubVertex (P.port i)))
          (mem_arcBoundary.mpr ⟨hj, hi, rfl⟩) (Or.inr ⟨stubVertex (P.port i), rfl⟩)
    let v₀ : V := Classical.choice hG.nonempty
    have side_of_mem : ∀ x : V ⊕ Fin b, x ∈ s → v₀ ∈ oldSide s := by
      rintro (v | i) hx
      · exact mem_oldSide.mpr ((hold v v₀ (hG.preconnected v v₀)).mp hx)
      · apply mem_oldSide.mpr
        exact (hold (stubVertex (P.port i)) v₀
          (hG.preconnected (stubVertex (P.port i)) v₀)).mp ((hspoke i).mpr hx)
    have side_of_not_mem : ∀ x : V ⊕ Fin b, x ∉ s → v₀ ∉ oldSide s := by
      rintro (v | i) hx hv₀
      · exact hx ((hold v₀ v (hG.preconnected v₀ v)).mp (mem_oldSide.mp hv₀))
      · exact hx ((hspoke i).mp ((hold v₀ (stubVertex (P.port i))
          (hG.preconnected v₀ (stubVertex (P.port i)))).mp (mem_oldSide.mp hv₀)))
    obtain ⟨i, hi⟩ := hs
    obtain ⟨j, hj⟩ : ∃ j, Sum.inr j ∉ s := by
      by_contra hn
      push Not at hn
      exact hsne (Finset.eq_univ_of_forall fun j => mem_newSide.mpr (hn j))
    exact side_of_not_mem (Sum.inr j) hj (side_of_mem (Sum.inr i) (mem_newSide.mp hi))
  obtain ⟨a, ha, haNon⟩ := hthird
  have haC : a ∉ C := by
    intro haC
    obtain ⟨e, he, hea⟩ := Finset.mem_image.mp haC
    rcases haNon with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [← hea] at hv
      simp at hv
    · rw [← hea] at hv
      simp at hv
  have hsub : insert a C ⊆ arcBoundary (completion G P.port) s :=
    Finset.insert_subset ha hCsub
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem haC, hCcard] at hcard
  omega


/-- The indices of the spokes based at an old vertex are equivalent to that
vertex's indexed free places. -/
def portFiberEquiv (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (x : V) :
    {i : Fin b // x = stubVertex (P.port i)} ≃ Fin (missingPlaces G x) :=
  (Equiv.subtypeEquiv P.port (fun _ => eq_comm)).trans (Equiv.sigmaSubtype x)

/-- Neighbors of an old vertex in the completion are its old neighbors and
its attached cycle vertices. -/
def oldNeighborEquiv (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (x : V) :
    (completion G P.port).neighborSet (Sum.inl x) ≃
      G.neighborSet x ⊕ {i : Fin b // x = stubVertex (P.port i)} where
  toFun
    | ⟨Sum.inl w, h⟩ => Sum.inl ⟨w, h⟩
    | ⟨Sum.inr i, h⟩ => Sum.inr ⟨i, h⟩
  invFun
    | Sum.inl w => ⟨Sum.inl w.1, w.2⟩
    | Sum.inr i => ⟨Sum.inr i.1, i.2⟩
  left_inv := by
    rintro ⟨(v | i), h⟩ <;> rfl
  right_inv := by
    rintro (⟨w, h⟩ | ⟨i, h⟩) <;> rfl

/-- An old vertex has its original degree plus exactly its missing places. -/
theorem completion_degree_inl (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (x : V) :
    (completion G P.port).degree (Sum.inl x) = G.degree x + missingPlaces G x := by
  classical
  rw [← (completion G P.port).card_neighborSet_eq_degree,
    Fintype.card_congr (oldNeighborEquiv G P x), Fintype.card_sum,
    Fintype.card_congr (portFiberEquiv G P x), Fintype.card_fin,
    G.card_neighborSet_eq_degree]

/-- Neighbors of a cycle vertex are its spoke and its two cycle neighbors. -/
def cycleNeighborEquiv (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (i : Fin b) :
    (completion G P.port).neighborSet (Sum.inr i) ≃
      Unit ⊕ (cycleGraph b).neighborSet i where
  toFun
    | ⟨Sum.inl w, h⟩ => Sum.inl ()
    | ⟨Sum.inr j, h⟩ => Sum.inr ⟨j, h⟩
  invFun
    | Sum.inl () => ⟨Sum.inl (stubVertex (P.port i)), rfl⟩
    | Sum.inr j => ⟨Sum.inr j.1, j.2⟩
  left_inv := by
    rintro ⟨(v | j), h⟩
    · change stubVertex (P.port i) = v at h
      apply Subtype.ext
      exact congrArg Sum.inl h
    · rfl
  right_inv := by
    rintro (u | ⟨j, h⟩)
    · cases u
      rfl
    · rfl

/-- Every cycle vertex has degree three when the new cycle has length at
least three. -/
theorem completion_degree_inr (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (hb : 3 ≤ b) (i : Fin b) :
    (completion G P.port).degree (Sum.inr i) = 3 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 3 := ⟨b - 3, by omega⟩
  rw [← (completion G P.port).card_neighborSet_eq_degree,
    Fintype.card_congr (cycleNeighborEquiv G P i), Fintype.card_sum,
    (cycleGraph (n + 3)).card_neighborSet_eq_degree,
    SimpleGraph.cycleGraph_degree_three_le]
  simp

/-- The completion is cubic at every vertex whenever the old graph is
subcubic and the new cycle has length at least three. -/
theorem completion_degree_eq_three (G : SimpleGraph V) {c : G.Coloring Bool} {b : ℕ}
    (P : PortCycle G c b) (hb : 3 ≤ b) (hdeg : ∀ v, G.degree v ≤ 3) :
    ∀ x, (completion G P.port).degree x = 3 := by
  rintro (v | i)
  · rw [completion_degree_inl]
    have hx := hdeg v
    unfold missingPlaces
    omega
  · exact completion_degree_inr G P hb i


end LargeFugacity.CompletionRing
