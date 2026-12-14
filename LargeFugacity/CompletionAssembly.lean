module

public import LargeFugacity.CompletionRing
public import LargeFugacity.CompletionEstimate
public import LargeFugacity.CoreApproximation
public import LargeFugacity.SimpleNetwork
public import LargeFugacity.CubicVertexBridge
public import LargeFugacity.SpliceCuts
public import LargeFugacity.CayleyCuts
public import ForestCorrelations.Forest.Orientation
import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.CompletionAssembly

open ForestCorrelations SimpleGraph
open CompletionRing CompletionMass CompletionEstimate RatioSectors
open scoped Classical Sym2

/-- The deficit inequality from `eq:deficit`, which survives leaf attachment. -/
def HasDeficit {V : Type} [Fintype V] (H : SimpleGraph V) : Prop :=
  ∀ S : Finset V, S.Nonempty → 3 ≤ cutCard H S + missingCount H S

/-- An inclusion of labelled edges and vertices with either edge orientation. -/
structure UndirectedEmbedding {V E W F : Type} (G : Network V E) (H : Network W F) where
  vertex : V ↪ W
  label : E ↪ F
  links : ∀ e : E, Link H (label e) (vertex (G.src e)) (vertex (G.dst e))

/-- The data needed from the leaf attachment in `lem:complete`. -/
def LeafBalanceHyp : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
    (g : ℕ) (t : ℝ), Core G g → 0 < t → ∀ e f : E, e ≠ f →
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W) (c : H.Coloring Bool)
      (b : ℕ) (_ : PortCycle H c b)
      (j : UndirectedEmbedding G (SimpleNetwork.toNetwork H)),
      4 ≤ b ∧ Even b ∧ H.Connected ∧ (∀ x, H.degree x ≤ 3) ∧ HasDeficit H ∧
      (g : ℕ∞) ≤ H.egirth ∧
      ∃ k : ℝ, 0 < k ∧
        sectorA (SimpleNetwork.toNetwork H) (fun _ => t) (j.label e) (j.label f) =
          k * sectorA G (fun _ => t) e f ∧
        sectorB (SimpleNetwork.toNetwork H) (fun _ => t) (j.label e) (j.label f) =
          k * sectorB G (fun _ => t) e f ∧
        sectorC (SimpleNetwork.toNetwork H) (fun _ => t) (j.label e) (j.label f) =
          k * sectorC G (fun _ => t) e f ∧
        sectorD (SimpleNetwork.toNetwork H) (fun _ => t) (j.label e) (j.label f) =
          k * sectorD G (fun _ => t) e f

/-- A shore of the punctured auxiliary graph. The selected terminal lies
on the shore and the other two terminals lie outside it. -/
structure TerminalShore {W : Type} (A : SimpleGraph W) (o : W) (x : A.neighborSet o) where
  side : Set W
  selected_in : x.1 ∈ side
  other_out : ∀ y : A.neighborSet o, y ≠ x → y.1 ∉ side

/-- The internal cut in the punctured auxiliary graph. -/
def TerminalShore.cut {W : Type} [Fintype W] {A : SimpleGraph W} {o : W}
    {x : A.neighborSet o} (S : TerminalShore A o x) :
    Finset (A.induce {w | w ≠ o}).edgeSet :=
  let N := SimpleNetwork.toNetwork (A.induce {w | w ≠ o})
  Finset.univ.filter fun e => ((N.src e).val ∈ S.side ↔ (N.dst e).val ∉ S.side)

/-- The existential output of the splice iteration in `lem:aux`. The
completion uses only its cuts and graph properties. -/
def AuxIterationHyp : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ h : ℕ, 1 ≤ h →
    ∃ (W : Type) (_ : Fintype W) (A : SimpleGraph W) (_ : A.Coloring Bool)
      (o : W) (x : A.neighborSet o) (S : Fin h → TerminalShore A o x),
      CubicCuts.IsCubic A ∧ CubicCuts.HasThreeEdgeCuts A ∧ (g : ℕ∞) ≤ A.egirth ∧
      (∀ i, (S i).cut.card = 2) ∧ Pairwise (fun i j => Disjoint (S i).cut (S j).cut)

/-- Cubic graph properties give the frozen labelled-network predicate. -/
theorem cubic_toNetwork {V : Type} [Fintype V] [Nonempty V]
    (H : SimpleGraph V) (c : H.Coloring Bool) (g : ℕ)
    (hdeg : CubicCuts.IsCubic H) (hcut : CubicCuts.HasThreeEdgeCuts H)
    (hg : (g : ℕ∞) ≤ H.egirth) : Cubic (SimpleNetwork.toNetwork H) g := by
  refine ⟨⟨?_, ⟨c, ?_⟩, (SimpleNetwork.circuits_iff_le_egirth H g).mpr hg⟩, ?_,
    CubicVertexBridge.four_le_card H hdeg, ?_⟩
  · intro i j hij
    exact SimpleNetwork.label_injective_of_link H (Or.inl ⟨rfl, rfl⟩) hij
  · intro i
    exact c.valid ((SimpleNetwork.link_toNetwork_iff H (e := i)).mp (Or.inl ⟨rfl, rfl⟩)).1
  · intro v
    rw [SimpleNetwork.degree_toNetwork]
    exact hdeg v
  · intro D hD x hx y hy
    apply (SimpleNetwork.reach_unit_iff_reachable_outsideGraph H D).mpr
    refine ⟨hx, hy, ?_⟩
    let j : H.induce {v | v ∉ D} →g SimpleNetwork.outsideGraph H D :=
      ⟨Subtype.val, fun {a b} hab => ⟨hab, a.property, b.property⟩⟩
    exact ((CubicVertexBridge.connected_induce_compl_of_card_le_two H hdeg hcut hD)
      ⟨x, hx⟩ ⟨y, hy⟩).map j

section Contraction

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Project a walk through a vertex map that can collapse edges. -/
private def contractWalk (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → f x ≠ f y → H.Adj (f x) (f y)) :
    ∀ {x y}, G.Walk x y → H.Walk (f x) (f y)
  | _, _, .nil => .nil
  | x, _, .cons (v := z) h p =>
    if he : f x = f z then (contractWalk f hf p).copy he.symm rfl
    else .cons (hf h he) (contractWalk f hf p)

private theorem edges_contractWalk (f : V → W)
    (hf : ∀ {x y}, G.Adj x y → f x ≠ f y → H.Adj (f x) (f y))
    {x y : V} (p : G.Walk x y) :
    (contractWalk f hf p).edges = ((p.edges.map (Sym2.map f)).filter (fun e => ¬ e.IsDiag)) := by
  induction p with
  | nil => rfl
  | @cons a b c hab p ih =>
    by_cases h : f a = f b <;>
      simp [contractWalk, h, ih, Sym2.mk_isDiag_iff]

/-- A cycle that projects to at least one edge through a contraction which
is injective on the uncollapsed edges has length at least the target girth. -/
theorem length_ge_of_contract {f : V → W}
    (hf : ∀ {x y}, G.Adj x y → f x ≠ f y → H.Adj (f x) (f y))
    (hinj : ∀ ⦃e d : Sym2 V⦄, e ∈ G.edgeSet → d ∈ G.edgeSet →
      ¬ (e.map f).IsDiag → e.map f = d.map f → e = d)
    {g : ℕ} (hg : (g : ℕ∞) ≤ H.egirth) {x : V} (p : G.Walk x x)
    (hp : p.IsCycle) (hn : ∃ e ∈ p.edges, ¬ (e.map f).IsDiag) :
    g ≤ p.length := by
  let q := contractWalk f hf p
  have heq : q.edges = (p.edges.filter (fun e => ¬ (e.map f).IsDiag)).map (Sym2.map f) := by
    rw [edges_contractWalk, List.filter_map]
    rfl
  have ht : q.IsTrail := by
    rw [Walk.isTrail_def, heq]
    apply List.Nodup.map_on
    · intro a ha b hb hab
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      exact hinj (p.edges_subset_edgeSet ha.1) (p.edges_subset_edgeSet hb.1) ha.2 hab
    · exact hp.edges_nodup.filter _
  obtain ⟨e, he, hne⟩ := hn
  have hq : q.IsCircuit := by
    refine ⟨ht, ?_⟩
    intro hnil
    have hm : e.map f ∈ q.edges := by
      rw [heq]
      exact List.mem_map.mpr ⟨e, by simp [he, hne], rfl⟩
    simp [hnil] at hm
  have hl : q.length ≤ p.length := by
    rw [← Walk.length_edges, heq, List.length_map, ← Walk.length_edges p]
    exact List.length_filter_le ..
  exact (by exact_mod_cast hg.trans hq.egirth_le_length : g ≤ q.length).trans hl

end Contraction

section Ring

open scoped BigOperators

variable {V : Type} [Fintype V]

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
private theorem three_le_arcBoundary_of_deficit (G : SimpleGraph V)
    {c : G.Coloring Bool} {b : ℕ} (P : PortCycle G c b)
    (s : Finset (V ⊕ Fin b)) (hs : (oldSide s).Nonempty)
    (hnew : ∀ i, Sum.inr i ∉ s) (hdef : HasDeficit G) :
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
    exact hdef (oldSide s) hs
  exact hdeficit.trans hcard


private theorem edgeCutCard_eq_arcBoundary (G : SimpleGraph V) (s : Finset V) :
    CubicCuts.edgeCutCard G s = (arcBoundary G s).card := by
  rw [CayleyCuts.edgeCutCard_eq_sum, arcBoundary, Finset.card_filter, ← Finset.univ_product_univ,
    Finset.sum_product]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [adj_comm]

/-- Every proper cut of the ring completion is bounded using just the
deficit inequality, including after the colour-balancing leaves are added. -/
theorem ring_hasThreeEdgeCuts (G : SimpleGraph V) (hG : G.Connected)
    {c : G.Coloring Bool} {b : ℕ} (P : PortCycle G c b) (hb : 4 ≤ b)
    (hdef : HasDeficit G) : CubicCuts.HasThreeEdgeCuts (completion G P.port) := by
  let : DecidableEq (V ⊕ Fin b) := Classical.decEq _
  intro S hS hSproper
  have shore (T : Finset (V ⊕ Fin b)) (hT : T.Nonempty)
      (hnew : newSide T = ∅) : 3 ≤ CubicCuts.edgeCutCard (completion G P.port) T := by
    have hn (i : Fin b) : Sum.inr i ∉ T := by
      simp [← mem_newSide, hnew]
    have ho : (oldSide T).Nonempty := by
      obtain ⟨x, hx⟩ := hT
      cases x with
      | inl v => exact ⟨v, mem_oldSide.mpr hx⟩
      | inr i => exact (hn i hx).elim
    rw [edgeCutCard_eq_arcBoundary]
    exact three_le_arcBoundary_of_deficit G P T ho hn hdef
  by_cases hn : (newSide S).Nonempty
  · by_cases hf : newSide S = Finset.univ
    · have hcompl : newSide Sᶜ = ∅ := by
        ext i
        have hi : i ∈ newSide S := hf ▸ Finset.mem_univ i
        simp [mem_newSide.mp hi]
      rw [← CayleyCuts.edgeCutCard_compl]
      apply shore Sᶜ _ hcompl
      by_contra he
      apply hSproper
      apply Finset.eq_univ_of_forall
      intro x
      by_contra hx
      exact he ⟨x, Finset.mem_compl.mpr hx⟩
    · rw [edgeCutCard_eq_arcBoundary]
      exact three_le_arcBoundary_card_of_cycle_split G hG P hb S hn hf
  · exact shore S hS (Finset.not_nonempty_iff_eq_empty.mp hn)

end Ring


section Graft

variable {B W : Type}

/-- Over each replaced base vertex there is a punctured copy of the
auxiliary graph. Over each unreplaced vertex there is one vertex. -/
def GraftVertex (D : Finset B) (o : W) : Type :=
  {p : B × W // p.1 ∈ D ↔ p.2 ≠ o}

instance [Fintype B] [Fintype W] (D : Finset B) (o : W) : Fintype (GraftVertex D o) := by
  unfold GraftVertex
  exact Fintype.ofFinite _

variable {D : Finset B} {o : W} {K : SimpleGraph B} {A : SimpleGraph W}

private theorem replaced_iff (a : GraftVertex D o) : a.val.1 ∈ D ↔ a.val.2 ≠ o :=
  a.property

private theorem unreplaced_iff (a : GraftVertex D o) : a.val.1 ∉ D ↔ a.val.2 = o := by
  simpa only [not_not] using not_congr a.property

/-- At each base vertex, the matching specifies which of the three
terminals takes each incident edge. -/
abbrev Matching (K : SimpleGraph B) (A : SimpleGraph W) (o : W) :=
  ∀ i : B, K.neighborSet i ≃ A.neighborSet o

def endpoint (D : Finset B) (m : Matching K A o) {i j : B} (h : K.Adj i j) : W :=
  if i ∈ D then (m i ⟨j, h⟩).val else o

private theorem endpoint_ne_origin (m : Matching K A o) {i j : B} (h : K.Adj i j)
    (hi : i ∈ D) : endpoint D m h ≠ o := by
  simpa only [endpoint, ite_eq_left hi] using (m i ⟨j, h⟩).property.ne.symm

/-- Replace a chosen set of vertices by punctured copies and keep a single
matching edge for each edge of the base. -/
def graft (D : Finset B) (m : Matching K A o) : SimpleGraph (GraftVertex D o) where
  Adj a b :=
    (a.val.1 = b.val.1 ∧ A.Adj a.val.2 b.val.2) ∨
    (∃ h : K.Adj a.val.1 b.val.1,
      a.val.2 = endpoint D m h ∧ b.val.2 = endpoint D m h.symm)
  symm.symm _ _ h := by
    rcases h with ⟨he, ha⟩ | ⟨e, ha, hb⟩
    · exact Or.inl ⟨he.symm, ha.symm⟩
    · exact Or.inr ⟨e.symm, hb, ha⟩
  loopless.irrefl a h := by
    rcases h with ⟨_, h⟩ | ⟨h, _, _⟩
    · exact A.loopless.irrefl _ h
    · exact K.loopless.irrefl _ h

theorem graft_adj_iff (m : Matching K A o) {a b : GraftVertex D o} :
    (graft D m).Adj a b ↔
      (a.val.1 = b.val.1 ∧ A.Adj a.val.2 b.val.2) ∨
      (∃ h : K.Adj a.val.1 b.val.1,
        a.val.2 = endpoint D m h ∧ b.val.2 = endpoint D m h.symm) := Iff.rfl

private def collapseCopy (i : B) (a : GraftVertex D o) : W :=
  if a.val.1 = i then a.val.2 else o

private theorem collapseCopy_adj (m : Matching K A o) (i : B)
    {a b : GraftVertex D o} (h : (graft D m).Adj a b)
    (hne : collapseCopy i a ≠ collapseCopy i b) :
    A.Adj (collapseCopy i a) (collapseCopy i b) := by
  rcases (graft_adj_iff m).mp h with ⟨hab, hA⟩ | ⟨hK, ha, hb⟩
  · by_cases hi : a.val.1 = i
    · simpa only [collapseCopy, ite_eq_left hi, ite_eq_left (hab.symm.trans hi)] using hA
    · exact (hne (by simp [collapseCopy, hi, ← hab])).elim
  · by_cases hai : a.val.1 = i
    · have hbi : b.val.1 ≠ i := fun hbi => hK.ne (hai.trans hbi.symm)
      have hd : a.val.1 ∈ D := (replaced_iff a).2 (by simpa [collapseCopy, hai, hbi] using hne)
      simpa only [collapseCopy, ite_eq_left hai, ite_eq_right hbi, ha, endpoint, ite_eq_left hd] using
        (m a.val.1 ⟨b.val.1, hK⟩).property.symm
    · by_cases hbi : b.val.1 = i
      · have hd : b.val.1 ∈ D :=
          (replaced_iff b).2 (by simpa [collapseCopy, hai, hbi, ne_comm] using hne)
        simpa only [collapseCopy, ite_eq_right hai, ite_eq_left hbi, hb, endpoint, ite_eq_left hd] using
          (show A.Adj o (m b.val.1 ⟨a.val.1, hK.symm⟩).val from
            (m b.val.1 ⟨a.val.1, hK.symm⟩).property)
      · exact (hne (by simp [collapseCopy, hai, hbi])).elim

private theorem collapseCopy_lift (m : Matching K A o) {i : B} {a b c d : GraftVertex D o}
    (hab : (graft D m).Adj a b) (hcd : (graft D m).Adj c d)
    (hac : collapseCopy i a = collapseCopy i c)
    (hbd : collapseCopy i b = collapseCopy i d)
    (hne : collapseCopy i a ≠ collapseCopy i b) : a = c ∧ b = d := by
  have inside {p q : GraftVertex D o}
      (h : collapseCopy i p = collapseCopy i q) (hp : collapseCopy i p ≠ o) : p = q := by
    have hq : collapseCopy i q ≠ o := h ▸ hp
    have hi (v : GraftVertex D o) (hv : collapseCopy i v ≠ o) : v.val.1 = i := by
      by_contra hn
      exact hv (ite_eq_right hn)
    have hpi := hi p hp
    have hqi := hi q hq
    apply Subtype.ext
    apply Prod.ext (hpi.trans hqi.symm)
    simpa only [collapseCopy, ite_eq_left hpi, ite_eq_left hqi] using h
  have one_inside {p q r : GraftVertex D o}
      (hpq : (graft D m).Adj p q) (hpr : (graft D m).Adj p r)
      (hp : collapseCopy i p ≠ o) (hq : collapseCopy i q = o)
      (hr : collapseCopy i r = o) : q = r := by
    have hpi : p.val.1 = i := by
      by_contra hn
      exact hp (ite_eq_right hn)
    have hpD : p.val.1 ∈ D := (replaced_iff p).2 (by simpa [collapseCopy, hpi] using hp)
    have outside {z : GraftVertex D o} (hz : collapseCopy i z = o) : z.val.1 ≠ p.val.1 := by
      intro hzp
      have hzi := hzp.trans hpi
      have hzD : z.val.1 ∈ D := hzp ▸ hpD
      exact (z.property.mp hzD) (by simpa [collapseCopy, hzi] using hz)
    rcases (graft_adj_iff m).mp hpq with ⟨he, _⟩ | ⟨hqK, hpq, hqv⟩
    · exact (outside hq he.symm).elim
    rcases (graft_adj_iff m).mp hpr with ⟨he, _⟩ | ⟨hrK, hpr, hrv⟩
    · exact (outside hr he.symm).elim
    have hmatch : m p.val.1 ⟨q.val.1, hqK⟩ = m p.val.1 ⟨r.val.1, hrK⟩ := by
      apply Subtype.ext
      simpa only [endpoint, ite_eq_left hpD] using hpq.symm.trans hpr
    have hproj : q.val.1 = r.val.1 :=
      congrArg Subtype.val ((m p.val.1).injective hmatch)
    apply Subtype.ext
    apply Prod.ext hproj
    rw [hqv, hrv]
    exact congrArg (fun z : K.neighborSet p.val.1 => endpoint D m
      (show K.Adj p.val.1 z.val from z.property).symm)
      (Subtype.ext hproj : (⟨q.val.1, hqK⟩ : K.neighborSet p.val.1) = ⟨r.val.1, hrK⟩)
  by_cases ha : collapseCopy i a = o
  · have hb : collapseCopy i b ≠ o := fun h => hne (ha.trans h.symm)
    have hbd' := inside hbd hb
    subst d
    exact ⟨one_inside hab.symm hcd.symm hb ha (hac.symm.trans ha), rfl⟩
  · have hac' := inside hac ha
    subst c
    by_cases hb : collapseCopy i b = o
    · exact ⟨rfl, one_inside hab hcd ha hb (hbd.symm.trans hb)⟩
    · exact ⟨rfl, inside hbd hb⟩

private theorem collapseCopy_edge_injective (m : Matching K A o) (i : B)
    {e d : Sym2 (GraftVertex D o)} (he : e ∈ (graft D m).edgeSet)
    (hd : d ∈ (graft D m).edgeSet) (hn : ¬ (e.map (collapseCopy i)).IsDiag)
    (heq : e.map (collapseCopy i) = d.map (collapseCopy i)) : e = d := by
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, Sym2.eq_iff] at hn heq ⊢
      rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
      · exact Or.inl (collapseCopy_lift m he hd hac hbd hn)
      · exact Or.inr (collapseCopy_lift m he (SimpleGraph.Adj.symm (G := graft D m) hd) had hbc hn)

/-- Any cycle using an edge at a replaced vertex has the auxiliary graph's
girth bound, even if the base graph has short cycles. -/
theorem graft_cycle_length_of_replaced (m : Matching K A o)
    {g : ℕ} (hg : (g : ℕ∞) ≤ A.egirth) {v : GraftVertex D o}
    (p : (graft D m).Walk v v) (hp : p.IsCycle)
    (h : ∃ a ∈ p.support, a.val.1 ∈ D) : g ≤ p.length := by
  obtain ⟨a, ha, haD⟩ := h
  obtain ⟨e, he, hae⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp ha
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hae
  have hab : (graft D m).Adj a b := p.edges_subset_edgeSet he
  apply length_ge_of_contract (collapseCopy_adj m a.val.1)
    (fun ⦃_ _⦄ he hd hn heq => collapseCopy_edge_injective m a.val.1 he hd hn heq) hg p hp
  exact ⟨_, he, by
    rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
    exact (by
      rcases (graft_adj_iff m).mp hab with ⟨hbase, hA⟩ | ⟨hK, _, _⟩
      · simpa [collapseCopy, hbase] using hA.ne
      · simp [collapseCopy, hK.ne.symm, a.property.mp haD])⟩



private def bareVertex (i : B) (hi : i ∉ D) : GraftVertex D o :=
  ⟨(i, o), iff_of_false hi (fun h => h rfl)⟩

private theorem eq_bareVertex {i : B} (hi : i ∉ D) {a : GraftVertex D o}
    (h : a.val.1 = i) : a = bareVertex i hi := by
  apply Subtype.ext
  exact Prod.ext h ((unreplaced_iff a).mp (h ▸ hi))

private theorem endpoint_valid (m : Matching K A o) {i j : B} (h : K.Adj i j) :
    i ∈ D ↔ endpoint D m h ≠ o := by
  by_cases hi : i ∈ D
  · exact iff_of_true hi (endpoint_ne_origin m h hi)
  · simp [endpoint, hi]

private theorem bare_adj_iff (m : Matching K A o) {i : B} (hi : i ∉ D)
    (a : GraftVertex D o) :
    (graft D m).Adj (bareVertex i hi) a ↔
      ∃ h : K.Adj i a.val.1, a.val.2 = endpoint D m h.symm := by
  rw [graft_adj_iff]
  change (i = a.val.1 ∧ A.Adj o a.val.2) ∨
    (∃ h : K.Adj i a.val.1, o = endpoint D m h ∧ a.val.2 = endpoint D m h.symm) ↔ _
  have hn : ¬ (i = a.val.1 ∧ A.Adj o a.val.2) := by
    rintro ⟨h, ha⟩
    exact ha.ne ((unreplaced_iff a).mp (h ▸ hi)).symm
  simp [hn, endpoint, hi]

private def bareNeighbors (m : Matching K A o) {i : B} (hi : i ∉ D) :
    (graft D m).neighborSet (bareVertex i hi) ≃ K.neighborSet i where
  toFun a := ⟨a.val.val.1, ((bare_adj_iff m hi a.val).mp a.property).choose⟩
  invFun a :=
    let v : GraftVertex D o := ⟨(a.val, endpoint D m (show K.Adj i a.val from a.property).symm),
      endpoint_valid m _⟩
    ⟨v, (bare_adj_iff m hi v).mpr ⟨a.property, rfl⟩⟩
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl (((bare_adj_iff m hi a.val).mp a.property).choose_spec).symm
  right_inv a := Subtype.ext rfl

private theorem keep_valid {i : B} (hi : i ∉ D)
    (a : {v : GraftVertex D o // v ≠ bareVertex i hi}) :
    a.val.val.1 ∈ insert i D ↔ a.val.val.2 ≠ o := by
  have hn : a.val.val.1 ≠ i := fun h => a.property (eq_bareVertex hi h)
  simpa only [Finset.mem_insert, hn, false_or] using a.val.property

private def graftInsertEquiv {i : B} (hi : i ∉ D) :
    CubicSplice.Vertex (bareVertex i hi : GraftVertex D o) o ≃ GraftVertex (insert i D) o :=
  Equiv.ofBijective
    (Sum.elim (fun a => ⟨a.val.val, keep_valid hi a⟩)
      (fun a => ⟨(i, a.val), iff_of_true (Finset.mem_insert_self _ _) a.property⟩))
    (by
      constructor
      · rintro (a | a) (b | b) he
        · congr 1
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun z : GraftVertex (insert i D) o => z.val) he
        · exact (a.property (eq_bareVertex hi (congrArg (fun z => z.val.1) he))).elim
        · exact (b.property (eq_bareVertex hi (congrArg (fun z => z.val.1) he.symm))).elim
        · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z => z.val.2) he))
      · intro a
        by_cases ha : a.val.1 = i
        · have hb : a.val.2 ≠ o := a.property.mp (by rw [ha]; exact Finset.mem_insert_self _ _)
          exact ⟨Sum.inr ⟨a.val.2, hb⟩, Subtype.ext (Prod.ext ha.symm rfl)⟩
        · have hb : a.val.1 ∈ D ↔ a.val.2 ≠ o := by
            simpa only [Finset.mem_insert, ha, false_or] using a.property
          exact ⟨Sum.inl ⟨⟨a.val, hb⟩, fun h => ha (congrArg (fun z => z.val.1) h)⟩,
            Subtype.ext rfl⟩)

private theorem endpoint_insert (m : Matching K A o) {i a b : B} (ha : a ≠ i)
    (h : K.Adj a b) : endpoint (insert i D) m h = endpoint D m h := by
  simp [endpoint, ha]

private def graftInsertIso (m : Matching K A o) {i : B} (hi : i ∉ D) :
    CubicSplice.splice (graft D m) A (bareVertex i hi) o ((bareNeighbors m hi).trans (m i))
      ≃g graft (insert i D) m where
  toEquiv := graftInsertEquiv hi
  map_rel_iff' := by
    have left_ne (a : {v : GraftVertex D o // v ≠ bareVertex i hi}) :
        a.val.val.1 ≠ i := fun h => a.property (eq_bareVertex hi h)
    have mixed (a : {v : GraftVertex D o // v ≠ bareVertex i hi}) (b : {w : W // w ≠ o}) :
        (graft (insert i D) m).Adj (graftInsertEquiv hi (Sum.inl a))
          (graftInsertEquiv hi (Sum.inr b)) ↔
        (CubicSplice.splice (graft D m) A (bareVertex i hi) o
          ((bareNeighbors m hi).trans (m i))).Adj (Sum.inl a) (Sum.inr b) := by
      rw [graft_adj_iff]
      change
        (a.val.val.1 = i ∧ A.Adj a.val.val.2 b.val) ∨
          (∃ h : K.Adj a.val.val.1 i,
            a.val.val.2 = endpoint (insert i D) m h ∧
              b.val = endpoint (insert i D) m h.symm) ↔
        ∃ h : (graft D m).Adj (bareVertex i hi) a.val,
          b.val = (CubicSplice.matchedRight (graft D m) A
            ((bareNeighbors m hi).trans (m i)) a.val h).val
      simp only [left_ne a, false_and, false_or]
      simp_rw [endpoint_insert m (left_ne a)]
      simp only [endpoint, Finset.mem_insert_self, ite_true]
      constructor
      · rintro ⟨h, ha, hb⟩
        refine ⟨(bare_adj_iff m hi a.val).mpr ⟨h.symm, ha⟩, ?_⟩
        exact hb
      · rintro ⟨h, hb⟩
        let q := (bare_adj_iff m hi a.val).mp h
        exact ⟨q.choose.symm, q.choose_spec, hb⟩
    rintro (a | a) (b | b)
    · rw [graft_adj_iff, CubicSplice.splice_adj_inl_inl, graft_adj_iff]
      change
        (a.val.val.1 = b.val.val.1 ∧ A.Adj a.val.val.2 b.val.val.2) ∨
          (∃ h : K.Adj a.val.val.1 b.val.val.1,
            a.val.val.2 = endpoint (insert i D) m h ∧
            b.val.val.2 = endpoint (insert i D) m h.symm) ↔ _
      simp only [endpoint_insert m (left_ne a), endpoint_insert m (left_ne b)]
    · exact mixed a b
    · rw [adj_comm (G := graft (insert i D) m), adj_comm (G := CubicSplice.splice ..)]
      exact mixed b a
    · rw [graft_adj_iff, CubicSplice.splice_adj_inr_inr]
      change (i = i ∧ A.Adj a.val b.val) ∨ (∃ h : K.Adj i i, _) ↔ _
      simp

private def graftEmptyIso (m : Matching K A o) : K ≃g graft ∅ m where
  toEquiv :=
    { toFun := fun i => bareVertex i (Finset.notMem_empty _)
      invFun := fun a => a.val.1
      left_inv := fun _ => rfl
      right_inv := fun a => (eq_bareVertex (Finset.notMem_empty _) rfl).symm }
  map_rel_iff' := by
    intro a b
    rw [graft_adj_iff]
    change (a = b ∧ A.Adj o o) ∨ (∃ h : K.Adj a b, o = endpoint ∅ m h ∧
      o = endpoint ∅ m h.symm) ↔ K.Adj a b
    simp [endpoint]

private theorem iso_cutCard {X Y : Type} [Fintype X] [Fintype Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H) (S : Finset Y) :
    CubicCuts.edgeCutCard H S =
      CubicCuts.edgeCutCard G (Finset.univ.filter fun x => e x ∈ S) := by
  rw [edgeCutCard_eq_arcBoundary, edgeCutCard_eq_arcBoundary]
  symm
  apply Finset.card_bij (fun p _ => (e p.1, e p.2))
  · intro p hp
    simp only [mem_arcBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.1, e.toHom.map_adj hp.2.2⟩
  · intro a _ b _ hab
    exact Prod.ext (e.injective (congrArg Prod.fst hab)) (e.injective (congrArg Prod.snd hab))
  · intro p hp
    refine ⟨(e.symm p.1, e.symm p.2), ?_, by simp⟩
    simp only [mem_arcBoundary, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨by simpa using hp.1, by simpa using hp.2.1, e.symm.toHom.map_adj hp.2.2⟩

private theorem iso_cubic_and_cuts {X Y : Type} [Fintype X] [Fintype Y]
    {G : SimpleGraph X} {H : SimpleGraph Y} (e : G ≃g H)
    (hg : CubicCuts.IsCubic G) (hc : CubicCuts.HasThreeEdgeCuts G) :
    CubicCuts.IsCubic H ∧ CubicCuts.HasThreeEdgeCuts H := by
  constructor
  · intro y
    simpa using (e.degree_eq (e.symm y)).trans (hg _)
  · intro S hS hS'
    rw [iso_cutCard e]
    apply hc
    · obtain ⟨y, hy⟩ := hS
      exact ⟨e.symm y, by simpa using hy⟩
    · intro he
      apply hS'
      apply Finset.eq_univ_of_forall
      intro y
      have hy : e.symm y ∈ Finset.univ.filter (fun x => e x ∈ S) := by
        rw [he]
        exact Finset.mem_univ _
      simpa using hy

/-- All the matching splices preserve cubicity and the three-edge cut bound. -/
theorem graft_cubic_and_cuts [Fintype B] [Fintype W]
    (D : Finset B) (m : Matching K A o)
    (hK : CubicCuts.IsCubic K) (hK' : CubicCuts.HasThreeEdgeCuts K)
    (hA : CubicCuts.IsCubic A) (hA' : CubicCuts.HasThreeEdgeCuts A) :
    CubicCuts.IsCubic (graft D m) ∧ CubicCuts.HasThreeEdgeCuts (graft D m) := by
  induction D using Finset.induction_on with
  | empty => exact iso_cubic_and_cuts (graftEmptyIso m) hK hK'
  | @insert i D hi ih =>
    let e := (bareNeighbors m hi).trans (m i)
    exact iso_cubic_and_cuts (graftInsertIso m hi)
      (CubicSplice.splice_isCubic _ _ _ _ e ih.1 hA)
      (SpliceCuts.hasThreeEdgeCuts_splice _ _ _ _ e ih.1 hA ih.2 hA')



/-- The two-colouring on each auxiliary copy is oriented to agree with the
base vertex's colour on all three terminals. -/
def graftColoring (D : Finset B) (m : Matching K A o) (cK : K.Coloring Bool)
    (cA : A.Coloring Bool) : (graft D m).Coloring Bool := by
  let color (a : GraftVertex D o) :=
    if a.val.1 ∈ D then if cA a.val.2 = cA o then !(cK a.val.1) else cK a.val.1
    else cK a.val.1
  apply SimpleGraph.Coloring.mk color
  intro a b hab
  rcases (graft_adj_iff m).mp hab with ⟨he, hA⟩ | ⟨hK, ha, hb⟩
  · have haD : a.val.1 ∈ D := by
      by_contra hn
      have haO : a.val.2 = o := not_not.mp (hn ∘ a.property.mpr)
      have hbO : b.val.2 = o := not_not.mp ((show b.val.1 ∉ D from he ▸ hn) ∘ b.property.mpr)
      exact hA.ne (haO.trans hbO.symm)
    have hbD : b.val.1 ∈ D := he ▸ haD
    have hcA := cA.valid hA
    change cA a.val.2 ≠ cA b.val.2 at hcA
    simp only [color, ite_eq_left haD, ite_eq_left hbD, he]
    cases hK : cK b.val.1 <;> cases ho : cA o <;> cases ha : cA a.val.2 <;>
      cases hb : cA b.val.2 <;> simp_all
  · have hc (z : GraftVertex D o) {j : B} (h : K.Adj z.val.1 j)
        (hz : z.val.2 = endpoint D m h) : color z = cK z.val.1 := by
      by_cases hd : z.val.1 ∈ D
      · have hv : cA z.val.2 ≠ cA o := by
          apply Ne.symm
          apply cA.valid
          simpa only [hz, endpoint, ite_eq_left hd] using
            (show A.Adj o (m z.val.1 ⟨j, h⟩).val from (m z.val.1 ⟨j, h⟩).property)
        simp [color, hd, hv]
      · simp [color, hd]
    rw [hc a hK ha, hc b hK.symm hb]
    exact cK.valid hK

/-- After all selected vertices have been replaced, only cycles in the
unreplaced base or cycles detected in an auxiliary copy can remain. -/
theorem graft_girth (D : Finset B) (m : Matching K A o) {g : ℕ}
    (hK : (g : ℕ∞) ≤ (K.induce {i | i ∉ D}).egirth)
    (hA : (g : ℕ∞) ≤ A.egirth) : (g : ℕ∞) ≤ (graft D m).egirth := by
  rw [le_egirth]
  intro a p hp
  by_cases h : ∃ b ∈ p.support, b.val.1 ∈ D
  · exact_mod_cast graft_cycle_length_of_replaced m hA p hp h
  · push Not at h
    let U : Set (GraftVertex D o) := {b | b.val.1 ∉ D}
    let q := p.induce U h
    let f : (graft D m).induce U →g K.induce {i | i ∉ D} :=
      ⟨fun b => ⟨b.val.val.1, b.property⟩, by
        intro a b hab
        rcases (graft_adj_iff m).mp hab with ⟨_, hA⟩ | ⟨hK, _, _⟩
        · exact (hA.ne (((unreplaced_iff a.val).mp a.property).trans
            ((unreplaced_iff b.val).mp b.property).symm)).elim
        · exact hK⟩
    have hf : Function.Injective f := by
      intro a b he
      apply Subtype.ext
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val he) (((unreplaced_iff a.val).mp a.property).trans
        ((unreplaced_iff b.val).mp b.property).symm)
    have hq : q.IsCycle := by
      apply Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce U).toHom)
      simpa [q] using hp
    have hl : q.length = p.length := by
      simpa [q] using (Walk.length_map (SimpleGraph.Embedding.induce U).toHom q).symm
    simpa only [Walk.length_map, hl] using hK.trans (hq.map hf).egirth_le_length

end Graft


section CompletedRing

variable {V W : Type} [Fintype V] [Fintype W]

/-- The selected vertices of the ring completion are exactly the new ones. -/
def ringVertices (V : Type) (b : ℕ) : Finset (V ⊕ Fin b) :=
  Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

omit [Fintype V] in
@[simp] theorem inl_notMem_ringVertices {b : ℕ} (v : V) :
    Sum.inl v ∉ ringVertices V b := by simp [ringVertices]

omit [Fintype V] in
@[simp] theorem inr_mem_ringVertices {b : ℕ} (i : Fin b) :
    Sum.inr i ∈ ringVertices V b := by simp [ringVertices]

variable {H : SimpleGraph V} {A : SimpleGraph W} {c : H.Coloring Bool}
  {b : ℕ} {o : W} (P : PortCycle H c b)

def cubicNeighborhoodEquiv {Z T : Type} [Fintype Z] [Fintype T]
    {G : SimpleGraph Z} {J : SimpleGraph T} (hG : CubicCuts.IsCubic G)
    (hJ : CubicCuts.IsCubic J) (v : Z) (w : T) : G.neighborSet v ≃ J.neighborSet w :=
  Fintype.equivOfCardEq (by
    rw [card_neighborSet_eq_degree, card_neighborSet_eq_degree, ← card_neighborFinset_eq_degree,
      ← card_neighborFinset_eq_degree, hG v, hJ w])

/-- The spoke goes to the distinguished terminal. The two cycle edges go to
the remaining terminals, in either order. -/
def ringMatching (hH : ∀ v, H.degree v ≤ 3) (hb : 4 ≤ b) (hA : CubicCuts.IsCubic A)
    (x : A.neighborSet o) : Matching (completion H P.port) A o :=
  let eqv j := cubicNeighborhoodEquiv (completion_degree_eq_three H P (by omega) hH) hA j o
  fun
  | .inl v => eqv (.inl v)
  | .inr i =>
    let e := eqv (.inr i)
    let spoke : (completion H P.port).neighborSet (.inr i) :=
      ⟨.inl (stubVertex (P.port i)), rfl⟩
    e.trans (Equiv.swap (e spoke) x)

@[simp] theorem ringMatching_spoke (hH : ∀ v, H.degree v ≤ 3) (hb : 4 ≤ b)
    (hA : CubicCuts.IsCubic A) (x : A.neighborSet o) (i : Fin b) :
    ringMatching P hH hb hA x (Sum.inr i) ⟨.inl (stubVertex (P.port i)), rfl⟩ = x := by
  simp [ringMatching]

private def ringCoreIso :
    (completion H P.port).induce {z | z ∉ ringVertices V b} ≃g H where
  toEquiv :=
    { toFun := fun
        | ⟨.inl w, _⟩ => w
        | ⟨.inr i, hi⟩ => False.elim (hi (inr_mem_ringVertices i))
      invFun := fun v => ⟨.inl v, inl_notMem_ringVertices v⟩
      left_inv := by
        rintro ⟨v | i, hv⟩
        · rfl
        · exact (hv (inr_mem_ringVertices i)).elim
      right_inv := fun _ => rfl }
  map_rel_iff' := by
    rintro ⟨(v | i), hv⟩ ⟨(w | j), hw⟩
    · rfl
    · exact (hw (inr_mem_ringVertices j)).elim
    · exact (hv (inr_mem_ringVertices i)).elim
    · exact (hv (inr_mem_ringVertices i)).elim

/-- The simple labelled graph produced by the full ring replacement satisfies
the frozen cubic predicate, including deletion of any two vertices. -/
theorem completedRing_cubic (hH : H.Connected) (hdeg : ∀ v, H.degree v ≤ 3)
    (hdef : HasDeficit H) (hb : 4 ≤ b) (hEven : Even b)
    (cA : A.Coloring Bool) (hA : CubicCuts.IsCubic A) (hcutA : CubicCuts.HasThreeEdgeCuts A)
    {g : ℕ} (hgH : (g : ℕ∞) ≤ H.egirth) (hgA : (g : ℕ∞) ≤ A.egirth)
    (m : Matching (completion H P.port) A o) :
    Cubic (SimpleNetwork.toNetwork (graft (ringVertices V b) m)) g := by
  let D := ringVertices V b
  let _ : Nonempty (GraftVertex D o) := ⟨bareVertex (.inl hH.nonempty.some) (by simp [D])⟩
  have hcubic := completion_degree_eq_three H P (by omega) hdeg
  obtain ⟨hd, hk⟩ := graft_cubic_and_cuts D m hcubic
    (ring_hasThreeEdgeCuts H hH P hb hdef) hA hcutA
  have hbase : (g : ℕ∞) ≤ ((completion H P.port).induce {z | z ∉ D}).egirth := by
    rw [le_egirth]
    intro x p hp
    let j := ringCoreIso P
    simpa only [Walk.length_map] using hgH.trans (hp.map (f := j.toHom) j.injective).egirth_le_length
  exact cubic_toNetwork _ (graftColoring D m (completionColoring H P hEven) cA) g hd hk
    (graft_girth D m hbase hgA)

end CompletedRing


section SectorBounds

variable {V E W L : Type}

private theorem embedding_massOn (G : Network V E) (J : Network W L)
    (j : NetworkEmbedding G J) (w : L → ℝ) (K : Finset E) (P : Finset L → Prop) :
    massOn J w (K.map j.label) P =
      massOn G (fun e => w (j.label e)) K (fun F => P (F.map j.label)) := by
  unfold massOn
  symm
  apply Finset.sum_bij (fun F _ => F.map j.label)
  · intro F hF
    exact Finset.mem_powerset.mpr (Finset.map_subset_map.mpr (Finset.mem_powerset.mp hF))
  · intro F _ F' _ h
    exact Finset.map_injective _ h
  · intro F hF
    obtain ⟨F', hF', he⟩ := Finset.subset_map_iff.mp (Finset.mem_powerset.mp hF)
    exact ⟨F', Finset.mem_powerset.mpr hF', he.symm⟩
  · intro F _
    rw [j.isForest_map_iff F, Finset.prod_map]

def restriction (G : Network V E) (R : Finset E) :
    Network V {e : E // e ∈ R} where
  src e := G.src e.val
  dst e := G.dst e.val
  loopless e := G.loopless e.val

private def restrictionEmbedding (G : Network V E) (R : Finset E) :
    NetworkEmbedding (restriction G R) G where
  vertex := Function.Embedding.refl _
  label := Function.Embedding.subtype _
  source _ := rfl
  target _ := rfl

private theorem massOn_weight_congr (G : Network V E) {w u : E → ℝ}
    (R : Finset E) (P : Finset E → Prop) (h : ∀ e ∈ R, w e = u e) :
    massOn G w R P = massOn G u R P := by
  unfold massOn
  apply Finset.sum_congr rfl
  intro F hF
  split_ifs
  · exact Finset.prod_congr rfl (fun e he => h e (Finset.mem_powerset.mp hF he))
  · rfl

/-- The good exterior mass satisfies the geometric bound when separation is
proved for forests supported on the exterior labels. -/
theorem exterior_good_lower [Fintype E] {I : Type} [Fintype I]
    (G : Network V E) {C : Finset V} (R : Finset E) (t : ℝ) (ht : 0 ≤ t)
    (cuts : I → List (Finset {e : E // e ∈ R})) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hseparate : ∀ F : Finset {e : E // e ∈ R},
      ¬ ComponentsMeetCoreOnce (restriction G R) C F →
        ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon t (Fintype.card I) h) * exteriorMass G (fun _ => t) R ≤
      goodExteriorMass G (fun _ => t) C R := by
  let j := restrictionEmbedding G R
  have hm : (Finset.univ : Finset {e : E // e ∈ R}).map j.label = R := by
    ext e
    simp [j, restrictionEmbedding]
  have hcomp (F : Finset {e : E // e ∈ R}) :
      ComponentsMeetCoreOnce G C (F.map j.label) ↔ ComponentsMeetCoreOnce (restriction G R) C F := by
    constructor
    · intro h x y hc hx hy
      exact h (j.conn_map F hc) hx hy
    · intro h x y hc hx hy
      exact h ((j.conn_map_iff F x y).mp hc) hx hy
  have hgood := (goodExteriorMass_bounds (restriction G R) t ht (R := Finset.univ)
    (C := C) cuts h hcard hdisj hlength (fun _ _ _ => Finset.subset_univ _)
    (fun F _ _ hF => hseparate F hF)).1
  unfold exteriorMass goodExteriorMass at hgood ⊢
  rw [← hm, embedding_massOn _ _ j, embedding_massOn _ _ j]
  have hevents :
      massOn (restriction G R) (fun _ => t) Finset.univ
        (fun F => ComponentsMeetCoreOnce G C (F.map j.label)) =
      massOn (restriction G R) (fun _ => t) Finset.univ (ComponentsMeetCoreOnce (restriction G R) C) := by
    unfold massOn
    simp only [hcomp]
  rw [hevents]
  exact hgood

/-- Turn an exterior good-mass estimate into bounds for any of the four
sectors on the full network. -/
theorem sector_bounds_of_good_lower (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e)
    {C : Finset V} {K R : Finset E} (hKR : Disjoint K R)
    (hinc : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    (P : Finset E → Prop) (hP : ∀ F, F ⊆ K ∪ R → (P F ↔ P (F ∩ K)))
    {t eps : ℝ} (hR : ∀ e ∈ R, w e = t)
    (hgood : (1 - eps) * exteriorMass G (fun _ => t) R ≤ goodExteriorMass G (fun _ => t) C R) :
    (1 - eps) * coreSectorMass G w K P * exteriorMass G (fun _ => t) R ≤
        completedSectorMass G w K R P ∧
      completedSectorMass G w K R P ≤ coreSectorMass G w K P * exteriorMass G (fun _ => t) R := by
  obtain ⟨hlo, hhi⟩ := completedSectorMass_bounds G w hw hKR hinc P hP
  have hg : goodExteriorMass G w C R = goodExteriorMass G (fun _ => t) C R :=
    massOn_weight_congr G R _ hR
  have hz : exteriorMass G w R = exteriorMass G (fun _ => t) R :=
    massOn_weight_congr G R _ hR
  rw [hg] at hlo
  rw [hz] at hhi
  refine ⟨?_, hhi⟩
  have hnonneg : 0 ≤ coreSectorMass G w K P := by
    unfold coreSectorMass massOn
    apply Finset.sum_nonneg
    intro F _
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => hw e)
    · exact le_rfl
  calc
    _ = coreSectorMass G w K P * ((1 - eps) * exteriorMass G (fun _ => t) R) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hgood hnonneg).trans hlo



private def UndirectedEmbedding.oriented {G : Network V E} {J : Network W L}
    (j : UndirectedEmbedding G J) :
    NetworkEmbedding (orientLabels G (fun e => J.src (j.label e) = j.vertex (G.dst e))) J where
  vertex := j.vertex
  label := j.label
  source e := by
    rcases j.links e with ⟨hs, _⟩ | ⟨hs, _⟩
    · have hne : J.src (j.label e) ≠ j.vertex (G.dst e) :=
        fun h => G.loopless e (j.vertex.injective (hs.symm.trans h))
      simpa only [orientLabels, ite_eq_right hne] using hs
    · simpa only [orientLabels, ite_eq_left hs] using hs
  target e := by
    rcases j.links e with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · have hne : J.src (j.label e) ≠ j.vertex (G.dst e) :=
        fun h => G.loopless e (j.vertex.injective (hs.symm.trans h))
      simpa only [orientLabels, ite_eq_right hne] using hd
    · simpa only [orientLabels, ite_eq_left hs] using hd

private theorem undirected_massOn [Fintype E] {G : Network V E} {J : Network W L}
    (j : UndirectedEmbedding G J) (w : L → ℝ) (P : Finset L → Prop) :
    massOn J w (Finset.univ.map j.label) P =
      mass G (fun e => w (j.label e)) (fun F => P (F.map j.label)) := by
  change massOn J w (Finset.univ.map j.oriented.label) P = _
  rw [embedding_massOn _ _ j.oriented, massOn_orientLabels, massOn_univ]
  rfl

/-- Every sector of the embedded core obeys the bounds with the same
exterior factor. This is the finite estimate used at a chosen depth. -/
theorem marked_bounds_of_good_lower [Fintype E] [Fintype L]
    {G : Network V E} {J : Network W L} (j : UndirectedEmbedding G J) (C : Finset W)
    (hC : ∀ v, j.vertex v ∈ C) (t : ℝ) (ht : 0 < t) (e f : E) (eps : ℝ)
    (hgood : let R := (Finset.univ.map j.label)ᶜ
      (1 - eps) * exteriorMass J (fun _ => t) R ≤ goodExteriorMass J (fun _ => t) C R) :
    let Z := exteriorMass J (fun _ => t) (Finset.univ.map j.label)ᶜ
    let Bnd := fun U U' : ℝ => (1 - eps) * U * Z ≤ U' ∧ U' ≤ U * Z
    Bnd (sectorA G (fun _ => t) e f) (sectorA J (fun _ => t) (j.label e) (j.label f)) ∧
    Bnd (sectorB G (fun _ => t) e f) (sectorB J (fun _ => t) (j.label e) (j.label f)) ∧
    Bnd (sectorC G (fun _ => t) e f) (sectorC J (fun _ => t) (j.label e) (j.label f)) ∧
    Bnd (sectorD G (fun _ => t) e f) (sectorD J (fun _ => t) (j.label e) (j.label f)) := by
  let K := Finset.univ.map j.label
  let R := Kᶜ
  let w := strippedWeights (fun _ : L => t) (j.label e) (j.label f)
  have he : j.label e ∈ K := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hf : j.label f ∈ K := Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have hinc (a : L) (ha : a ∈ K) : J.src a ∈ C ∧ J.dst a ∈ C := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp ha
    rcases j.links a with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact ⟨hs ▸ hC _, hd ▸ hC _⟩
    · exact ⟨hs ▸ hC _, hd ▸ hC _⟩
  have hw (a : L) : 0 ≤ w a := (strippedWeights_pos (fun _ => ht) _ _ a).le
  have hR (a : L) (ha : a ∈ R) : w a = t := by
    have ha' := Finset.mem_compl.mp ha
    have he' : a ≠ j.label e := fun h => ha' (h ▸ he)
    have hf' : a ≠ j.label f := fun h => ha' (h ▸ hf)
    simp [w, strippedWeights, Function.update_of_ne, he', hf']
  have hweights (a : E) : w (j.label a) = strippedWeights (fun _ => t) e f a := by
    simp [w, strippedWeights, Function.update_apply, j.label.injective.eq_iff]
  have hcore (P : Finset L → Prop) : coreSectorMass J w K P =
      mass G (strippedWeights (fun _ => t) e f) (fun F => P (F.map j.label)) := by
    rw [coreSectorMass, undirected_massOn j, funext hweights]
  have hfull (P : Finset L → Prop) : completedSectorMass J w K R P = mass J w P := by
    simp [completedSectorMass, R, massOn_univ]
  have hmark (a : E) (F : Finset E) : j.label a ∈ F.map j.label ↔ a ∈ F :=
    Finset.mem_map' j.label
  have hsplit (a : L) (ha : a ∈ K) (F : Finset L) : a ∈ F ∩ K ↔ a ∈ F := by
    simp [ha]
  have hdis : Disjoint K R := Finset.disjoint_left.mpr
    (fun _ ha hb => Finset.mem_compl.mp hb ha)
  have bound (P : Finset L → Prop) (hP : ∀ F, P F ↔ P (F ∩ K)) :=
    sector_bounds_of_good_lower J w hw hdis
      hinc P (fun F _ => hP F) hR hgood
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := bound (fun F => j.label e ∉ F ∧ j.label f ∉ F)
      (fun F => by simp [hsplit _ he, hsplit _ hf])
    simpa [hcore, hfull, sectorA, hmark, w, R, K] using h
  · have h := bound (fun F => j.label e ∈ F ∧ j.label f ∉ F)
      (fun F => by simp [hsplit _ he, hsplit _ hf])
    simpa [hcore, hfull, sectorB, hmark, w, R, K] using h
  · have h := bound (fun F => j.label e ∉ F ∧ j.label f ∈ F)
      (fun F => by simp [hsplit _ he, hsplit _ hf])
    simpa [hcore, hfull, sectorC, hmark, w, R, K] using h
  · have h := bound (fun F => j.label e ∈ F ∧ j.label f ∈ F)
      (fun F => by simp [hsplit _ he, hsplit _ hf])
    simpa [hcore, hfull, sectorD, hmark, w, R, K] using h

end SectorBounds

section CompletedExterior

variable {V W : Type} [Fintype V] [Fintype W]
  {H : SimpleGraph V} {A : SimpleGraph W} {c : H.Coloring Bool}
  {b : ℕ} {o : W} {P : PortCycle H c b}

abbrev completed (m : Matching (completion H P.port) A o) := graft (ringVertices V b) m

def oldVertex (o : W) {b : ℕ} (v : V) : GraftVertex (ringVertices V b) o :=
  ⟨(Sum.inl v, o), iff_of_false (inl_notMem_ringVertices v) (fun h => h rfl)⟩

omit [Fintype V] [Fintype W] in
private theorem oldVertex_eq {v : V} {a : GraftVertex (ringVertices V b) o}
    (h : a.val.1 = Sum.inl v) : a = oldVertex o v := by
  apply Subtype.ext
  exact Prod.ext h ((unreplaced_iff a).mp (h ▸ inl_notMem_ringVertices v))

omit [Fintype V] [Fintype W] in
theorem oldVertex_injective :
    Function.Injective (oldVertex o (V := V) (b := b)) :=
  fun _ _ h => Sum.inl.inj (congrArg (fun z => z.val.1) h)

def coreInclusion (m : Matching (completion H P.port) A o) : H ↪g completed m where
  toFun := oldVertex o
  inj' := fun _ _ h => Sum.inl.inj (congrArg (fun z => z.val.1) h)
  map_rel_iff' := by
    intro v w
    rw [graft_adj_iff]
    change (Sum.inl (β := Fin b) v = Sum.inl w ∧ A.Adj o o) ∨
      (∃ h : (completion H P.port).Adj (.inl v) (.inl w), o = endpoint _ m h ∧
        o = endpoint _ m h.symm) ↔ H.Adj v w
    simp [endpoint]

def copyVertex {b : ℕ} (i : Fin b) (w : {w : W // w ≠ o}) :
    GraftVertex (ringVertices V b) o :=
  ⟨(.inr i, w.val), iff_of_true (inr_mem_ringVertices i) w.property⟩

def copyInclusion (m : Matching (completion H P.port) A o) (i : Fin b) :
    A.induce {w | w ≠ o} ↪g completed m where
  toFun := copyVertex i
  inj' := fun _ _ h => Subtype.ext (congrArg (fun z => z.val.2) h)
  map_rel_iff' := by
    intro v w
    rw [graft_adj_iff]
    change ((Sum.inr i : V ⊕ Fin b) = Sum.inr i ∧ A.Adj v.val w.val) ∨
      (∃ h : (completion H P.port).Adj (.inr i) (.inr i),
        v.val = endpoint _ m h ∧ w.val = endpoint _ m h.symm) ↔ A.Adj v.val w.val
    simp

def graphEmbedding {X Y : Type} {G : SimpleGraph X} {J : SimpleGraph Y} (j : G ↪g J) :
    UndirectedEmbedding (SimpleNetwork.toNetwork G) (SimpleNetwork.toNetwork J) where
  vertex := j.toEmbedding
  label := j.mapEdgeSet
  links e := by
    have hl := (SimpleNetwork.link_toNetwork_iff G (e := e)).mp
      (show Link (SimpleNetwork.toNetwork G) e _ _ from Or.inl ⟨rfl, rfl⟩)
    apply (SimpleNetwork.link_toNetwork_iff J).mpr
    exact ⟨j.toHom.map_adj hl.1, by
      change Sym2.map j e.val = _
      rw [hl.2, Sym2.map_mk]
      rfl⟩

abbrev coreLabels (m : Matching (completion H P.port) A o) : Finset (completed m).edgeSet :=
  Finset.univ.map (coreInclusion m).mapEdgeSet

abbrev exteriorLabels (m : Matching (completion H P.port) A o) : Finset (completed m).edgeSet :=
  (coreLabels m)ᶜ

abbrev coreVertices (b : ℕ) (o : W) : Finset (GraftVertex (ringVertices V b) o) :=
  Finset.univ.map ⟨oldVertex o, oldVertex_injective⟩

omit [Fintype W] in
private theorem old_endpoints_of_coreLabel (m : Matching (completion H P.port) A o)
    {e : (completed m).edgeSet} (he : e ∈ coreLabels m) :
    ∃ (v w : V), Link (SimpleNetwork.toNetwork (completed m)) e (oldVertex o v) (oldVertex o w) := by
  obtain ⟨e, _, rfl⟩ := Finset.mem_map.mp he
  exact ⟨_, _, (graphEmbedding (coreInclusion m)).links e⟩

omit [Fintype W] in
private theorem coreLabel_of_old_link (m : Matching (completion H P.port) A o)
    {e : (completed m).edgeSet} {v w : V}
    (he : Link (SimpleNetwork.toNetwork (completed m)) e (oldVertex o v) (oldVertex o w)) :
    e ∈ coreLabels m := by
  have hadj := (coreInclusion m).map_rel_iff.mp
    ((SimpleNetwork.link_toNetwork_iff (completed m)).mp he).1
  let d := SimpleNetwork.labelOfAdj H hadj
  have hd : (coreInclusion m).mapEdgeSet d = e := by
    apply Subtype.ext
    rw [((SimpleNetwork.link_toNetwork_iff (completed m)).mp he).2]
    rfl
  exact hd ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)

theorem copyLabel_exterior (m : Matching (completion H P.port) A o) (i : Fin b)
    (e : (A.induce {w | w ≠ o}).edgeSet) : (copyInclusion m i).mapEdgeSet e ∈ exteriorLabels m := by
  apply Finset.mem_compl.mpr
  intro he
  obtain ⟨v, w, hl⟩ := old_endpoints_of_coreLabel m he
  have hc := (graphEmbedding (copyInclusion m i)).links e
  have eq := ((SimpleNetwork.link_toNetwork_iff (completed m)).mp hl).2.symm.trans
    ((SimpleNetwork.link_toNetwork_iff (completed m)).mp hc).2
  rw [Sym2.eq_iff] at eq
  rcases eq with ⟨eq, _⟩ | ⟨eq, _⟩ <;>
    have h := congrArg (fun z : GraftVertex (ringVertices V b) o => z.val.1) eq <;>
    exact nomatch (show Sum.inl v = Sum.inr i from h)

def copyExteriorLabels (m : Matching (completion H P.port) A o) (i : Fin b) :
    (A.induce {w | w ≠ o}).edgeSet ↪ {e : (completed m).edgeSet // e ∈ exteriorLabels m} :=
  ⟨fun e => ⟨(copyInclusion m i).mapEdgeSet e, copyLabel_exterior m i e⟩,
    fun _ _ h => (copyInclusion m i).mapEdgeSet.injective (congrArg Subtype.val h)⟩



variable {x : A.neighborSet o}

def selectedVertex (i : Fin b) (x : A.neighborSet o) :
    GraftVertex (ringVertices V b) o := copyVertex i ⟨x.val, x.property.ne.symm⟩

abbrev CopyShore (i : Fin b) (S : TerminalShore A o x) :
    Set (GraftVertex (ringVertices V b) o) :=
  {a | a.val.1 = Sum.inr i ∧ a.val.2 ∈ S.side}

private theorem first_spoke {hdeg : ∀ v, H.degree v ≤ 3} {hb : 4 ≤ b}
    {hA : CubicCuts.IsCubic A}
    (m : Matching (completion H P.port) A o) (hm : m = ringMatching P hdeg hb hA x)
    {e : (completed m).edgeSet} {v : V} {a : GraftVertex (ringVertices V b) o}
    (he : e ∈ exteriorLabels m)
    (hl : Link (SimpleNetwork.toNetwork (completed m)) e (oldVertex o v) a) :
    ∃ i : Fin b, v = stubVertex (P.port i) ∧ a = selectedVertex i x := by
  cases hbase : a.val.1 with
  | inl w =>
    have ha := oldVertex_eq hbase
    subst a
    exact (Finset.mem_compl.mp he (coreLabel_of_old_link m hl)).elim
  | inr i =>
    have hadj := ((SimpleNetwork.link_toNetwork_iff (completed m)).mp hl).1
    rcases (graft_adj_iff m).mp hadj with ⟨heq, _⟩ | ⟨ha, _, heq⟩
    · change Sum.inl v = a.val.1 at heq
      rw [hbase] at heq
      exact nomatch heq
    · change (completion H P.port).Adj (.inl v) a.val.1 at ha
      obtain ⟨⟨j, w⟩, hw⟩ := a
      change j = Sum.inr i at hbase
      subst j
      change v = stubVertex (P.port i) at ha
      subst v
      refine ⟨i, rfl, Subtype.ext (Prod.ext rfl ?_)⟩
      change w = x.val
      simpa only [hm, endpoint, inr_mem_ringVertices, ite_true, oldVertex, ringMatching_spoke] using heq

private theorem terminal_not_in_shore {hdeg : ∀ v, H.degree v ≤ 3} {hb : 4 ≤ b}
    {hA : CubicCuts.IsCubic A} (i k : Fin b) (S : TerminalShore A o x)
    (hj : (completion H P.port).Adj (Sum.inr i) (Sum.inr k)) :
    (ringMatching P hdeg hb hA x (Sum.inr i) ⟨Sum.inr k, hj⟩).val ∉ S.side := by
  apply S.other_out
  intro he
  have hn := (ringMatching P hdeg hb hA x (Sum.inr i)).injective
    (he.trans (ringMatching_spoke P hdeg hb hA x i).symm)
  exact nomatch congrArg Subtype.val hn

private theorem shore_edge_internal {hdeg : ∀ v, H.degree v ≤ 3} {hb : 4 ≤ b}
    {hA : CubicCuts.IsCubic A}
    (m : Matching (completion H P.port) A o) (hm : m = ringMatching P hdeg hb hA x)
    (i : Fin b) (S : TerminalShore A o x)
    {a d : GraftVertex (ringVertices V b) o}
    (had : (completed m).Adj a d) (ha : a ∈ CopyShore i S)
    (hd : d ≠ oldVertex o (stubVertex (P.port i))) :
    d.val.1 = Sum.inr i := by
  obtain ⟨⟨j, w⟩, hwa⟩ := a
  obtain ⟨⟨k, z⟩, hzd⟩ := d
  change j = Sum.inr i ∧ w ∈ S.side at ha
  obtain ⟨rfl, hw⟩ := ha
  rcases (graft_adj_iff m).mp had with ⟨h, _⟩ | ⟨h, heq, _⟩
  · exact h.symm
  · cases k with
    | inl v =>
      change stubVertex (P.port i) = v at h
      exact (hd (oldVertex_eq (congrArg Sum.inl h.symm))).elim
    | inr k =>
      have he : w = (ringMatching P hdeg hb hA x (Sum.inr i) ⟨Sum.inr k, h⟩).val := by
        simpa only [hm, endpoint, inr_mem_ringVertices, ite_true] using heq
      exact (terminal_not_in_shore i k S h (he ▸ hw)).elim

private theorem TerminalShore.mem_cut_of_link
    (S : TerminalShore A o x) {u v : {w : W // w ≠ o}}
    {e : (A.induce {w | w ≠ o}).edgeSet}
    (he : Link (SimpleNetwork.toNetwork (A.induce {w | w ≠ o})) e u v)
    (hu : u.val ∈ S.side) (hv : v.val ∉ S.side) : e ∈ S.cut := by
  rw [TerminalShore.cut, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases he with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · simp [hs, hd, hu, hv]
  · simp [hs, hd, hu, hv]

private theorem exterior_label_hits_cut {hdeg : ∀ v, H.degree v ≤ 3} {hb : 4 ≤ b}
    {hA : CubicCuts.IsCubic A}
    (m : Matching (completion H P.port) A o) (hm : m = ringMatching P hdeg hb hA x)
    (i : Fin b) (S : TerminalShore A o x)
    {a d : GraftVertex (ringVertices V b) o}
    (e : {e : (completed m).edgeSet // e ∈ exteriorLabels m})
    (hl : Link (SimpleNetwork.toNetwork (completed m)) e.val a d)
    (ha : a ∈ CopyShore i S) (hd : d ∉ CopyShore i S)
    (hd' : d ≠ oldVertex o (stubVertex (P.port i))) :
    e ∈ S.cut.map (copyExteriorLabels m i) := by
  have hadj := ((SimpleNetwork.link_toNetwork_iff (completed m)).mp hl).1
  have hi := shore_edge_internal m hm i S hadj ha hd'
  have ha' : a.val.2 ≠ o := a.property.mp (ha.1 ▸ inr_mem_ringVertices i)
  have hd'' : d.val.2 ≠ o := d.property.mp (hi ▸ inr_mem_ringVertices i)
  let u : {w : W // w ≠ o} := ⟨a.val.2, ha'⟩
  let v : {w : W // w ≠ o} := ⟨d.val.2, hd''⟩
  have hu : copyVertex i u = a := Subtype.ext (Prod.ext ha.1.symm rfl)
  have hv : copyVertex i v = d := Subtype.ext (Prod.ext hi.symm rfl)
  have hadj' : (A.induce {w | w ≠ o}).Adj u v := by
    apply (copyInclusion m i).map_rel_iff.mp
    change (completed m).Adj (copyVertex i u) (copyVertex i v)
    rwa [hu, hv]
  let e' := SimpleNetwork.labelOfAdj _ hadj'
  refine Finset.mem_map.mpr ⟨e', S.mem_cut_of_link (SimpleNetwork.link_labelOfAdj _ hadj')
    ha.2 (fun h => hd ⟨hi, h⟩), ?_⟩
  apply Subtype.ext
  apply SimpleNetwork.label_injective_of_link (completed m) _ hl
  have heq : Link (SimpleNetwork.toNetwork (completed m)) (copyInclusion m i |>.mapEdgeSet e')
      (copyVertex i u) (copyVertex i v) := by
    apply (SimpleNetwork.link_toNetwork_iff (completed m)).mpr
    refine ⟨?_, ?_⟩
    · rwa [hu, hv]
    · rfl
  rwa [hu, hv] at heq

private theorem walk_leaves_shore {Z : Type} {G : SimpleGraph Z} {u v : Z}
    (p : G.Walk u v) (S : Set Z) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a d, G.Adj a d ∧ a ∈ S ∧ d ∉ S ∧ d ∈ p.support := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a d v h p ih =>
    by_cases hd : d ∈ S
    · obtain ⟨x, y, hxy, hx, hy, hym⟩ := ih hd hv
      exact ⟨x, y, hxy, hx, hy, by simp [hym]⟩
    · exact ⟨a, d, h, hu, hd, by simp⟩



/-- A simple exterior path between distinct core vertices crosses all the
punctured cuts of the first copy it enters. -/
theorem exterior_separation (hdeg : ∀ v, H.degree v ≤ 3) (hb : 4 ≤ b)
    (hA : CubicCuts.IsCubic A) (x : A.neighborSet o)
    (m : Matching (completion H P.port) A o) (hm : m = ringMatching P hdeg hb hA x)
    {h : ℕ} (S : Fin h → TerminalShore A o x)
    (F : Finset {e : (completed m).edgeSet // e ∈ exteriorLabels m})
    (hbad : ¬ ComponentsMeetCoreOnce
      (restriction (SimpleNetwork.toNetwork (completed m)) (exteriorLabels m)) (coreVertices b o) F) :
    ∃ i : Fin b, ∀ k : Fin h, ¬ Disjoint F ((S k).cut.map (copyExteriorLabels m i)) := by
  unfold ComponentsMeetCoreOnce at hbad
  push Not at hbad
  obtain ⟨u, v, hc, hu, hv, hne⟩ := hbad
  obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hv
  let j := restrictionEmbedding (SimpleNetwork.toNetwork (completed m)) (exteriorLabels m)
  have hc' : Conn (SimpleNetwork.toNetwork (completed m)) (F.map j.label)
      (oldVertex o u) (oldVertex o v) := j.conn_map F hc
  obtain ⟨p⟩ := (SimpleNetwork.conn_iff_reachable_selectedGraph (completed m)).mp hc'
  obtain ⟨q, hq⟩ := p.toPath
  cases q with
  | nil => exact (hne rfl).elim
  | @cons _ a _ had q =>
    have huq := ((Walk.cons_isPath_iff had q).mp hq).2
    obtain ⟨l, hlF, hl⟩ := had
    obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hlF
    obtain ⟨i, hu, ha⟩ := first_spoke m hm l.property hl
    have hu' : oldVertex o (b := b) u = oldVertex o (stubVertex (P.port i)) :=
      congrArg (oldVertex o) hu
    refine ⟨i, fun k hdis => ?_⟩
    have hin : a ∈ CopyShore i (S k) := by
      rw [ha]
      exact ⟨rfl, (S k).selected_in⟩
    have hout : oldVertex o v ∉ CopyShore i (S k) := fun h =>
      nomatch (show Sum.inl v = Sum.inr i from h.1)
    obtain ⟨a', d, had, ha', hd, hdm⟩ := walk_leaves_shore q _ hin hout
    obtain ⟨e, heF, he⟩ := had
    obtain ⟨e, heSelected, rfl⟩ := Finset.mem_map.mp heF
    have hd' : d ≠ oldVertex o (stubVertex (P.port i)) :=
      fun h => huq ((h.trans hu'.symm) ▸ hdm)
    exact (Finset.disjoint_left.mp hdis heSelected) (exterior_label_hits_cut m hm i (S k) e he ha' hd hd')

/-- All sectors can use the same geometric error, with the exterior
normalizer computed at this particular depth. -/
theorem completedRing_good_mass (hdeg : ∀ v, H.degree v ≤ 3) (hb : 4 ≤ b)
    (hA : CubicCuts.IsCubic A) (x : A.neighborSet o) (h : ℕ)
    (S : Fin h → TerminalShore A o x) (hsize : ∀ k, (S k).cut.card = 2)
    (hdisj : Pairwise (fun i j => Disjoint (S i).cut (S j).cut))
    (t : ℝ) (ht : 0 ≤ t) :
    let m := ringMatching P hdeg hb hA x
    let J := SimpleNetwork.toNetwork (completed m)
    (1 - completionEpsilon t b h) * exteriorMass J (fun _ => t) (exteriorLabels m) ≤
      goodExteriorMass J (fun _ => t) (coreVertices b o) (exteriorLabels m) := by
  let m := ringMatching P hdeg hb hA x
  let cuts (i : Fin b) := List.ofFn fun k => (S k).cut.map (copyExteriorLabels m i)
  simpa only [Fintype.card_fin] using
    (exterior_good_lower (SimpleNetwork.toNetwork (completed m)) (exteriorLabels m) t ht
      (C := coreVertices b o) cuts h (by
        intro i D hD
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hD
        rw [Finset.card_map, hsize])
      (by
        intro i
        rw [List.pairwise_ofFn]
        intro j k hjk
        exact (Finset.disjoint_map _).mpr (hdisj hjk.ne))
      (fun _ => List.length_ofFn) (by
        intro F hF
        obtain ⟨i, hi⟩ := exterior_separation hdeg hb hA x m rfl S F hF
        refine ⟨i, ?_⟩
        intro D hD
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hD
        exact hi k))

end CompletedExterior


section Assembly

open Filter
open scoped Topology

private theorem completion_depth {t Q : ℝ} (ht : 0 < t) (hQ : Q < 1) (b : ℕ) :
    ∃ h : ℕ, 1 ≤ h ∧ completionEpsilon t b h < 1 ∧ Q < (1 - completionEpsilon t b h) ^ 2 := by
  have he := tendsto_completionEpsilon t b ht
  have hs : Tendsto (fun h => (1 - completionEpsilon t b h) ^ 2) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub he).pow 2
  have he' : ∀ᶠ h in atTop, completionEpsilon t b h < 1 :=
    he.eventually (Iio_mem_nhds zero_lt_one)
  have hs' : ∀ᶠ h in atTop, Q < (1 - completionEpsilon t b h) ^ 2 :=
    hs.eventually (Ioi_mem_nhds hQ)
  exact ((eventually_ge_atTop (1 : ℕ)).and (he'.and hs')).exists

private theorem simple_nonparallel {V E : Type} [Fintype V] [Fintype E]
    {G : Network V E} {g : ℕ} (h : SimpleBipartiteGirth G g) {e f : E} (hne : e ≠ f) :
    NonParallel G e f := fun hlink => hne (h.1 e f hlink)

private theorem covariance_of_good_exterior {V E W L : Type}
    [Fintype V] [Fintype E] [Fintype W] [Fintype L]
    {G : Network V E} {J : Network W L} (j : UndirectedEmbedding G J)
    (C : Finset W) (hC : ∀ v, j.vertex v ∈ C)
    {t : ℝ} (ht : 0 < t) {e f : E} (hne : e ≠ f)
    (hnp : NonParallel G e f) (hnp' : NonParallel J (j.label e) (j.label f))
    {eps : ℝ} (heps : eps < 1)
    (hsmall : sectorRatio G (fun _ => t) e f < (1 - eps) ^ 2)
    (R : Finset L) (hR : R = (Finset.univ.map j.label)ᶜ)
    (hgood : (1 - eps) * exteriorMass J (fun _ => t) R ≤ goodExteriorMass J (fun _ => t) C R) :
    0 < cov J (fun _ => t) (j.label e) (j.label f) := by
  subst R
  let R := (Finset.univ.map j.label)ᶜ
  have hb := marked_bounds_of_good_lower j C hC t ht e f eps hgood
  have hZ : 0 < exteriorMass J (fun _ => t) R :=
    ForestFactor.massOn_true_pos J _ (fun _ => ht.le) _
  have hA := sectorA_pos G (fun _ => ht) e f
  have hD := sectorD_pos G (fun _ => ht) hne hnp
  have hB : 0 ≤ sectorB G (fun _ => t) e f :=
    mass_nonneg G _ (fun a => (strippedWeights_pos (fun _ => ht) e f a).le) _
  have hC' : 0 ≤ sectorC G (fun _ => t) e f :=
    mass_nonneg G _ (fun a => (strippedWeights_pos (fun _ => ht) e f a).le) _
  have hQ : sectorRatio J (fun _ => t) (j.label e) (j.label f) < 1 :=
    ratio_lt_one_of_completion_bounds hZ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2
      hA hB hC' hD heps hsmall
  exact cov_pos_of_sectorRatio_lt_one J (fun _ => ht) (j.label.injective.ne hne) hnp' hQ

private theorem completedRing_violation {W Z : Type} [Fintype W] [Fintype Z]
    {H : SimpleGraph W} {A : SimpleGraph Z} {c : H.Coloring Bool}
    {b g : ℕ} (P : PortCycle H c b)
    (hb : 4 ≤ b) (hEven : Even b) (hconn : H.Connected)
    (hdeg : ∀ v, H.degree v ≤ 3) (hdef : HasDeficit H) (hgH : (g : ℕ∞) ≤ H.egirth)
    (cA : A.Coloring Bool) (hA : CubicCuts.IsCubic A) (hcutA : CubicCuts.HasThreeEdgeCuts A)
    (hgA : (g : ℕ∞) ≤ A.egirth) {o : Z} (x : A.neighborSet o)
    (h : ℕ) (S : Fin h → TerminalShore A o x) (hsize : ∀ k, (S k).cut.card = 2)
    (hdisj : Pairwise (fun i j => Disjoint (S i).cut (S j).cut))
    {t : ℝ} (ht : 0 < t) (htest : TestAt Cubic g t)
    {e f : H.edgeSet} (hne : e ≠ f)
    (heps : completionEpsilon t b h < 1)
    (hsmall : sectorRatio (SimpleNetwork.toNetwork H) (fun _ => t) e f <
      (1 - completionEpsilon t b h) ^ 2) : False := by
  let L := SimpleNetwork.toNetwork H
  generalize hm : ringMatching P hdeg hb hA x = m
  let J := SimpleNetwork.toNetwork (completed m)
  let j := graphEmbedding (coreInclusion m)
  let e' := j.label e
  let f' := j.label f
  have hC (v : W) : j.vertex v ∈ coreVertices b o :=
    Finset.mem_map_of_mem ⟨oldVertex o, oldVertex_injective⟩ (Finset.mem_univ _)
  have hgood : (1 - completionEpsilon t b h) * exteriorMass J (fun _ => t)
        (exteriorLabels m) ≤ goodExteriorMass J (fun _ => t) (coreVertices b o) (exteriorLabels m) := by
    subst m
    exact completedRing_good_mass (P := P) hdeg hb hA x h S hsize hdisj t ht.le
  have hnp : NonParallel L e f := fun hlink =>
    hne (SimpleNetwork.label_injective_of_link H (Or.inl ⟨rfl, rfl⟩) hlink)
  have hJ : Cubic J g :=
    completedRing_cubic P hconn hdeg hdef hb hEven cA hA hcutA hgH hgA m
  have hne' : e' ≠ f' := j.label.injective.ne hne
  have hnp' : NonParallel J (j.label e) (j.label f) := simple_nonparallel hJ.1 hne'
  have hc := covariance_of_good_exterior (G := L) (J := J) j (coreVertices b o)
    hC ht hne hnp hnp' heps hsmall (exteriorLabels m) (by
      ext a
      simp only [Finset.mem_compl]
      rfl) hgood
  exact hc.not_ge (htest J hJ e' f' hne')

/-- The fixed-fugacity sign consequence of the completion, conditional on
the balancing leaves and the auxiliary iteration of punctured cuts. -/
theorem complete_of_hyps (h₁ : LeafBalanceHyp) (h₂ : AuxIterationHyp) :
    ∀ g, 3 ≤ g → ∀ t, 0 < t → TestAt Cubic g t → TestAt Core g t := by
  intro g hg t ht htest V E _ _ G hG e f hef
  by_contra hn
  have hQ : sectorRatio G (fun _ => t) e f < 1 := by
    apply lt_of_not_ge
    intro hn'
    exact hn ((cov_nonpos_iff_one_le_sectorRatio G (fun _ => ht)
      hef (simple_nonparallel hG.1 hef)).mpr hn')
  obtain ⟨W, _, H, c, b, P, j, hb, hEven, hconn, hdeg, hdef, hgH, k, hk, hAeq, hBeq, hCeq, hDeq⟩ :=
    h₁ G g t hG ht e f hef
  have hQ₀ : sectorRatio (SimpleNetwork.toNetwork H) (fun _ => t) (j.label e) (j.label f) < 1 := by
    unfold sectorRatio
    rw [hAeq, hBeq, hCeq, hDeq, ratio_rescale_pos _ _ _ _ _ hk]
    exact hQ
  obtain ⟨h, hh, heps, hsmall⟩ := completion_depth ht hQ₀ b
  obtain ⟨Z, _, A, cA, o, x, S, hA, hcutA, hgA, hsize, hdisj⟩ := h₂ g hg h hh
  exact completedRing_violation P hb hEven hconn hdeg hdef hgH cA hA hcutA hgA x h S hsize hdisj
    ht htest (j.label.injective.ne hef) heps hsmall

/-- The conditional conclusion of Theorem 1.3, using the sealed
core approximation as the first reduction. -/
theorem cubicTarget_of_hyps (h₁ : LeafBalanceHyp) (h₂ : AuxIterationHyp) : CubicTarget :=
  cubic_of_reductions CoreApproximation.approx (complete_of_hyps h₁ h₂)

end Assembly

end LargeFugacity.CompletionAssembly
