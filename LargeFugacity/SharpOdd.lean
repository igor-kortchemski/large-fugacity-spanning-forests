module

public import LargeFugacity.SharpGeometry
public import LargeFugacity.LayerTransfer
public import LargeFugacity.ForestReflection
public import LargeFugacity.CovarianceBridge
public import LargeFugacity.PathNetwork
public import LargeFugacity.RatioSectors
public import LargeFugacity.AsymptoticRemainder
public import ForestCorrelations.Edge.Quotient
import Mathlib.Tactic

/-!
# The odd-order sharpness networks

Adding a two-edge path parallel to the first mark adds one vertex to the
marked block.  This file also develops the corresponding forest-sector
identities.
-/

set_option autoImplicit false

@[expose] public section

namespace LargeFugacity.SharpOdd

open ForestCorrelations
open LargeFugacity LayerTransfer Circuit SharpGeometry
open scoped Classical

/-- The second new label, traversed towards the added vertex. -/
theorem oddExtraOne_reverse_link (k : ℕ) :
    Link (oddLayeredNetwork k) (Sum.inr 1) (Sum.inl (0, 1)) (Sum.inr ()) := by
  exact Or.inr ⟨by simp [oddLayeredNetwork], by simp [oddLayeredNetwork]⟩

/-- The first new label, traversed away from the added vertex. -/
theorem oddExtraZero_reverse_link (k : ℕ) :
    Link (oddLayeredNetwork k) (Sum.inr 0) (Sum.inr ()) (Sum.inl (0, 0)) := by
  exact Or.inr ⟨by simp [oddLayeredNetwork], by simp [oddLayeredNetwork]⟩

/-- The ordered walk along the two new labels. -/
def oddExtraWalk (k : ℕ) :
    LabelledWalk (oddLayeredNetwork k) (Sum.inl (0, 1)) (Sum.inl (0, 0)) :=
  .cons (Sum.inr 1) (oddExtraOne_reverse_link k)
    (.cons (Sum.inr 0) (oddExtraZero_reverse_link k) (.nil (Sum.inl (0, 0))))

/-- The two-edge path from the target to the source of the first mark. -/
def oddExtraPath (k : ℕ) :
    LabelledPath (oddLayeredNetwork k)
      {oddFirstMark k, Sum.inr 0, Sum.inr 1} (Sum.inl (0, 1)) (Sum.inl (0, 0)) where
  walk := oddExtraWalk k
  vertices_nodup := by simp [oddExtraWalk]
  labels_nodup := by simp [oddExtraWalk]
  labels_subset := by
    intro e he
    simp only [oddExtraWalk, Circuit.LabelledWalk.edges_cons,
      Circuit.LabelledWalk.edges_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [oddFirstMark, oddLabel]

/-- The triangle formed by the first mark and the two new labels. -/
def oddExtraCycle (k : ℕ) :
    SimpleCycle (oddLayeredNetwork k)
      {oddFirstMark k, Sum.inr 0, Sum.inr 1} where
  start := Sum.inl (0, 0)
  finish := Sum.inl (0, 1)
  closing := oddFirstMark k
  closing_mem := by simp
  closing_link := map_link (firstMark_link k)
  path := oddExtraPath k
  closing_not_mem := by simp [oddExtraPath, oddExtraWalk, oddFirstMark, oddLabel]

@[simp] theorem oddFirstMark_mem_oddExtraCycle (k : ℕ) :
    oddFirstMark k ∈ (oddExtraCycle k).labelFinset := by
  simp [oddExtraCycle, SimpleCycle.labelFinset, SimpleCycle.labels]

/-- The added vertex lies on the triangle through the first mark. -/
theorem mem_oddExtraCycle_support (k : ℕ) :
    Sum.inr () ∈ (oddExtraCycle k).path.walk.support := by
  simp [oddExtraCycle, oddExtraPath, oddExtraWalk]

/-- Every vertex of the odd network lies in the marked block. -/
theorem mem_markedBlock_oddLayeredNetwork (k : ℕ) (x : OddLayerVertex k) :
    ∃ g, (g = oddFirstMark k ∨ CommonCycle (oddLayeredNetwork k) (oddFirstMark k) g) ∧
      Incident (oddLayeredNetwork k) g x := by
  classical
  rcases x with x | u
  · have h := BlockDistanceBase.mem_blockOrder_of_mem_cycle_support
      (oddSpanningOldCycle k) (oddFirstMark_mem_oddSpanningOldCycle k)
      (mem_oddSpanningOldCycle_support k x)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
  · cases u
    have h := BlockDistanceBase.mem_blockOrder_of_mem_cycle_support
      (oddExtraCycle k) (oddFirstMark_mem_oddExtraCycle k)
      (mem_oddExtraCycle_support k)
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h

/-- The first marked block has one more vertex than the original network. -/
theorem blockOrder_oddLayeredNetwork (k : ℕ) :
    blockOrder (oddLayeredNetwork k) (oddFirstMark k) = 2 * k + 3 := by
  classical
  unfold blockOrder
  apply Nat.le_antisymm
  · calc
      _ ≤ (Finset.univ : Finset (OddLayerVertex k)).card := Finset.card_le_univ _
      _ = 2 * k + 3 := by simp; omega
  · calc
      2 * k + 3 = (Finset.univ : Finset (OddLayerVertex k)).card := by simp; omega
      _ ≤ _ := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact mem_markedBlock_oddLayeredNetwork k x

/-- Old weights together with a common weight on the two added labels. -/
def oddWeights {k : ℕ} (w : LayerEdge k → ℝ) (t : ℝ) : OddLayerEdge k → ℝ
  | Sum.inl e => w e
  | Sum.inr _ => t

/-- Identify the two-edge replacement with the odd network. -/
def oddPathEmbedding (k : ℕ) :
    NetworkEmbedding
      (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1)
      (oddLayeredNetwork k) where
  vertex := {
    toFun
      | Sum.inl x => Sum.inl x
      | Sum.inr _ => Sum.inr ()
    inj' := by
      rintro (x | i) (y | j) h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · contradiction
      · contradiction
      · apply congrArg Sum.inr
        exact Subsingleton.elim _ _ }
  label := Function.Embedding.refl _
  source e := by
    rcases e with e | i
    · rfl
    · fin_cases i <;> simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex,
        oddLayeredNetwork, firstMark, layeredNetwork]
  target e := by
    rcases e with e | i
    · rfl
    · fin_cases i <;> simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex,
        oddLayeredNetwork, firstMark, layeredNetwork]

/-- Forests are unchanged by the identification with path replacement. -/
theorem isForest_odd_eq_replacement (k : ℕ) (F : Finset (OddLayerEdge k)) :
    IsForest (oddLayeredNetwork k) F ↔
      IsForest (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1) F := by
  simpa only [oddPathEmbedding, Finset.map_refl] using
    (oddPathEmbedding k).isForest_map_iff F

/-- Weighted forest mass is unchanged by the identification with path replacement. -/
theorem mass_odd_eq_replacement (k : ℕ) (w : LayerEdge k → ℝ) (t : ℝ)
    (P : Finset (OddLayerEdge k) → Prop) :
    mass (oddLayeredNetwork k) (PathNetwork.replacementWeights w t) P =
      mass (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1)
        (PathNetwork.replacementWeights w t) P := by
  classical
  unfold mass
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F hF
  rw [← isForest_odd_eq_replacement k F]

open LargeFugacity.EffectivePath

/-- The weight of a pair of old-label and fresh-path subsets. -/
theorem prod_replacement_weights {E : Type} [Fintype E] {l : ℕ}
    (w : E → ℝ) (t : ℝ) (A : Finset E) (Q : Finset (Fin l)) :
    (∏ x ∈ A.image Sum.inl ∪ Q.image Sum.inr, PathNetwork.replacementWeights w t x) =
      (∏ e ∈ A, w e) * t ^ Q.card := by
  classical
  have hd : Disjoint (A.image Sum.inl) (Q.image Sum.inr) := by
    simp [Finset.disjoint_left]
  rw [Finset.prod_union hd]
  congr 1
  · rw [Finset.prod_image]
    · rfl
    · intro a _ b _ hab
      exact Sum.inl.inj hab
  · rw [Finset.prod_image]
    · simp [PathNetwork.replacementWeights]
    · intro a _ b _ hab
      exact Sum.inr.inj hab

/-- A replacement mass split recording both the old labels and the path sector. -/
theorem massOn_replacement_pairs_full {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) {l : ℕ} (t : ℝ)
    (R : Finset (E ⊕ Fin (l + 1)) → Prop) :
    massOn (PathNetwork.replacementNetwork G g l) (PathNetwork.replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) R =
    ∑ A ∈ (Finset.univ.erase g).powerset, ∑ Q ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
      if (IsForest G A ∧ (Q = Finset.univ → ¬ Conn G A (G.src g) (G.dst g))) ∧
          R (A.image Sum.inl ∪ Q.image Sum.inr)
      then (∏ e ∈ A, w e) * t ^ Q.card else 0 := by
  classical
  unfold massOn
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun F _ => (oldPart F, pathPart F))
    (fun AQ _ => AQ.1.image Sum.inl ∪ AQ.2.image Sum.inr) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_powerset] at hF
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨?_, Finset.subset_univ _⟩
    intro e he
    have heF := (Finset.mem_filter.mp he).2
    have heL := hF heF
    simp only [oldLabels, freshPathLabels, Finset.mem_union, Finset.mem_image] at heL
    rcases heL with ⟨a, ha, hae⟩ | ⟨i, _, h⟩
    · cases hae
      exact ha
    · contradiction
  · intro AQ hAQ
    rw [Finset.mem_product] at hAQ
    have hA := Finset.mem_powerset.mp hAQ.1
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hA he))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (by simp [freshPathLabels])
  · intro F _
    ext x
    rcases x with e | i <;> simp [oldPart, pathPart]
  · intro AQ _
    apply Prod.ext <;> simp [oldPart, pathPart]
  · intro F hF
    have hFsub := Finset.mem_powerset.mp hF
    have hdecomp : (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr = F := by
      ext x
      rcases x with e | i <;> simp [oldPart, pathPart]
    rw [PathNetwork.isForest_admissible_iff G g hFsub]
    have hp := prod_replacement_weights w t (oldPart F) (pathPart F)
    rw [hdecomp] at hp
    rw [hdecomp, hp]
    by_cases hcond : (IsForest G (oldPart F) ∧
        (pathPart F = Finset.univ → ¬ Conn G (oldPart F) (G.src g) (G.dst g))) ∧ R F <;>
      simp [hcond]

/-- Enumerate the four sectors of a two-label path. -/
theorem sum_two_edge_powerset {M : Type} [AddCommMonoid M] (h : Finset (Fin 2) → M) :
    (∑ Q ∈ (Finset.univ : Finset (Fin 2)).powerset, h Q) =
      h ∅ + h {0} + h {1} + h {0, 1} := by
  classical
  have hpow : (Finset.univ : Finset (Fin 2)).powerset = {∅, {0}, {1}, {0, 1}} := by
    decide
  have h0 : (∅ : Finset (Fin 2)) ∉ ({{0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h1 : ({0} : Finset (Fin 2)) ∉ ({{1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  have h2 : ({1} : Finset (Fin 2)) ∉ ({{0, 1}} : Finset (Finset (Fin 2))) := by decide
  rw [hpow, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2]
  simp [add_assoc]

/-- The four-sector calculation for a parallel two-edge path. -/
theorem rayleigh_sub_of_two_edge_sectors {t A B C D A' B' C' D' : ℝ}
    (hA : A' = (1 + 2 * t) * A + t ^ 2 * B)
    (hB : B' = (1 + 2 * t) * B)
    (hC : C' = (1 + 2 * t) * C + t ^ 2 * D)
    (hD : D' = (1 + 2 * t) * D) :
    B' * C' - A' * D' = (1 + 2 * t) ^ 2 * (B * C - A * D) := by
  rw [hA, hB, hC, hD]
  ring

/-- Stripping the two old marks gives exactly the replacement weights. -/
theorem stripped_oddWeights {k : ℕ} (w : LayerEdge k → ℝ) (t : ℝ)
    (e f : LayerEdge k) :
    RatioSectors.strippedWeights (oddWeights w t) (oddLabel e) (oddLabel f) =
      PathNetwork.replacementWeights (RatioSectors.strippedWeights w e f) t := by
  funext g
  rcases g with g | j <;>
    simp [RatioSectors.strippedWeights, oddWeights, oddLabel,
      PathNetwork.replacementWeights, Function.update_apply];
    split_ifs <;> rfl

/-- The partition-function form of the same four-sector transformation. -/
theorem partition_of_two_edge_sectors {t A B C D A' B' C' D' : ℝ}
    (hA : A' = (1 + 2 * t) * A + t ^ 2 * B)
    (hB : B' = (1 + 2 * t) * B)
    (hC : C' = (1 + 2 * t) * C + t ^ 2 * D)
    (hD : D' = (1 + 2 * t) * D) :
    A' + B' + C' + D' = (1 + 2 * t) * (A + B + C + D) + t ^ 2 * (B + D) := by
  rw [hA, hB, hC, hD]
  ring

/-- The full label set is the original replaced label together with the old
complement and the fresh path. -/
theorem replacement_labels_insert {E : Type} [Fintype E] (g : E) {l : ℕ} :
    insert (Sum.inl g) (oldLabels g ∪ freshPathLabels (l + 1)) =
      (Finset.univ : Finset (E ⊕ Fin (l + 1))) := by
  classical
  ext x
  rcases x with e | i
  · by_cases h : e = g
    · subst e
      simp [oldLabels, freshPathLabels]
    · have h' : g ≠ e := Ne.symm h
      simp [oldLabels, freshPathLabels, h]
  · simp [oldLabels, freshPathLabels]

/-- Evaluate the four fresh-path sectors for any predicate on the full
forest. -/
theorem sum_two_edge_replacement {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (t : ℝ)
    (R : Finset (E ⊕ Fin 2) → Prop) (A : Finset E) :
    (∑ Q ∈ (Finset.univ : Finset (Fin 2)).powerset,
      if (IsForest G A ∧ (Q = Finset.univ → ¬ Conn G A (G.src g) (G.dst g))) ∧
          R (A.image Sum.inl ∪ Q.image Sum.inr)
      then (∏ e ∈ A, w e) * t ^ Q.card else 0) =
    if IsForest G A then
      (∏ e ∈ A, w e) *
        ((if R (A.image Sum.inl) then 1 else 0) +
          t * (if R (insert (Sum.inr 0) (A.image Sum.inl)) then 1 else 0) +
          t * (if R (insert (Sum.inr 1) (A.image Sum.inl)) then 1 else 0) +
          t ^ 2 * (if ¬ Conn G A (G.src g) (G.dst g) ∧
            R (A.image Sum.inl ∪ Finset.univ.image Sum.inr) then 1 else 0))
    else 0 := by
  classical
  rw [sum_two_edge_powerset]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hnil : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hs0 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hs1 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  simp [hnil, hs0, hs1]
  rw [huniv]
  generalize ha : (∏ e ∈ A, w e) = a
  by_cases hA : IsForest G A
  · by_cases hR : R (A.image Sum.inl) <;>
      by_cases hR0 : R (insert (Sum.inr 0) (A.image Sum.inl)) <;>
      by_cases hR1 : R (insert (Sum.inr 1) (A.image Sum.inl)) <;>
      by_cases hR2 : R (insert (Sum.inr 0) (insert (Sum.inr 1) (A.image Sum.inl))) <;>
      by_cases hsep : ¬ Conn G A (G.src g) (G.dst g) <;>
      simp [hA, hR, hR0, hR1, hR2, hsep] <;> ring
  · simp [hA]


/-- Connectivity is unchanged by the identification with path replacement. -/
theorem conn_odd_eq_replacement (k : ℕ) (F : Finset (OddLayerEdge k))
    (x y : LayerVertex k ⊕ Fin 1) :
    Conn (oddLayeredNetwork k) F ((oddPathEmbedding k).vertex x)
      ((oddPathEmbedding k).vertex y) ↔
      Conn (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1) F x y := by
  have h := (oddPathEmbedding k).conn_map_iff F x y
  simpa only [oddPathEmbedding, Finset.map_refl] using h

/-- The old network embedded in the odd network. -/
def oddOldEmbedding (k : ℕ) : NetworkEmbedding (layeredNetwork k) (oddLayeredNetwork k) where
  vertex := ⟨Sum.inl, Sum.inl_injective⟩
  label := ⟨oddLabel, oddLabel_injective⟩
  source _ := rfl
  target _ := rfl

/-- Connectivity among old vertices using only old labels. -/
theorem conn_odd_old_iff (k : ℕ) (A : Finset (LayerEdge k)) (x y : LayerVertex k) :
    Conn (oddLayeredNetwork k) (A.image oddLabel) (Sum.inl x) (Sum.inl y) ↔
      Conn (layeredNetwork k) A x y := by
  simpa only [Finset.map_eq_image, oddOldEmbedding, Function.Embedding.coeFn_mk] using
    (oddOldEmbedding k).conn_map_iff A x y

/-- Old labels cannot connect an old vertex to the added vertex. -/
theorem not_conn_odd_old_extra (k : ℕ) (A : Finset (LayerEdge k)) (x : LayerVertex k) :
    ¬ Conn (oddLayeredNetwork k) (A.image oddLabel) (Sum.inl x) (Sum.inr ()) := by
  intro h
  have h' := (oddOldEmbedding k).conn_map_eq_or_inRange A
    (by simpa only [Finset.map_eq_image, oddOldEmbedding, Function.Embedding.coeFn_mk] using h)
  rcases h' with heq | ⟨hx, hy⟩
  · contradiction
  · rcases hy with ⟨y, hy⟩
    contradiction

/-- The full fresh path connects the two attachment vertices. -/
theorem conn_replacement_full (k : ℕ) (A : Finset (LayerEdge k)) :
    Conn (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1)
      (A.image Sum.inl ∪ Finset.univ.image Sum.inr)
      (Sum.inl ((layeredNetwork k).src (firstMark k)))
      (Sum.inl ((layeredNetwork k).dst (firstMark k))) := by
  let x : LayerVertex k ⊕ Fin 1 := Sum.inl ((layeredNetwork k).src (firstMark k))
  let y : LayerVertex k ⊕ Fin 1 := Sum.inl ((layeredNetwork k).dst (firstMark k))
  have h := conn_odd_eq_replacement k
    (A.image Sum.inl ∪ Finset.univ.image Sum.inr) x y
  rw [← h]
  apply conn_trans (oddLayeredNetwork k)
    (y := Sum.inr ()) (conn_of_mem (oddLayeredNetwork k) (e := Sum.inr 0) (by simp))
  exact conn_of_mem (oddLayeredNetwork k) (e := Sum.inr 1) (by simp)

/-- Embed the fresh two-edge path into its replacement network. -/
private def replacementFreshEmbedding {V E : Type} (G : Network V E) (g : E) :
    NetworkEmbedding (EffectivePath.pathNetwork 2)
      (PathNetwork.replacementNetwork G g 1) where
  vertex := {
    toFun := PathNetwork.pathVertex G g
    inj' := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp [PathNetwork.pathVertex] at hij ⊢ <;>
        first
        | exact (G.loopless g hij).elim
        | exact (G.loopless g hij.symm).elim
  }
  label := ⟨Sum.inr, Sum.inr_injective⟩
  source _ := rfl
  target _ := rfl

/-- Embed the old network into its replacement. -/
private def replacementOldEmbedding {V E : Type} (G : Network V E) (g : E) :
    NetworkEmbedding G (PathNetwork.replacementNetwork G g 1) where
  vertex := ⟨Sum.inl, Sum.inl_injective⟩
  label := ⟨Sum.inl, Sum.inl_injective⟩
  source _ := rfl
  target _ := rfl

/-- A proper subset of the fresh two-edge path cannot connect its terminals. -/
private theorem not_conn_fresh_ends_of_proper {V E : Type} (G : Network V E) (g : E)
    [DecidableEq (E ⊕ Fin 2)]
    {Q : Finset (Fin 2)} (hQ : Q ≠ Finset.univ) :
    ¬ Conn (PathNetwork.replacementNetwork G g 1) (Q.image Sum.inr)
      (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by
  intro hc
  have hpath : Conn (EffectivePath.pathNetwork 2) Q 0 2 := by
    have h := (replacementFreshEmbedding G g).conn_map_iff Q (0 : Fin 3) 2
    have hlabels : Finset.map (replacementFreshEmbedding G g).label Q = Q.image Sum.inr := by
      ext i
      simp [replacementFreshEmbedding]
    have hsrc : (replacementFreshEmbedding G g).vertex 0 = Sum.inl (G.src g) := by
      change PathNetwork.pathVertex G g (0 : Fin 3) = _
      simp [PathNetwork.pathVertex]
    have hdst : (replacementFreshEmbedding G g).vertex 2 = Sum.inl (G.dst g) := by
      change PathNetwork.pathVertex G g (2 : Fin 3) = _
      simp [PathNetwork.pathVertex]
    have hc' : Conn (PathNetwork.replacementNetwork G g 1)
        (Finset.map (replacementFreshEmbedding G g).label Q)
        ((replacementFreshEmbedding G g).vertex 0)
        ((replacementFreshEmbedding G g).vertex 2) := by
      rw [hlabels, hsrc, hdst]
      exact hc
    exact h.mp hc'
  have h0 := EffectivePath.mem_of_conn_path hpath (i := (0 : Fin 2)) (by decide) (by decide)
  have h1 := EffectivePath.mem_of_conn_path hpath (i := (1 : Fin 2)) (by decide) (by decide)
  apply hQ
  apply Finset.eq_univ_of_forall
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-- Connectivity through a proper replacement path is exactly old connectivity. -/
private theorem conn_proper_replacement_iff {V E : Type} (G : Network V E) (g : E)
    [DecidableEq (E ⊕ Fin 2)]
    (A : Finset E) {Q : Finset (Fin 2)} (hQ : Q ≠ Finset.univ) :
    Conn (PathNetwork.replacementNetwork G g 1)
        (A.image Sum.inl ∪ Q.image Sum.inr)
        (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ↔
      Conn G A (G.src g) (G.dst g) := by
  constructor
  · intro hconn
    classical
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin 2, j ∉ Q := by
      by_contra h
      apply hQ
      apply Finset.eq_univ_of_forall
      intro j
      by_contra hj
      exact h ⟨j, hj⟩
    let anchor : V := if j₀ = 0 then G.dst g else G.src g
    let collapse : (V ⊕ Fin 1) → V
      | Sum.inl x => x
      | Sum.inr _ => anchor
    let R : (V ⊕ Fin 1) → (V ⊕ Fin 1) → Prop := fun x y =>
      Conn G A (collapse x) (collapse y)
    have hR : Equivalence R := by
      constructor
      · intro x
        exact conn_refl G A (collapse x)
      · intro x y h
        exact conn_symm G h
      · intro x y z hxy hyz
        exact conn_trans G hxy hyz
    have holdLink {e : E} {x y : V ⊕ Fin 1}
        (hl : Link (PathNetwork.replacementNetwork G g 1) (Sum.inl e) x y) :
        Link G e (collapse x) (collapse y) := by
      rcases hl with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · change Sum.inl (G.src e) = x at hx
        change Sum.inl (G.dst e) = y at hy
        subst x
        subst y
        exact Or.inl ⟨rfl, rfl⟩
      · change Sum.inl (G.src e) = y at hx
        change Sum.inl (G.dst e) = x at hy
        subst x
        subst y
        exact Or.inr ⟨rfl, rfl⟩
    have hfreshLink {i : Fin 2} {x y : V ⊕ Fin 1}
        (hi : i ∈ Q)
        (hl : Link (PathNetwork.replacementNetwork G g 1) (Sum.inr i) x y) :
        collapse x = collapse y := by
      rcases hl with ⟨hx, hy⟩ | ⟨hx, hy⟩
      all_goals
        fin_cases i <;> fin_cases j₀
        all_goals
          simp only [PathNetwork.replacementNetwork, PathNetwork.pathVertex] at hx hy
          simp_all [collapse, anchor]
          all_goals
            rw [← hx, ← hy]
    have hstep : (fun x y =>
        ∃ e ∈ A.image Sum.inl ∪ Q.image Sum.inr,
          Link (PathNetwork.replacementNetwork G g 1) e x y) ≤ R := by
      intro x y hxy
      obtain ⟨e, he, hl⟩ := hxy
      rcases Finset.mem_union.mp he with heOld | heFresh
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heOld
        exact Relation.EqvGen.rel _ _ ⟨a, ha, holdLink hl⟩
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp heFresh
        have heq := hfreshLink hi hl
        change Conn G A (collapse x) (collapse y)
        rw [heq]
        exact conn_refl G A _
    have hgen : Relation.EqvGen
        (fun x y => ∃ e ∈ A.image Sum.inl ∪ Q.image Sum.inr,
          Link (PathNetwork.replacementNetwork G g 1) e x y)
        (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := hconn
    have hcollapsed : Relation.EqvGen R (Sum.inl (G.src g)) (Sum.inl (G.dst g)) :=
      @Relation.EqvGen.mono (V ⊕ Fin 1)
        (fun x y => ∃ e ∈ A.image Sum.inl ∪ Q.image Sum.inr,
          Link (PathNetwork.replacementNetwork G g 1) e x y) R hstep
        (Sum.inl (G.src g)) (Sum.inl (G.dst g)) hgen
    have hcollapsed' := hR.eqvGen_iff.mp hcollapsed
    simpa only [R, collapse] using hcollapsed'
  · intro hold
    have hemb := (replacementOldEmbedding G g).conn_map_iff A (G.src g) (G.dst g)
    have hnew : Conn (PathNetwork.replacementNetwork G g 1)
        (A.image Sum.inl) (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by
      simpa only [replacementOldEmbedding, Finset.map_eq_image,
        Function.Embedding.coeFn_mk] using hemb.mpr hold
    exact conn_mono _ Finset.subset_union_left hnew

/-- Connectivity is unchanged in every proper fresh sector of the odd network. -/
theorem conn_odd_proper_fresh_iff (k : ℕ) (A : Finset (LayerEdge k))
    [DecidableEq (OddLayerEdge k)]
    {Q : Finset (Fin 2)} (hQ : Q ≠ Finset.univ) :
    Conn (oddLayeredNetwork k) (A.image oddLabel ∪ Q.image Sum.inr)
      (Sum.inl ((layeredNetwork k).src (firstMark k)))
      (Sum.inl ((layeredNetwork k).dst (firstMark k))) ↔
      Conn (layeredNetwork k) A ((layeredNetwork k).src (firstMark k))
        ((layeredNetwork k).dst (firstMark k)) := by
  let x : LayerVertex k ⊕ Fin 1 := Sum.inl ((layeredNetwork k).src (firstMark k))
  let y : LayerVertex k ⊕ Fin 1 := Sum.inl ((layeredNetwork k).dst (firstMark k))
  have h := conn_odd_eq_replacement k (A.image Sum.inl ∪ Q.image Sum.inr) x y
  have hxv : (oddPathEmbedding k).vertex x =
      Sum.inl ((layeredNetwork k).src (firstMark k)) := rfl
  have hyv : (oddPathEmbedding k).vertex y =
      Sum.inl ((layeredNetwork k).dst (firstMark k)) := rfl
  rw [hxv, hyv] at h
  have hconn := h.trans
    (conn_proper_replacement_iff (layeredNetwork k) (firstMark k) A hQ)
  have hlabels : A.image oddLabel = A.image Sum.inl := by
    ext e
    simp [oddLabel]
  rw [hlabels]
  exact hconn

/-- The full fresh-path sector of a length-two replacement. -/
theorem massOn_replacement_full_path {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (t : ℝ) (P : Finset E → Prop) :
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => pathPart F = Finset.univ ∧ P (oldPart F)) =
    t ^ 2 * massOn G w (Finset.univ.erase g)
      (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  classical
  rw [massOn_replacement_pairs_full]
  unfold massOn
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A hA
  rw [sum_two_edge_powerset]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hempty : (∅ : Finset (Fin 2)) ≠ ({0, 1} : Finset (Fin 2)) := by decide
  simp [EffectivePath.pathPart, EffectivePath.oldPart,
    Finset.card_insert_of_notMem, huniv, hempty,
    and_left_comm, and_comm]; ring_nf

/-- Proper fresh-path subsets have the common weight `1 + 2t`. -/
theorem massOn_replacement_proper_path {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (t : ℝ) (P : Finset E → Prop) :
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => P (oldPart F) ∧ pathPart F ≠ Finset.univ) =
    (1 + 2 * t) * massOn G w (Finset.univ.erase g) P := by
  classical
  have hsplit :
      massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => P (oldPart F)) =
      massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => pathPart F = Finset.univ ∧ P (oldPart F)) +
      massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => P (oldPart F) ∧ pathPart F ≠ Finset.univ) := by
    unfold massOn
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro F hF
    by_cases hfull : pathPart F = Finset.univ <;>
      simp [hfull, and_comm]
  have htotal := PathNetwork.massOn_replacement G w g (l := 1) t P
  calc
    massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => P (oldPart F) ∧ pathPart F ≠ Finset.univ) =
      (massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => pathPart F = Finset.univ ∧ P (oldPart F)) +
       massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => P (oldPart F) ∧ pathPart F ≠ Finset.univ)) -
       massOn (PathNetwork.replacementNetwork G g 1)
        (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
        (fun F => pathPart F = Finset.univ ∧ P (oldPart F)) := by ring
    _ = _ := by rw [← hsplit]
    _ = _ := by
      rw [htotal, massOn_replacement_full_path]
      simp only [EffectivePath.properPathWeight, Nat.reduceAdd]
      ring

/-- The full fresh path connects the two terminals in every replacement. -/
private theorem conn_full_replacement {V E : Type} (G : Network V E) (g : E)
    (A : Finset E) :
    Conn (PathNetwork.replacementNetwork G g 1)
      (A.image Sum.inl ∪ Finset.univ.image Sum.inr)
      (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by
  have h0 : Link (PathNetwork.replacementNetwork G g 1) (Sum.inr 0)
      (Sum.inl (G.src g)) (Sum.inr 0) := by
    exact Or.inl ⟨by simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex],
      by simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex]⟩
  have h1 : Link (PathNetwork.replacementNetwork G g 1) (Sum.inr 1)
      (Sum.inr 0) (Sum.inl (G.dst g)) := by
    exact Or.inl ⟨by simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex],
      by simp [PathNetwork.replacementNetwork, PathNetwork.pathVertex]⟩
  exact conn_trans _
    (conn_of_mem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)))
    (conn_of_mem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)))

/-- In a mixed sector, terminal separation is old separation and the fresh
path subset must be proper. -/
private theorem massOn_replacement_separated {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (t : ℝ) (P : Finset E → Prop) :
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => ¬ Conn (PathNetwork.replacementNetwork G g 1) F
        (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ∧ P (oldPart F)) =
    (1 + 2 * t) * massOn G w (Finset.univ.erase g)
      (fun A => ¬ Conn G A (G.src g) (G.dst g) ∧ P A) := by
  classical
  let H := PathNetwork.replacementNetwork G g 1
  let L : Finset (E ⊕ Fin (1 + 1)) := oldLabels g ∪ freshPathLabels (1 + 1)
  have hdecomp (F : Finset (E ⊕ Fin (1 + 1))) (hF : F ⊆ L) :
      (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr = F := by
    ext z
    rcases z with e | i
    · simp [EffectivePath.oldPart]
    · simp [EffectivePath.pathPart]
  have hevent (F : Finset (E ⊕ Fin (1 + 1))) (hF : F ⊆ L) :
      (¬ Conn H F (Sum.inl (G.src g)) (Sum.inl (G.dst g))) ↔
        pathPart F ≠ Finset.univ ∧ ¬ Conn G (oldPart F) (G.src g) (G.dst g) := by
    have hsplit := hdecomp F hF
    by_cases hfull : pathPart F = Finset.univ
    · have hsub : (oldPart F).image Sum.inl ∪ Finset.univ.image Sum.inr ⊆ F := by
        have heq : (oldPart F).image Sum.inl ∪ Finset.univ.image Sum.inr = F := by
          calc
            _ = (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr := by rw [hfull]
            _ = F := hsplit
        rw [heq]
      have hc := conn_mono H hsub (conn_full_replacement G g (oldPart F))
      simp [hfull, hc]
    · have hc : Conn H F (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ↔
          Conn G (oldPart F) (G.src g) (G.dst g) := by
        calc
          Conn H F (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ↔
              Conn H ((oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr)
                (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by rw [hsplit]
          _ ↔ Conn G (oldPart F) (G.src g) (G.dst g) :=
            conn_proper_replacement_iff G g (oldPart F) hfull
      simp [hfull, not_congr hc]
  have hmass :
      massOn H (PathNetwork.replacementWeights w t) L
        (fun F => ¬ Conn H F (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ∧ P (oldPart F)) =
      massOn H (PathNetwork.replacementWeights w t) L
        (fun F => pathPart F ≠ Finset.univ ∧
          ¬ Conn G (oldPart F) (G.src g) (G.dst g) ∧ P (oldPart F)) := by
    unfold massOn
    apply Finset.sum_congr rfl
    intro F hF
    simp only [hevent F (Finset.mem_powerset.mp hF), and_left_comm, and_comm]
  rw [hmass]
  simpa [and_assoc, and_left_comm, and_comm] using
    (massOn_replacement_proper_path G w g t
      (fun A => ¬ Conn G A (G.src g) (G.dst g) ∧ P A))

/-- Restricting a mass to labels that contain every configuration in its event. -/
private theorem mass_eq_massOn_of_supported {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (L : Finset E) (P : Finset E → Prop)
    (hP : ∀ F, P F → F ⊆ L) :
    mass G w P = massOn G w L P := by
  classical
  unfold mass massOn
  rw [Finset.sum_filter]
  rw [← Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ L))
    (f := fun F => if IsForest G F ∧ P F then ∏ e ∈ F, w e else 0)]
  intro F hF hnot
  have hnotL : ¬ F ⊆ L := by simpa only [Finset.mem_powerset] using hnot
  have hnotP : ¬ P F := fun h => hnotL (hP F h)
  simp [hnotP]

/-- Events agreeing on the available labels have equal restricted mass. -/
private theorem massOn_congr_of_subset {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (L : Finset E) {P Q : Finset E → Prop}
    (hPQ : ∀ F, F ⊆ L → (P F ↔ Q F)) :
    massOn G w L P = massOn G w L Q := by
  classical
  unfold massOn
  apply Finset.sum_congr rfl
  intro F hF
  simp only [Finset.mem_powerset] at hF
  rw [hPQ F hF]

/-- The replacement labels omit precisely the old replaced label. -/
private theorem replacement_subset_of_avoids_old {E : Type} [Fintype E] (g : E)
    {F : Finset (E ⊕ Fin (1 + 1))} (h : Sum.inl g ∉ F) :
    F ⊆ oldLabels g ∪ freshPathLabels (1 + 1) := by
  intro x hx
  have hxInsert : x ∈ insert (Sum.inl g) (oldLabels g ∪ freshPathLabels (1 + 1)) := by
    rw [replacement_labels_insert]
    simp
  rcases Finset.mem_insert.mp hxInsert with hEq | hxL
  · exact (h (hEq ▸ hx)).elim
  · exact hxL

/-- Split a replacement mass into the full and proper fresh-path sectors. -/
private theorem massOn_replacement_split_path {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (t : ℝ) (P : Finset E → Prop) :
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => P (oldPart F)) =
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => pathPart F = Finset.univ ∧ P (oldPart F)) +
    massOn (PathNetwork.replacementNetwork G g 1)
      (PathNetwork.replacementWeights w t) (oldLabels g ∪ freshPathLabels (1 + 1))
      (fun F => P (oldPart F) ∧ pathPart F ≠ Finset.univ) := by
  classical
  unfold massOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F hF
  by_cases hfull : pathPart F = Finset.univ <;> simp [hfull, and_comm]

/-- A restricted mass vanishes when its event is impossible on the labels. -/
private theorem massOn_eq_zero_of_never {V E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (L : Finset E) (P : Finset E → Prop)
    (hP : ∀ F, F ⊆ L → ¬ P F) : massOn G w L P = 0 := by
  classical
  unfold massOn
  apply Finset.sum_eq_zero
  intro F hF
  have hsub : F ⊆ L := Finset.mem_powerset.mp hF
  simp [hP F hsub]

end LargeFugacity.SharpOdd

end
