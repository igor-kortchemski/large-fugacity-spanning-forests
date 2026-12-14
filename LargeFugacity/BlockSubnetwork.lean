module

public import LargeFugacity.BlockFactorization
public import ForestCorrelations.Kernel.Choices.Embedding
import Mathlib.Tactic

/-!
# The network carried by one block

Only vertices incident with a label of the block occur in its vertex type.
Thus the construction adds no isolated exterior vertices, and its full
pinned Laplacian is indexed by precisely the block vertices.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.BlockSubnetwork

open ForestCorrelations Blocks BlockArcs BlockEquivalence BlockFactorization

variable {V E : Type} [Fintype E] (G : Network V E)

/-- The vertices incident with at least one label of the block of `e`. -/
abbrev BlockVertex (e : E) : Type _ :=
  {x : V // ∃ g ∈ blockEdges G e, Incident G g x}

/-- The labels of the block of `e`, as a subtype rather than a restricted
available set on the original label type. -/
abbrev BlockLabel (e : E) : Type _ :=
  {g : E // g ∈ blockEdges G e}

/-- The induced network on the incident vertices and labels of a block. -/
def blockNetwork (e : E) : Network (BlockVertex G e) (BlockLabel G e) where
  src g := ⟨G.src g.1, ⟨g.1, g.2, Or.inl rfl⟩⟩
  dst g := ⟨G.dst g.1, ⟨g.1, g.2, Or.inr rfl⟩⟩
  loopless g h := G.loopless g.1 (congrArg Subtype.val h)

/-- The canonical incidence-preserving embedding of a block into `G`. -/
def blockEmbedding (e : E) : NetworkEmbedding (blockNetwork G e) G where
  vertex := Function.Embedding.subtype _
  label := Function.Embedding.subtype _
  source _ := rfl
  target _ := rfl

/-- Weights restricted to the labels of the block. -/
def blockWeight (e : E) (w : E → ℝ) : BlockLabel G e → ℝ := fun g => w g.1

/-- Lift a mark known to belong to the block of `e`. -/
def liftLabel {e f : E} (h : SameBlock G e f) : BlockLabel G e :=
  ⟨f, (mem_blockEdges G).mpr h⟩

@[simp] theorem liftLabel_val {e f : E} (h : SameBlock G e f) :
    (liftLabel G h).1 = f := rfl

@[simp] theorem blockNetwork_src (e : E) (g : BlockLabel G e) :
    ((blockNetwork G e).src g).1 = G.src g.1 := rfl

@[simp] theorem blockNetwork_dst (e : E) (g : BlockLabel G e) :
    ((blockNetwork G e).dst g).1 = G.dst g.1 := rfl

/-- The embedded full label type is exactly `blockEdges`. -/
@[simp] theorem map_blockLabels_univ (e : E) :
    (Finset.univ : Finset (BlockLabel G e)).map (blockEmbedding G e).label =
      blockEdges G e := by
  change Finset.univ.map (Function.Embedding.subtype _) = blockEdges G e
  rw [Finset.univ_map_subtype]
  simp [blockEdges]

/-- Cardinality of the label type of a block. -/
@[simp] theorem card_blockLabels (e : E) :
    Fintype.card (BlockLabel G e) = (blockEdges G e).card := by
  exact Fintype.card_coe (blockEdges G e)

omit [Fintype E] in
private theorem sameBlock_iff_eq_or_commonCycle {e g : E} :
    SameBlock G e g ↔ g = e ∨ CommonCycle G e g := by
  constructor
  · intro h
    by_cases hge : g = e
    · exact Or.inl hge
    · exact Or.inr (commonCycle_of_sameBlock (Ne.symm hge) h)
  · rintro (rfl | h)
    · exact sameBlock_refl G _
    · exact sameBlock_of_commonCycle h

/-- The number of incident block vertices agrees with the roadmap's
`blockOrder`. -/
@[simp] theorem card_blockVertices [Fintype V] (e : E) :
    Fintype.card (BlockVertex G e) = blockOrder G e := by
  rw [Fintype.card_subtype, blockOrder]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply exists_congr
  intro g
  rw [mem_blockEdges, sameBlock_iff_eq_or_commonCycle]

/-- Connectivity transport for every subset of block labels. -/
theorem conn_map_iff (e : E) (S : Finset (BlockLabel G e))
    (x y : BlockVertex G e) :
    Conn G (S.map (blockEmbedding G e).label) x.1 y.1 ↔
      Conn (blockNetwork G e) S x y :=
  (blockEmbedding G e).conn_map_iff S x y

/-- Forest transport for every subset of block labels. -/
theorem isForest_map_iff (e : E) (S : Finset (BlockLabel G e)) :
    IsForest G (S.map (blockEmbedding G e).label) ↔
      IsForest (blockNetwork G e) S :=
  (blockEmbedding G e).isForest_map_iff S

omit [Fintype E] in
private theorem conn_on_cycle {S : Finset E} (c : Circuit.SimpleCycle G S)
    {x y : V} (hx : x ∈ c.path.walk.support) (hy : y ∈ c.path.walk.support)
    {g : E} (hg : g ∈ c.labelFinset) : Conn G c.labelFinset x y := by
  by_cases hxy : x = y
  · subst y
    exact conn_refl G _ _
  · obtain ⟨q, _⟩ := exists_arc_on_cycle c hx hy hxy hg
    apply conn_mono G (fun k hk => q.labels_subset k ?_) q.walk.toConn
    simpa [Circuit.LabelledPath.labelFinset, Circuit.LabelledWalk.labelFinset] using hk

private theorem conn_to_src (e : E) (x : BlockVertex G e) :
    Conn G (blockEdges G e) x.1 (G.src e) := by
  obtain ⟨g, hg, hx⟩ := x.2
  rcases (mem_blockEdges G).mp hg with rfl | ⟨S, c, he, hgc⟩
  · rcases hx with hx | hx
    · rw [← hx]
      exact conn_refl G _ _
    · rw [← hx]
      exact Relation.EqvGen.rel _ _ ⟨e, (mem_blockEdges G).mpr (sameBlock_refl G e),
        Or.inr ⟨rfl, rfl⟩⟩
  · have hxs : x.1 ∈ c.path.walk.support := by
      obtain ⟨hs, hd⟩ := endpoints_mem_support_of_mem_cycle c hgc
      rcases hx with hx | hx
      · rw [← hx]
        exact hs
      · rw [← hx]
        exact hd
    have hes : G.src e ∈ c.path.walk.support :=
      (endpoints_mem_support_of_mem_cycle c he).1
    apply conn_mono G _ (conn_on_cycle G c hxs hes hgc)
    intro k hk
    exact (mem_blockEdges G).mpr (Or.inr ⟨S, c, he, hk⟩)

/-- The actual incident-vertex block network is connected on all its labels. -/
theorem connected (e : E) (x y : BlockVertex G e) :
    Conn (blockNetwork G e) Finset.univ x y := by
  have hxy : Conn G (blockEdges G e) x.1 y.1 :=
    conn_trans G (conn_to_src G e x) (conn_symm G (conn_to_src G e y))
  apply (conn_map_iff G e Finset.univ x y).mp
  simpa only [map_blockLabels_univ] using hxy

def restrictLabels (e : E) (F : Finset E) : Finset (BlockLabel G e) :=
  F.subtype (fun g => g ∈ blockEdges G e)

@[simp] private theorem map_restrictLabels (e : E) {F : Finset E}
    (hF : F ⊆ blockEdges G e) :
    (restrictLabels G e F).map (blockEmbedding G e).label = F := by
  exact Finset.subtype_map_of_mem hF

@[simp] private theorem restrictLabels_map (e : E) (S : Finset (BlockLabel G e)) :
    restrictLabels G e (S.map (blockEmbedding G e).label) = S := by
  ext g
  simp [restrictLabels, blockEmbedding]

/-- The unnormalized finite forest law on the actual block network is exactly
`massOn` on its labels in the original network. -/
theorem mass_eq_massOn (e : E) (w : E → ℝ) (A : Finset (BlockLabel G e) → Prop) :
    mass (blockNetwork G e) (blockWeight G e w) A =
      massOn G w (blockEdges G e) (fun F => A (restrictLabels G e F)) := by
  classical
  unfold mass massOn
  rw [← Finset.sum_filter]
  apply Finset.sum_bij'
    (fun F _ => F.map (blockEmbedding G e).label)
    (fun F _ => restrictLabels G e F)
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    refine ⟨Finset.mem_powerset.mpr ?_, (isForest_map_iff G e F).mpr hF.2.1, ?_⟩
    · intro g hg
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hg
      exact i.2
    · change A (restrictLabels G e (F.map (blockEmbedding G e).label))
      rw [restrictLabels_map]
      exact hF.2.2
  · intro F hF
    rw [Finset.mem_filter] at hF ⊢
    have hsub := Finset.mem_powerset.mp hF.1
    refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    constructor
    · apply (isForest_map_iff G e (restrictLabels G e F)).mp
      rw [map_restrictLabels G e hsub]
      exact hF.2.1
    · exact hF.2.2
  · intro F _
    exact restrictLabels_map G e F
  · intro F hF
    exact map_restrictLabels G e (Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1)
  · intro F _
    simp [blockWeight, blockEmbedding]

/-- Normalized finite forest law on the block network. -/
theorem prob_eq_probOn (e : E) (w : E → ℝ) (A : Finset (BlockLabel G e) → Prop) :
    prob (blockNetwork G e) (blockWeight G e w) A =
      ForestFactor.probOn G w (blockEdges G e) (fun F => A (restrictLabels G e F)) := by
  unfold prob ForestFactor.probOn
  rw [mass_eq_massOn, mass_eq_massOn]

/-- Covariance of two lifted marks agrees with the block-restricted
covariance of the original graph. -/
theorem cov_eq_covOn (e : E) (w : E → ℝ) {f g : E}
    (hf : SameBlock G e f) (hg : SameBlock G e g) :
    cov (blockNetwork G e) (blockWeight G e w) (liftLabel G hf) (liftLabel G hg) =
      ForestFactor.covOn G w (blockEdges G e) f g := by
  unfold LargeFugacity.cov ForestFactor.covOn
  rw [prob_eq_probOn, prob_eq_probOn, prob_eq_probOn]
  simp [restrictLabels, liftLabel]

/-- Same-block covariance in `G` is covariance on its actual block network. -/
theorem cov_eq_block_network (e : E) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) {g : E}
    (hg : SameBlock G e g) :
    cov G w e g = cov (blockNetwork G e) (blockWeight G e w)
      (liftLabel G (sameBlock_refl G e)) (liftLabel G hg) := by
  rw [BlockFactorization.cov_eq_blockCov G w hw hg]
  exact (cov_eq_covOn G e w (sameBlock_refl G e) hg).symm

end LargeFugacity.BlockSubnetwork
