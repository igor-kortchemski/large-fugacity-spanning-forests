module

public import LargeFugacity.MainTheorems
public import LargeFugacity.ThresholdSectors
import Mathlib.Tactic

/-!
# Corollary 5.4 on the block of the two marked labels

The product in the threshold is taken over the unmarked labels *of the block*.
The first positive response grade is obtained from the same singleton response
used by `MainTheorems.orderBound`; no grade or sign hypothesis is added to the
manuscript's statement.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.ThresholdBlock

open ForestCorrelations
open LargeFugacity LargeFugacity.ForestReflection

variable {V E : Type}

/-- A block path avoiding a vertex gives a path through positive labels in
the corresponding vertex-deleted block network. -/
private theorem reach_of_blockPath [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i) {e : E}
    {y a b : BlockSubnetwork.BlockVertex G e}
    (p : Circuit.LabelledPath G (BlockFactorization.blockEdges G e) a.1 b.1)
    (hpy : y.1 ∉ p.walk.support) :
    Reach (BlockSubnetwork.blockNetwork G e) (BlockSubnetwork.blockWeight G e w)
      ({y} : Finset (BlockSubnetwork.BlockVertex G e)) a b := by
  classical
  rw [reach_iff_conn_positiveLabels]
  have ha' : a.1 ≠ y.1 := by
    intro h
    apply hpy
    rw [← h]
    exact Circuit.LabelledWalk.start_mem_support p.walk
  have hb' : b.1 ≠ y.1 := by
    intro h
    apply hpy
    rw [← h]
    exact Circuit.LabelledWalk.end_mem_support p.walk
  refine ⟨by simpa only [Finset.mem_singleton, Subtype.ext_iff] using ha',
    by simpa only [Finset.mem_singleton, Subtype.ext_iff] using hb', ?_⟩
  apply (BlockSubnetwork.conn_map_iff G e _ a b).mp
  apply conn_mono G _ p.walk.toConn
  intro g hg
  have hgB : g ∈ BlockFactorization.blockEdges G e :=
    p.labels_subset g (List.mem_toFinset.mp hg)
  obtain ⟨hgs, hgd⟩ :=
    Circuit.LabelledWalk.mem_support_of_mem_edges (List.mem_toFinset.mp hg)
  have hgs' : G.src g ≠ y.1 := fun h => hpy (h ▸ hgs)
  have hgd' : G.dst g ≠ y.1 := fun h => hpy (h ▸ hgd)
  let gB : BlockSubnetwork.BlockLabel G e := ⟨g, hgB⟩
  have hgpos : gB ∈ positiveLabels (BlockSubnetwork.blockNetwork G e)
      (BlockSubnetwork.blockWeight G e w)
      ({y} : Finset (BlockSubnetwork.BlockVertex G e)) := by
    simp only [positiveLabels, Finset.mem_filter, Finset.mem_univ, true_and,
      BlockSubnetwork.blockWeight, BlockSubnetwork.blockNetwork_src,
      BlockSubnetwork.blockNetwork_dst, Finset.mem_singleton, Subtype.ext_iff]
    exact ⟨hw g, hgs', hgd'⟩
  exact Finset.mem_map.mpr ⟨gB, hgpos, rfl⟩

private theorem blockDeleteVertex [Fintype E]
    (G : Network V E) {e : E} (a : BlockSubnetwork.BlockVertex G e) :
    BlockDelete.BlockVertex G e a.1 := by
  obtain ⟨g, hg, ha⟩ := a.2
  exact ⟨g, hg, ha.imp Eq.symm Eq.symm⟩

/-- **Corollary 5.4 (`cor:threshold`).** Strict negative covariance above the
threshold computed entirely inside the common block.  The existential supplies
the actual first nonzero Rayleigh grade of the block and its coefficient
`H_m`; the displayed product is over the block's labels other than the two
marks. -/
theorem threshold [Fintype V] [Fintype E]
    (G : Network V E) (_hG : ∀ x y, Conn G Finset.univ x y)
    (w : E → ℝ) (hw : ∀ g, 0 < w g) {e f : E}
    (hef : e ≠ f) (hf : Blocks.SameBlock G e f) :
    let he : Blocks.SameBlock G e e := Blocks.sameBlock_refl G e
    let B := BlockSubnetwork.blockNetwork G e
    let wB := BlockSubnetwork.blockWeight G e w
    let eB := BlockSubnetwork.liftLabel G he
    let fB := BlockSubnetwork.liftLabel G hf
    ∃ m : ℕ,
      (∀ d < m, (rayleighNumerator B wB eB fB).coeff d = 0) ∧
      0 < (rayleighNumerator B wB eB fB).coeff m ∧
      ∀ {t : ℝ},
        max 1 (ThresholdSectors.unmarkedWeightProduct wB eB fB ^ 2 /
          (4 * (rayleighNumerator B wB eB fB).coeff m)) < t →
        cov G (fun g => t * w g) e f < 0 := by
  classical
  dsimp only
  let he : Blocks.SameBlock G e e := Blocks.sameBlock_refl G e
  let B := BlockSubnetwork.blockNetwork G e
  let wB := BlockSubnetwork.blockWeight G e w
  let eB := BlockSubnetwork.liftLabel G he
  let fB := BlockSubnetwork.liftLabel G hf
  let _ : Nonempty (BlockSubnetwork.BlockVertex G e) :=
    ⟨⟨G.src e, ⟨e, (BlockFactorization.mem_blockEdges G).mpr he, Or.inl rfl⟩⟩⟩
  have hconnB : ∀ x y, Conn B Finset.univ x y :=
    fun _ _ => BlockSubnetwork.connected G e _ _
  have hwB : ∀ i, 0 < wB i := fun i => hw i.1
  have hefB : eB ≠ fB := fun h => hef (congrArg Subtype.val h)
  have hnonsingle : ∃ g : E, g ∈ BlockFactorization.blockEdges G e ∧ g ≠ e :=
    ⟨f, (BlockFactorization.mem_blockEdges G).mpr hf, Ne.symm hef⟩
  have hdelB : ∀ y a b : BlockSubnetwork.BlockVertex G e,
      a ≠ y → b ≠ y → Reach B wB {y} a b := by
    intro y a b hay hby
    obtain ⟨p, hpy⟩ := BlockDelete.exists_blockPath_avoiding G hnonsingle
      (blockDeleteVertex G a) (blockDeleteVertex G b)
      (fun h => hay (Subtype.ext h)) (fun h => hby (Subtype.ext h))
    exact reach_of_blockPath G w hw p hpy
  obtain ⟨p⟩ := (Circuit.conn_iff_exists_labelledPath B).mp
    (hconnB (B.src eB) (B.src fB))
  obtain ⟨m, _hm, hC, hzero, hv⟩ := FirstVoltage.first_positive_of_walk
    B wB eB fB hconnB hwB hdelB (Or.inl rfl) (Or.inl rfl) p.walk
  have hT := ForestGrade.coeff_zero_normalizedForestPolynomial_pos B wB hwB hconnB
  have hresponse := LargeFugacity.singletonResponse B wB eB fB hconnB hwB hefB m hv
  have hdiv := Polynomial.X_pow_dvd_iff.mp hresponse
  have hgrade : ∀ d < m, (rayleighNumerator B wB eB fB).coeff d = 0 := by
    intro d hdm
    have h := hdiv d (Nat.lt_succ_of_lt hdm)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    simpa [Nat.ne_of_lt hdm, (Nat.ne_of_lt hdm).symm] using h
  have hlead := hdiv m (Nat.lt_succ_self m)
  have hHm : 0 < (rayleighNumerator B wB eB fB).coeff m := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hlead
    simp only [ite_true, mul_one, sub_eq_zero] at hlead
    rw [hlead]
    exact mul_pos (sq_pos_of_pos hT) hC
  refine ⟨m, hgrade, hHm, ?_⟩
  intro t ht
  have hneg := ThresholdSectors.scaledCov_neg_of_threshold_of_first_grade
    B hconnB wB hwB hefB hgrade hHm ht
  change cov B (fun g => t * wB g) eB fB < 0 at hneg
  have ht0 : 0 ≤ t :=
    (zero_lt_one.trans ((le_max_left 1
      (ThresholdSectors.unmarkedWeightProduct wB eB fB ^ 2 /
        (4 * (rayleighNumerator B wB eB fB).coeff m))).trans_lt ht)).le
  rw [BlockSubnetwork.cov_eq_block_network G e (fun g => t * w g)
    (fun g => mul_nonneg ht0 (hw g).le) hf]
  exact hneg

end LargeFugacity.ThresholdBlock

end
