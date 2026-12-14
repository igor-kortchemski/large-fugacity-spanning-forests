module

public import LargeFugacity.Roadmap
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four sector ratio

This module formalizes the four coefficients in section 6 of the manuscript.
The marked weights are set to one in every sector.  Thus, for distinct marks,
the coefficients restore the arbitrary marked weights through
`two_label_weight_coefficients`.
-/

@[expose] public section
noncomputable section
namespace LargeFugacity.RatioSectors

open ForestCorrelations Filter
open scoped Classical

/-- The two marked labels have different unordered endpoint pairs. -/
def NonParallel {V E : Type} (G : Network V E) (e f : E) : Prop :=
  ¬ Link G f (G.src e) (G.dst e)

/-- The positive weights with both marked weights stripped, that is, set to one. -/
def strippedWeights {E : Type} (w : E → ℝ) (e f : E) : E → ℝ :=
  Function.update (Function.update w e 1) f 1

/-- Mass of forests containing neither mark. -/
def sectorA {V E : Type} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ :=
  mass G (strippedWeights w e f) (fun F => e ∉ F ∧ f ∉ F)

/-- Mass of forests containing `e` but not `f`. -/
def sectorB {V E : Type} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ :=
  mass G (strippedWeights w e f) (fun F => e ∈ F ∧ f ∉ F)

/-- Mass of forests containing `f` but not `e`. -/
def sectorC {V E : Type} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ :=
  mass G (strippedWeights w e f) (fun F => e ∉ F ∧ f ∈ F)

/-- Mass of forests containing both marks. -/
def sectorD {V E : Type} [Fintype E] (G : Network V E) (w : E → ℝ) (e f : E) : ℝ :=
  mass G (strippedWeights w e f) (fun F => e ∈ F ∧ f ∈ F)

/-- The scalar ratio `B*C/(A*D)` associated with four sector masses. -/
def ratio (A B C D : ℝ) : ℝ := B * C / (A * D)

/-- The sector ratio `Q` from section 6 of the manuscript. -/
def sectorRatio {V E : Type} [Fintype E] (G : Network V E) (w : E → ℝ)
    (e f : E) : ℝ :=
  ratio (sectorA G w e f) (sectorB G w e f) (sectorC G w e f) (sectorD G w e f)

@[simp] theorem strippedWeights_pos {E : Type} {w : E → ℝ} (hw : ∀ g, 0 < w g)
    (e f : E) : ∀ g, 0 < strippedWeights w e f g := by
  intro g
  simp only [strippedWeights, Function.update_apply]
  split_ifs <;> simp [hw]

/-- The empty forest makes the neither-mark sector strictly positive. -/
theorem sectorA_pos {V E : Type} [Fintype E] (G : Network V E) {w : E → ℝ}
    (hw : ∀ g, 0 < w g) (e f : E) : 0 < sectorA G w e f := by
  apply (mass_pos_iff G _ (fun g => (strippedWeights_pos hw e f g).le) _).mpr
  exact ⟨∅, isForest_empty G, by simp, by simp⟩

/-- For distinct, nonparallel marks, the forest consisting of both marks
witnesses strict positivity of the both-mark sector. -/
theorem sectorD_pos {V E : Type} [Fintype E] (G : Network V E) {w : E → ℝ}
    (hw : ∀ g, 0 < w g) {e f : E} (hef : e ≠ f) (hp : NonParallel G e f) :
    0 < sectorD G w e f := by
  apply (mass_pos_iff G _ (fun g => (strippedWeights_pos hw e f g).le) _).mpr
  refine ⟨{e, f}, ?_, by simp [hef], fun g _ => strippedWeights_pos hw e f g⟩
  rw [show ({e, f} : Finset E) = insert e {f} by rfl,
    isForest_insert_iff G (by simp [hef])]
  constructor
  · rw [show ({f} : Finset E) = insert f ∅ by rfl,
      isForest_insert_iff G (Finset.notMem_empty f)]
    exact ⟨isForest_empty G, fun h => G.loopless f ((conn_empty_iff G _ _).mp h)⟩
  · intro h
    rw [show ({f} : Finset E) = insert f ∅ by rfl, conn_insert] at h
    rcases h with h | ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact G.loopless e ((conn_empty_iff G _ _).mp h)
    · exact hp (Or.inl ⟨((conn_empty_iff G _ _).mp hs).symm, (conn_empty_iff G _ _).mp hd⟩)
    · exact hp (Or.inr ⟨(conn_empty_iff G _ _).mp hd, ((conn_empty_iff G _ _).mp hs).symm⟩)

/-- Positive stripped sectors have positive neither-mark and both-mark masses. -/
theorem sectorA_sectorD_pos {V E : Type} [Fintype E] (G : Network V E) {w : E → ℝ}
    (hw : ∀ g, 0 < w g) {e f : E} (hef : e ≠ f) (hp : NonParallel G e f) :
    0 < sectorA G w e f ∧ 0 < sectorD G w e f :=
  ⟨sectorA_pos G hw e f, sectorD_pos G hw hef hp⟩

/-- A common nonzero factor cancels from a scalar sector ratio. -/
theorem ratio_rescale (t A B C D : ℝ) (ht : t ≠ 0) :
    ratio (t * A) (t * B) (t * C) (t * D) = ratio A B C D := by
  unfold ratio
  field_simp

/-- In particular, a common strictly positive rescaling leaves `Q` unchanged. -/
theorem ratio_rescale_pos (t A B C D : ℝ) (ht : 0 < t) :
    ratio (t * A) (t * B) (t * C) (t * D) = ratio A B C D :=
  ratio_rescale t A B C D ht.ne'

/-- A common rescaling of the four actual sector masses leaves `Q` unchanged. -/
theorem sectorRatio_rescale_pos {V E : Type} [Fintype E] (G : Network V E)
    (w : E → ℝ) (e f : E) (t : ℝ) (ht : 0 < t) :
    ratio (t * sectorA G w e f) (t * sectorB G w e f)
      (t * sectorC G w e f) (t * sectorD G w e f) = sectorRatio G w e f := by
  exact ratio_rescale_pos t _ _ _ _ ht

/-- The exact covariance formula in terms of the four stripped masses. -/
theorem cov_eq_sector_formula {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) {e f : E} (hef : e ≠ f) :
    cov G w e f = -(w e * w f) *
      (sectorB G w e f * sectorC G w e f - sectorA G w e f * sectorD G w e f) /
        mass G w (fun _ => True) ^ 2 := by
  simpa only [sectorA, sectorB, sectorC, sectorD, strippedWeights] using
    cov_eq_rayleigh G w (fun g => (hw g).le) hef

private theorem cov_factor_pos {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) (e f : E) :
    0 < (w e * w f) / mass G w (fun _ => True) ^ 2 := by
  exact div_pos (mul_pos (hw e) (hw f))
    (sq_pos_of_pos (total_mass_pos G w (fun g => (hw g).le)))

private theorem cov_eq_neg_factor_mul {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) {e f : E} (hef : e ≠ f) :
    cov G w e f = -(((w e * w f) / mass G w (fun _ => True) ^ 2) *
      (sectorB G w e f * sectorC G w e f - sectorA G w e f * sectorD G w e f)) := by
  rw [cov_eq_sector_formula G hw hef]
  ring

/-- On positive weights, nonpositive covariance is exactly `1 ≤ Q`. -/
theorem cov_nonpos_iff_one_le_sectorRatio {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) {e f : E}
    (hef : e ≠ f) (hp : NonParallel G e f) :
    cov G w e f ≤ 0 ↔ 1 ≤ sectorRatio G w e f := by
  obtain ⟨hA, hD⟩ := sectorA_sectorD_pos G hw hef hp
  rw [cov_eq_neg_factor_mul G hw hef, neg_nonpos,
    mul_nonneg_iff_of_pos_left (cov_factor_pos G hw e f), sub_nonneg,
    sectorRatio, ratio, one_le_div (mul_pos hA hD)]

/-- On positive weights, strictly negative covariance is exactly `1 < Q`. -/
theorem cov_neg_iff_one_lt_sectorRatio {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) {e f : E}
    (hef : e ≠ f) (hp : NonParallel G e f) :
    cov G w e f < 0 ↔ 1 < sectorRatio G w e f := by
  obtain ⟨hA, hD⟩ := sectorA_sectorD_pos G hw hef hp
  rw [cov_eq_neg_factor_mul G hw hef, neg_lt_zero,
    mul_pos_iff_of_pos_left (cov_factor_pos G hw e f), sub_pos,
    sectorRatio, ratio, one_lt_div (mul_pos hA hD)]

/-- On positive weights, zero covariance is exactly `Q = 1`. -/
theorem cov_eq_zero_iff_sectorRatio_eq_one {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {w : E → ℝ} (hw : ∀ g, 0 < w g) {e f : E}
    (hef : e ≠ f) (hp : NonParallel G e f) :
    cov G w e f = 0 ↔ sectorRatio G w e f = 1 := by
  obtain ⟨hA, hD⟩ := sectorA_sectorD_pos G hw hef hp
  rw [cov_eq_neg_factor_mul G hw hef, neg_eq_zero, mul_eq_zero]
  have hfactor : (w e * w f) / mass G w (fun _ => True) ^ 2 ≠ 0 :=
    (cov_factor_pos G hw e f).ne'
  simp only [hfactor, false_or, sub_eq_zero, sectorRatio, ratio]
  exact (div_eq_one_iff_eq (mul_pos hA hD).ne').symm

/-- If four masses have a common normalization converging to limits with
positive `A` and `D`, their scalar ratios converge to the limiting ratio.
The normalizer is allowed to vanish at finitely many (or otherwise early)
indices, since only eventual algebraic identities are needed. -/
theorem tendsto_ratio_of_normalized {ι : Type*} {l : Filter ι}
    {a b c d z : ι → ℝ} {A B C D : ℝ}
    (ha : Tendsto (fun n => a n / z n) l (nhds A))
    (hb : Tendsto (fun n => b n / z n) l (nhds B))
    (hc : Tendsto (fun n => c n / z n) l (nhds C))
    (hd : Tendsto (fun n => d n / z n) l (nhds D))
    (hA : 0 < A) (hD : 0 < D) :
    Tendsto (fun n => ratio (a n) (b n) (c n) (d n)) l (nhds (ratio A B C D)) := by
  have hden : A * D ≠ 0 := (mul_pos hA hD).ne'
  have hnorm : Tendsto (fun n => ratio (a n / z n) (b n / z n)
      (c n / z n) (d n / z n)) l (nhds (ratio A B C D)) := by
    exact (hb.mul hc).div (ha.mul hd) hden
  apply hnorm.congr'
  filter_upwards [ha.eventually (Ioi_mem_nhds hA), hd.eventually (Ioi_mem_nhds hD)] with n han hdn
  have hz : z n ≠ 0 := by
    intro hz
    simp [hz] at han
  have ha0 : a n ≠ 0 := by
    intro ha0
    simp [ha0] at han
  have hd0 : d n ≠ 0 := by
    intro hd0
    simp [hd0] at hdn
  unfold ratio
  field_simp

end LargeFugacity.RatioSectors
