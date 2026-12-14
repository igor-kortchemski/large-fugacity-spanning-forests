module

public import LargeFugacity.ExteriorMass
public import LargeFugacity.CompletionMass
public import LargeFugacity.RatioSectors
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The completion estimate in Lemma 6.3

The geometric input is a finite family of exterior copies.  Each copy has a
list of pairwise-disjoint two-edge cuts, and every exterior forest joining two
distinct core vertices meets all the cuts of at least one copy.  No property
of the construction of these cuts is needed for the estimate.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.CompletionEstimate

open ForestCorrelations Filter
open LargeFugacity.CompletionMass
open LargeFugacity.RatioSectors

universe u v w
variable {V : Type u} {E : Type v}

/-- The union-bound error for `b` exterior copies with `h` cut levels. -/
def completionEpsilon (lam : ℝ) (b h : ℕ) : ℝ :=
  b * (1 - (1 + lam)⁻¹ ^ 2) ^ h

private theorem massOn_congr (G : Network V E) (weight : E → ℝ) (R : Finset E)
    {A B : Finset E → Prop}
    (h : ∀ F, IsForest G F → (A F ↔ B F)) :
    massOn G weight R A = massOn G weight R B := by
  unfold massOn
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · simp [hF, h F hF]
  · simp [hF]

private theorem massOn_mono (G : Network V E) (weight : E → ℝ)
    (hweight : ∀ e, 0 ≤ weight e) (R : Finset E) {A B : Finset E → Prop}
    (h : ∀ F, F ⊆ R → IsForest G F → A F → B F) :
    massOn G weight R A ≤ massOn G weight R B := by
  unfold massOn
  apply Finset.sum_le_sum
  intro F hFR
  have hFR' : F ⊆ R := Finset.mem_powerset.mp hFR
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · by_cases hB : B F
      · simp [hF, hA, hB]
      · exact (hB (h F hFR' hF hA)).elim
    · by_cases hB : B F
      · simp only [hF, hA, hB, and_self, ↓reduceIte]
        exact Finset.prod_nonneg fun e _ => hweight e
      · simp [hF, hA, hB]
  · simp [hF]

private theorem massOn_nonneg (G : Network V E) (weight : E → ℝ)
    (hweight : ∀ e, 0 ≤ weight e) (R : Finset E) (A : Finset E → Prop) :
    0 ≤ massOn G weight R A := by
  unfold massOn
  apply Finset.sum_nonneg
  intro F _
  split_ifs
  · exact Finset.prod_nonneg fun e _ => hweight e
  · exact le_rfl

private theorem massOn_or_le (G : Network V E) (weight : E → ℝ)
    (hweight : ∀ e, 0 ≤ weight e) (R : Finset E) (A B : Finset E → Prop) :
    massOn G weight R (fun F => A F ∨ B F) ≤
      massOn G weight R A + massOn G weight R B := by
  unfold massOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · by_cases hB : B F
      · simp only [hF, hA, hB, or_true, and_self, ↓reduceIte]
        exact le_add_of_nonneg_right (Finset.prod_nonneg fun e _ => hweight e)
      · simp [hF, hA, hB]
    · by_cases hB : B F
      · simp [hF, hA, hB]
      · simp [hF, hA, hB]
  · simp [hF]

private theorem massOn_exists_finset_le {ι : Type w} (G : Network V E)
    (weight : E → ℝ) (hweight : ∀ e, 0 ≤ weight e) (R : Finset E)
    (s : Finset ι) (A : ι → Finset E → Prop) :
    massOn G weight R (fun F => ∃ i ∈ s, A i F) ≤
      ∑ i ∈ s, massOn G weight R (A i) := by
  induction s using Finset.induction_on with
  | empty => simp [massOn]
  | @insert i s hi ih =>
      calc
        massOn G weight R (fun F => ∃ j ∈ insert i s, A j F) =
            massOn G weight R (fun F => A i F ∨ ∃ j ∈ s, A j F) := by
          apply massOn_congr
          intro F _
          simp only [Finset.mem_insert]
          constructor
          · rintro ⟨j, hj, hAj⟩
            rcases hj with rfl | hj
            · exact Or.inl hAj
            · exact Or.inr ⟨j, hj, hAj⟩
          · rintro (hiF | ⟨j, hj, hAj⟩)
            · exact ⟨i, Or.inl rfl, hiF⟩
            · exact ⟨j, Or.inr hj, hAj⟩
        _ ≤ massOn G weight R (A i) +
            massOn G weight R (fun F => ∃ j ∈ s, A j F) :=
          massOn_or_le G weight hweight R _ _
        _ ≤ massOn G weight R (A i) + ∑ j ∈ s, massOn G weight R (A j) :=
          add_le_add (le_refl _) ih
        _ = ∑ j ∈ insert i s, massOn G weight R (A j) := by
          rw [Finset.sum_insert hi]


private theorem massOn_eq_mass_subset [Fintype E] (G : Network V E)
    (weight : E → ℝ) (R : Finset E) (A : Finset E → Prop) :
    massOn G weight R A = mass G weight (fun F => F ⊆ R ∧ A F) := by
  rw [← massOn_univ]
  unfold massOn
  dsimp only
  calc
    (∑ F ∈ R.powerset, if IsForest G F ∧ A F then ∏ e ∈ F, weight e else 0) =
        ∑ F ∈ R.powerset, if IsForest G F ∧ (F ⊆ R ∧ A F) then
          ∏ e ∈ F, weight e else 0 := by
      apply Finset.sum_congr rfl
      intro F hF
      simp [Finset.mem_powerset.mp hF]
    _ = ∑ F ∈ Finset.univ.powerset, if IsForest G F ∧ (F ⊆ R ∧ A F) then
          ∏ e ∈ F, weight e else 0 := by
      apply Finset.sum_subset
      · intro F hF
        exact Finset.mem_powerset.mpr (Finset.subset_univ F)
      · intro F _ hF
        have hnot : ¬ F ⊆ R := fun h => hF (Finset.mem_powerset.mpr h)
        simp [hnot]
  apply Finset.sum_congr rfl
  intro F _
  congr

private theorem massOn_or_disjoint (G : Network V E) (weight : E → ℝ)
    (R : Finset E) (A B : Finset E → Prop)
    (hne : ∀ F, IsForest G F → A F → ¬ B F) :
    massOn G weight R (fun F => A F ∨ B F) =
      massOn G weight R A + massOn G weight R B := by
  unfold massOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · have hB : ¬ B F := hne F hF hA
      simp [hF, hA, hB]
    · by_cases hB : B F
      · simp [hF, hA, hB]
      · simp [hF, hA, hB]
  · simp [hF]

private theorem massOn_hit_le [Fintype E] (G : Network V E) (lam : ℝ)
    (hlam : 0 ≤ lam) {R Cut : Finset E} (hCutR : Cut ⊆ R) (hCut : Cut.card = 2)
    (A : Finset E → Prop)
    (hA : ∀ F, IsForest G F → (A F ↔ A (F \ Cut))) :
    massOn G (fun _ => lam) R (fun F => A F ∧ ¬ Disjoint F Cut) ≤
      (1 - (1 + lam)⁻¹ ^ 2) * massOn G (fun _ => lam) R A := by
  let a : ℝ := (1 + lam) ^ 2
  let M := massOn G (fun _ : E => lam) R A
  let H := massOn G (fun _ : E => lam) R (fun F => A F ∧ ¬ Disjoint F Cut)
  let N := massOn G (fun _ : E => lam) R (fun F => A F ∧ Disjoint F Cut)
  have ha : 0 < a := pow_pos (by change (0 : ℝ) < 1 + lam; linarith) 2
  have hrestrict : ∀ F, IsForest G F →
      ((F ⊆ R ∧ A F) ↔ (F \ Cut) ⊆ R ∧ A (F \ Cut)) := by
    intro F hF
    constructor
    · rintro ⟨hFR, hAF⟩
      exact ⟨Finset.sdiff_subset.trans hFR, (hA F hF).mp hAF⟩
    · rintro ⟨hFR, hAF⟩
      have hfull : F ⊆ R := by
        intro e he
        by_cases heCut : e ∈ Cut
        · exact hCutR heCut
        · exact hFR (Finset.mem_sdiff.mpr ⟨he, heCut⟩)
      exact ⟨hfull, (hA F hF).mpr hAF⟩
  have hMN : M ≤ a * N := by
    dsimp [M, N, a]
    rw [massOn_eq_mass_subset, massOn_eq_mass_subset]
    simpa [a, and_assoc] using
      ExteriorMass.mass_le_twoEdge_avoid G lam hlam Cut hCut
        (fun F => F ⊆ R ∧ A F) hrestrict
  have hsum : M = H + N := by
    calc
      M = massOn G (fun _ : E => lam) R (fun F =>
          (A F ∧ ¬ Disjoint F Cut) ∨ (A F ∧ Disjoint F Cut)) := by
        apply massOn_congr
        intro F _
        tauto
      _ = H + N := by
        apply massOn_or_disjoint
        intro F _ hHit hAvoid
        exact hHit.2 hAvoid.2
  have hN : 0 ≤ N := massOn_nonneg G (fun _ : E => lam) (fun _ => hlam) R _
  have hmul : a * H ≤ (a - 1) * M := by
    nlinarith
  change H ≤ (1 - (1 + lam)⁻¹ ^ 2) * M
  apply (mul_le_mul_iff_left₀ ha).mp
  have harith : a * (1 - (1 + lam)⁻¹ ^ 2) = a - 1 := by
    dsimp [a]
    field_simp
  calc
    H * a = a * H := mul_comm H a
    _ ≤ (a - 1) * M := hmul
    _ = (1 - (1 + lam)⁻¹ ^ 2) * M * a := by rw [← harith]; ring

private theorem massOn_all_inter_disjoint_le [Fintype E] (G : Network V E)
    (lam : ℝ) (hlam : 0 ≤ lam) (R : Finset E) (cuts : List (Finset E))
    (hcard : ∀ Cut ∈ cuts, Cut.card = 2)
    (hdisj : cuts.Pairwise Disjoint) (hsubset : ∀ Cut ∈ cuts, Cut ⊆ R) :
    massOn G (fun _ => lam) R (fun F => ∀ Cut ∈ cuts, ¬ Disjoint F Cut) ≤
      (1 - (1 + lam)⁻¹ ^ 2) ^ cuts.length * massOn G (fun _ => lam) R (fun _ => True) := by
  induction cuts with
  | nil => simp
  | cons Cut cuts ih =>
      have hdisj' := List.pairwise_cons.mp hdisj
      have hA : ∀ F, IsForest G F →
          ((∀ D ∈ cuts, ¬ Disjoint F D) ↔ ∀ D ∈ cuts, ¬ Disjoint (F \ Cut) D) := by
        intro F _
        apply forall_congr'
        intro D
        apply imp_congr_right
        intro hD
        have hCD : Disjoint Cut D := hdisj'.1 D hD
        have hd : Disjoint F D ↔ Disjoint (F \ Cut) D := by
          constructor
          · intro hFD
            exact Finset.disjoint_of_subset_left Finset.sdiff_subset hFD
          · intro hFD
            apply Finset.disjoint_left.mpr
            intro e heF heD
            apply Finset.disjoint_left.mp hFD
            · exact Finset.mem_sdiff.mpr ⟨heF, fun heC =>
                Finset.disjoint_left.mp hCD heC heD⟩
            · exact heD
        exact not_congr hd
      calc
        massOn G (fun _ : E => lam) R (fun F => ∀ D ∈ Cut :: cuts, ¬ Disjoint F D) =
            massOn G (fun _ : E => lam) R (fun F =>
              (∀ D ∈ cuts, ¬ Disjoint F D) ∧ ¬ Disjoint F Cut) := by
          apply massOn_congr
          intro F _
          simp only [List.mem_cons, forall_eq_or_imp]
          tauto
        _ ≤ (1 - (1 + lam)⁻¹ ^ 2) * massOn G (fun _ : E => lam) R
            (fun F => ∀ D ∈ cuts, ¬ Disjoint F D) :=
          massOn_hit_le G lam hlam (hsubset Cut (by simp)) (hcard Cut (by simp)) _ hA
        _ ≤ (1 - (1 + lam)⁻¹ ^ 2) *
            ((1 - (1 + lam)⁻¹ ^ 2) ^ cuts.length *
              massOn G (fun _ : E => lam) R (fun _ => True)) := by
          apply mul_le_mul_of_nonneg_left
          · exact ih (fun D hD => hcard D (by simp [hD])) hdisj'.2
              (fun D hD => hsubset D (by simp [hD]))
          · have ha : (0 : ℝ) < (1 + lam) ^ 2 :=
              pow_pos (by change (0 : ℝ) < 1 + lam; linarith) 2
            have hinv : (1 + lam)⁻¹ ^ 2 ≤ 1 := by
              rw [inv_pow, inv_le_one₀ ha]
              nlinarith [sq_nonneg lam]
            linarith
        _ = (1 - (1 + lam)⁻¹ ^ 2) ^ (Cut :: cuts).length *
            massOn G (fun _ : E => lam) R (fun _ => True) := by
          simp only [List.length_cons, pow_succ]
          ring

/-- The bad exterior mass is bounded by the union of the copy errors. -/
theorem badExteriorMass_le_univ [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {R : Finset E}
    (hcover : R = Finset.univ) (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (_hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    massOn G (fun _ => lam) R (fun F => ¬ ComponentsMeetCoreOnce G C F) ≤
      completionEpsilon lam (Fintype.card ι) h * exteriorMass G (fun _ => lam) R := by
  let q : ℝ := 1 - (1 + lam)⁻¹ ^ 2
  have hcopy (i : ι) :
      massOn G (fun _ => lam) R (fun F => ∀ D ∈ cuts i, ¬ Disjoint F D) ≤
        q ^ h * exteriorMass G (fun _ => lam) R := by
    subst R
    simp only [massOn_univ, exteriorMass]
    simpa [q, hlength i] using
      ExteriorMass.mass_all_inter_disjoint_le G lam hlam (cuts i)
        (fun D hD => hcard i D hD) (hdisj i)
  calc
    massOn G (fun _ => lam) R (fun F => ¬ ComponentsMeetCoreOnce G C F) ≤
        massOn G (fun _ => lam) R
          (fun F => ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) := by
      apply massOn_mono G _ (fun _ => hlam)
      intro F hFR hF hbad
      exact hseparate F hFR hF hbad
    _ ≤ ∑ i : ι, massOn G (fun _ => lam) R
          (fun F => ∀ D ∈ cuts i, ¬ Disjoint F D) := by
      simpa using massOn_exists_finset_le G (fun _ : E => lam) (fun _ => hlam)
        R Finset.univ (fun i F => ∀ D ∈ cuts i, ¬ Disjoint F D)
    _ ≤ ∑ _i : ι, q ^ h * exteriorMass G (fun _ => lam) R := by
      exact Finset.sum_le_sum fun i _ => hcopy i
    _ = completionEpsilon lam (Fintype.card ι) h *
          exteriorMass G (fun _ => lam) R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [completionEpsilon, q, mul_assoc]

/-- The bad exterior mass is bounded by the union of the copy errors. -/
theorem badExteriorMass_le [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {R : Finset E}
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    massOn G (fun _ => lam) R (fun F => ¬ ComponentsMeetCoreOnce G C F) ≤
      completionEpsilon lam (Fintype.card ι) h * exteriorMass G (fun _ => lam) R := by
  let q : ℝ := 1 - (1 + lam)⁻¹ ^ 2
  have hcopy (i : ι) :
      massOn G (fun _ => lam) R (fun F => ∀ D ∈ cuts i, ¬ Disjoint F D) ≤
        q ^ h * exteriorMass G (fun _ => lam) R := by
    unfold exteriorMass
    simpa [q, hlength i] using
      massOn_all_inter_disjoint_le G lam hlam R (cuts i)
        (fun D hD => hcard i D hD) (hdisj i) (fun D hD => hsubset i D hD)
  calc
    massOn G (fun _ => lam) R (fun F => ¬ ComponentsMeetCoreOnce G C F) ≤
        massOn G (fun _ => lam) R
          (fun F => ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) := by
      apply massOn_mono G _ (fun _ => hlam)
      intro F hFR hF hbad
      exact hseparate F hFR hF hbad
    _ ≤ ∑ i : ι, massOn G (fun _ => lam) R
          (fun F => ∀ D ∈ cuts i, ¬ Disjoint F D) := by
      simpa using massOn_exists_finset_le G (fun _ : E => lam) (fun _ => hlam)
        R Finset.univ (fun i F => ∀ D ∈ cuts i, ¬ Disjoint F D)
    _ ≤ ∑ _i : ι, q ^ h * exteriorMass G (fun _ => lam) R := by
      exact Finset.sum_le_sum fun i _ => hcopy i
    _ = completionEpsilon lam (Fintype.card ι) h *
          exteriorMass G (fun _ => lam) R := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [completionEpsilon, q, mul_assoc]


private theorem exterior_decomposition [Fintype E] (G : Network V E)
    (lam : ℝ) (C : Finset V) (R : Finset E) :
    exteriorMass G (fun _ => lam) R = goodExteriorMass G (fun _ => lam) C R +
      massOn G (fun _ => lam) R (fun F => ¬ ComponentsMeetCoreOnce G C F) := by
  unfold exteriorMass goodExteriorMass massOn
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · by_cases hgood : ComponentsMeetCoreOnce G C F
    · simp [hF, hgood]
    · simp [hF, hgood]
  · simp [hF]

/-- The good exterior mass is squeezed between the complementary lower bound
and the full exterior mass. -/
theorem goodExteriorMass_bounds [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {R : Finset E}
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon lam (Fintype.card ι) h) *
        exteriorMass G (fun _ => lam) R ≤ goodExteriorMass G (fun _ => lam) C R ∧
      goodExteriorMass G (fun _ => lam) C R ≤ exteriorMass G (fun _ => lam) R := by
  have hbad := badExteriorMass_le G lam hlam cuts h hcard hdisj hlength
    hsubset hseparate
  have hdecomp := exterior_decomposition G lam C R
  have hgood_nonneg : 0 ≤ goodExteriorMass G (fun _ => lam) C R :=
    massOn_nonneg G _ (fun _ => hlam) R _
  constructor
  · nlinarith
  · apply massOn_mono G _ (fun _ => hlam)
    intro F _ _ _
    trivial

private theorem sector_lower_of_good {eps U good Z completed : ℝ}
    (hU : 0 ≤ U) (hgood : (1 - eps) * Z ≤ good)
    (hcompleted : U * good ≤ completed) :
    (1 - eps) * U * Z ≤ completed := by
  calc
    (1 - eps) * U * Z = U * ((1 - eps) * Z) := by ring
    _ ≤ U * good := mul_le_mul_of_nonneg_left hgood hU
    _ ≤ completed := hcompleted

/-- Neither-mark sector estimate, with `A` and `A'` represented by the core
and completed sector masses. -/
theorem sectorNone_completion_bounds [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {K R : Finset E}
    (hKR : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K)
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon lam (Fintype.card ι) h) *
        coreSectorMass G (fun _ => lam) K (SectorNone e f) *
          exteriorMass G (fun _ => lam) R ≤
        completedSectorMass G (fun _ => lam) K R (SectorNone e f) ∧
      completedSectorMass G (fun _ => lam) K R (SectorNone e f) ≤
        coreSectorMass G (fun _ => lam) K (SectorNone e f) *
          exteriorMass G (fun _ => lam) R := by
  have hg := goodExteriorMass_bounds G lam hlam cuts h hcard hdisj hlength
    hsubset hseparate
  have hs := sectorNone_bounds G (fun _ => lam) (fun _ => hlam) hKR hincidence he hf
  have hU : 0 ≤ coreSectorMass G (fun _ => lam) K (SectorNone e f) :=
    massOn_nonneg G _ (fun _ => hlam) K _
  exact ⟨sector_lower_of_good hU hg.1 hs.1, hs.2⟩

/-- First-mark sector estimate, with `B` and `B'` represented by the core and
completed sector masses. -/
theorem sectorLeft_completion_bounds [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {K R : Finset E}
    (hKR : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K)
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon lam (Fintype.card ι) h) *
        coreSectorMass G (fun _ => lam) K (SectorLeft e f) *
          exteriorMass G (fun _ => lam) R ≤
        completedSectorMass G (fun _ => lam) K R (SectorLeft e f) ∧
      completedSectorMass G (fun _ => lam) K R (SectorLeft e f) ≤
        coreSectorMass G (fun _ => lam) K (SectorLeft e f) *
          exteriorMass G (fun _ => lam) R := by
  have hg := goodExteriorMass_bounds G lam hlam cuts h hcard hdisj hlength
    hsubset hseparate
  have hs := sectorLeft_bounds G (fun _ => lam) (fun _ => hlam) hKR hincidence he hf
  have hU : 0 ≤ coreSectorMass G (fun _ => lam) K (SectorLeft e f) :=
    massOn_nonneg G _ (fun _ => hlam) K _
  exact ⟨sector_lower_of_good hU hg.1 hs.1, hs.2⟩

/-- Second-mark sector estimate, with `C` and `C'` represented by the core and
completed sector masses. -/
theorem sectorRight_completion_bounds [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {K R : Finset E}
    (hKR : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K)
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon lam (Fintype.card ι) h) *
        coreSectorMass G (fun _ => lam) K (SectorRight e f) *
          exteriorMass G (fun _ => lam) R ≤
        completedSectorMass G (fun _ => lam) K R (SectorRight e f) ∧
      completedSectorMass G (fun _ => lam) K R (SectorRight e f) ≤
        coreSectorMass G (fun _ => lam) K (SectorRight e f) *
          exteriorMass G (fun _ => lam) R := by
  have hg := goodExteriorMass_bounds G lam hlam cuts h hcard hdisj hlength
    hsubset hseparate
  have hs := sectorRight_bounds G (fun _ => lam) (fun _ => hlam) hKR hincidence he hf
  have hU : 0 ≤ coreSectorMass G (fun _ => lam) K (SectorRight e f) :=
    massOn_nonneg G _ (fun _ => hlam) K _
  exact ⟨sector_lower_of_good hU hg.1 hs.1, hs.2⟩

/-- Both-marks sector estimate, with `D` and `D'` represented by the core and
completed sector masses. -/
theorem sectorBoth_completion_bounds [Fintype E] {ι : Type w} [Fintype ι]
    (G : Network V E) (lam : ℝ) (hlam : 0 ≤ lam) {C : Finset V} {K R : Finset E}
    (hKR : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K)
    (cuts : ι → List (Finset E)) (h : ℕ)
    (hcard : ∀ i D, D ∈ cuts i → D.card = 2)
    (hdisj : ∀ i, (cuts i).Pairwise Disjoint)
    (hlength : ∀ i, (cuts i).length = h)
    (hsubset : ∀ i D, D ∈ cuts i → D ⊆ R)
    (hseparate : ∀ F, F ⊆ R → IsForest G F → ¬ ComponentsMeetCoreOnce G C F →
      ∃ i, ∀ D ∈ cuts i, ¬ Disjoint F D) :
    (1 - completionEpsilon lam (Fintype.card ι) h) *
        coreSectorMass G (fun _ => lam) K (SectorBoth e f) *
          exteriorMass G (fun _ => lam) R ≤
        completedSectorMass G (fun _ => lam) K R (SectorBoth e f) ∧
      completedSectorMass G (fun _ => lam) K R (SectorBoth e f) ≤
        coreSectorMass G (fun _ => lam) K (SectorBoth e f) *
          exteriorMass G (fun _ => lam) R := by
  have hg := goodExteriorMass_bounds G lam hlam cuts h hcard hdisj hlength
    hsubset hseparate
  have hs := sectorBoth_bounds G (fun _ => lam) (fun _ => hlam) hKR hincidence he hf
  have hU : 0 ≤ coreSectorMass G (fun _ => lam) K (SectorBoth e f) :=
    massOn_nonneg G _ (fun _ => hlam) K _
  exact ⟨sector_lower_of_good hU hg.1 hs.1, hs.2⟩

/-- At fixed positive weight, the completion error tends geometrically to
zero. -/
theorem tendsto_completionEpsilon (lam : ℝ) (b : ℕ) (hlam : 0 < lam) :
    Tendsto (fun h => completionEpsilon lam b h) atTop (nhds 0) := by
  have hbase : (0 : ℝ) < 1 + lam := by linarith
  have hinv : (0 : ℝ) < (1 + lam)⁻¹ := inv_pos.mpr hbase
  have hinv_lt : (1 + lam)⁻¹ < 1 := by
    rw [inv_lt_one₀ hbase]
    linarith
  have hinv_sq : (1 + lam)⁻¹ ^ 2 < 1 := by
    nlinarith [mul_pos hinv (sub_pos.mpr hinv_lt)]
  have hq : 0 < 1 - (1 + lam)⁻¹ ^ 2 := sub_pos.mpr hinv_sq
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le
    (sub_lt_self 1 (sq_pos_of_pos hinv))
  simpa [completionEpsilon] using hpow.const_mul (b : ℝ)

private theorem tendsto_normalized_of_bounds {a eps : ℕ → ℝ} {U Z : ℝ}
    (hZ : 0 < Z) (heps : Tendsto eps atTop (nhds 0))
    (ha : ∀ n, (1 - eps n) * U * Z ≤ a n ∧ a n ≤ U * Z) :
    Tendsto (fun n => a n / Z) atTop (nhds U) := by
  have hlower : Tendsto (fun n => (1 - eps n) * U) atTop (nhds U) := by
    have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub heps).mul_const U
    simpa using ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds
  · exact Eventually.of_forall fun n =>
      (le_div_iff₀ hZ).mpr (ha n).1
  · exact Eventually.of_forall fun n =>
      (div_le_iff₀ hZ).mpr (ha n).2

/-- The four completed masses have the core ratio as their limit.  `Z` is the
common exterior normalizer. -/
theorem tendsto_ratio_of_completion_bounds {a b c d eps : ℕ → ℝ}
    {A B C D Z : ℝ} (hZ : 0 < Z)
    (ha : ∀ n, (1 - eps n) * A * Z ≤ a n ∧ a n ≤ A * Z)
    (hb : ∀ n, (1 - eps n) * B * Z ≤ b n ∧ b n ≤ B * Z)
    (hc : ∀ n, (1 - eps n) * C * Z ≤ c n ∧ c n ≤ C * Z)
    (hd : ∀ n, (1 - eps n) * D * Z ≤ d n ∧ d n ≤ D * Z)
    (heps : Tendsto eps atTop (nhds 0)) (hA : 0 < A) (hD : 0 < D) :
    Tendsto (fun n => ratio (a n) (b n) (c n) (d n)) atTop
      (nhds (ratio A B C D)) := by
  exact tendsto_ratio_of_normalized
    (tendsto_normalized_of_bounds hZ heps ha)
    (tendsto_normalized_of_bounds hZ heps hb)
    (tendsto_normalized_of_bounds hZ heps hc)
    (tendsto_normalized_of_bounds hZ heps hd) hA hD

/-- The sufficient condition from the quantifier check in the roadmap.  In
particular, no smallness assumption on `eps` other than `eps < 1` is needed. -/
theorem ratio_lt_one_of_completion_bounds {a b c d eps A B C D Z : ℝ}
    (hZ : 0 < Z)
    (ha : (1 - eps) * A * Z ≤ a ∧ a ≤ A * Z)
    (hb : (1 - eps) * B * Z ≤ b ∧ b ≤ B * Z)
    (hc : (1 - eps) * C * Z ≤ c ∧ c ≤ C * Z)
    (hd : (1 - eps) * D * Z ≤ d ∧ d ≤ D * Z)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 < D)
    (heps : eps < 1) (hQ : ratio A B C D < (1 - eps) ^ 2) :
    ratio a b c d < 1 := by
  let s : ℝ := 1 - eps
  have hs : 0 < s := sub_pos.mpr heps
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd.1
  have hb0 : 0 ≤ b := le_trans (by positivity) hb.1
  have hc0 : 0 ≤ c := le_trans (by positivity) hc.1
  have hbc : b * c ≤ (B * Z) * (C * Z) :=
    mul_le_mul hb.2 hc.2 hc0 (mul_nonneg hB hZ.le)
  have had : (s * A * Z) * (s * D * Z) ≤ a * d :=
    mul_le_mul ha.1 hd.1 (by positivity) ha0.le
  have hBC : B * C < s ^ 2 * (A * D) := by
    apply (div_lt_iff₀ (mul_pos hA hD)).mp
    simpa [ratio, s] using hQ
  have hscaled : (B * Z) * (C * Z) < (s * A * Z) * (s * D * Z) := by
    calc
      (B * Z) * (C * Z) = (B * C) * Z ^ 2 := by ring
      _ < (s ^ 2 * (A * D)) * Z ^ 2 :=
        mul_lt_mul_of_pos_right hBC (sq_pos_of_pos hZ)
      _ = (s * A * Z) * (s * D * Z) := by ring
  apply (div_lt_one (mul_pos ha0 hd0)).mpr
  exact lt_of_le_of_lt hbc (lt_of_lt_of_le hscaled had)

/-- If the core ratio is strictly below one, every sufficiently deep
completion remains below one. -/
theorem eventually_ratio_lt_one_of_completion_bounds {a b c d eps : ℕ → ℝ}
    {A B C D Z : ℝ} (hZ : 0 < Z)
    (ha : ∀ n, (1 - eps n) * A * Z ≤ a n ∧ a n ≤ A * Z)
    (hb : ∀ n, (1 - eps n) * B * Z ≤ b n ∧ b n ≤ B * Z)
    (hc : ∀ n, (1 - eps n) * C * Z ≤ c n ∧ c n ≤ C * Z)
    (hd : ∀ n, (1 - eps n) * D * Z ≤ d n ∧ d n ≤ D * Z)
    (heps : Tendsto eps atTop (nhds 0)) (hA : 0 < A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hD : 0 < D) (hQ : ratio A B C D < 1) :
    ∀ᶠ n in atTop, ratio (a n) (b n) (c n) (d n) < 1 := by
  have hsquare : Tendsto (fun n => (1 - eps n) ^ 2) atTop (nhds 1) := by
    have ht := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub heps).pow 2
    simpa using ht
  have heps_lt : ∀ᶠ n in atTop, eps n < 1 :=
    heps.eventually (Iio_mem_nhds zero_lt_one)
  have hQ_eventually : ∀ᶠ n in atTop, ratio A B C D < (1 - eps n) ^ 2 :=
    hsquare.eventually (Ioi_mem_nhds hQ)
  filter_upwards [heps_lt, hQ_eventually] with n hn hQn
  exact ratio_lt_one_of_completion_bounds hZ (ha n) (hb n) (hc n) (hd n)
    hA hB hC hD hn hQn


/-- At fixed positive `lam`, the completed ratio converges to the core ratio
for the geometric error from the cut estimate. -/
theorem tendsto_completed_ratio {a b c d : ℕ → ℝ} {A B C D Z lam : ℝ}
    {copies : ℕ} (hlam : 0 < lam) (hZ : 0 < Z)
    (ha : ∀ h, (1 - completionEpsilon lam copies h) * A * Z ≤ a h ∧ a h ≤ A * Z)
    (hb : ∀ h, (1 - completionEpsilon lam copies h) * B * Z ≤ b h ∧ b h ≤ B * Z)
    (hc : ∀ h, (1 - completionEpsilon lam copies h) * C * Z ≤ c h ∧ c h ≤ C * Z)
    (hd : ∀ h, (1 - completionEpsilon lam copies h) * D * Z ≤ d h ∧ d h ≤ D * Z)
    (hA : 0 < A) (hD : 0 < D) :
    Tendsto (fun h => ratio (a h) (b h) (c h) (d h)) atTop
      (nhds (ratio A B C D)) := by
  exact tendsto_ratio_of_completion_bounds hZ ha hb hc hd
    (tendsto_completionEpsilon lam copies hlam) hA hD

/-- Freeze the positive weight and core before letting the number of cut
levels tend to infinity.  A strict core violation then survives completion. -/
theorem eventually_completed_ratio_lt_one {a b c d : ℕ → ℝ}
    {A B C D Z lam : ℝ} {copies : ℕ} (hlam : 0 < lam) (hZ : 0 < Z)
    (ha : ∀ h, (1 - completionEpsilon lam copies h) * A * Z ≤ a h ∧ a h ≤ A * Z)
    (hb : ∀ h, (1 - completionEpsilon lam copies h) * B * Z ≤ b h ∧ b h ≤ B * Z)
    (hc : ∀ h, (1 - completionEpsilon lam copies h) * C * Z ≤ c h ∧ c h ≤ C * Z)
    (hd : ∀ h, (1 - completionEpsilon lam copies h) * D * Z ≤ d h ∧ d h ≤ D * Z)
    (hA : 0 < A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 < D)
    (hQ : ratio A B C D < 1) :
    ∀ᶠ h in atTop, ratio (a h) (b h) (c h) (d h) < 1 := by
  exact eventually_ratio_lt_one_of_completion_bounds hZ ha hb hc hd
    (tendsto_completionEpsilon lam copies hlam) hA hB hC hD hQ

/-- The ratio sign criterion used for the covariance of the two marked
edges. -/
theorem cov_pos_of_sectorRatio_lt_one {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) {weight : E → ℝ} (hweight : ∀ g, 0 < weight g)
    {e f : E} (hef : e ≠ f) (hp : NonParallel G e f)
    (hQ : sectorRatio G weight e f < 1) : 0 < cov G weight e f := by
  apply lt_of_not_ge
  intro hcov
  have hone := (cov_nonpos_iff_one_le_sectorRatio G hweight hef hp).mp hcov
  exact (not_le_of_gt hQ) hone

end LargeFugacity.CompletionEstimate

end
