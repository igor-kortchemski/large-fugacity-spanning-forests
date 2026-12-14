module

public import ForestCorrelations.Forest.MassInsertion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite mass estimates for exterior two-edge cuts

These are the finite-sum estimates used in the proof of Lemma 6.3.  An event
is invariant off a cut when deleting the cut's labels does not change whether
the event holds for a forest.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.ExteriorMass

open ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}

private theorem forest_subset (G : Network V E) {F K : Finset E}
    (hsub : F ⊆ K) (hK : IsForest G K) : IsForest G F := by
  intro e he hbad
  apply hK e (hsub he)
  exact conn_mono G (fun f hf => Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hf).1, hsub (Finset.mem_erase.mp hf).2⟩) hbad

private theorem sum_powerset_union_split {R : Type*} [AddCommMonoid R]
    {L T : Finset E} (hdisj : Disjoint L T) (f : Finset E → R) :
    ∑ J ∈ (L ∪ T).powerset, f J = ∑ F ∈ L.powerset, ∑ S ∈ T.powerset, f (F ∪ S) := by
  classical
  rw [← Finset.sum_product L.powerset T.powerset (fun p => f (p.1 ∪ p.2))]
  symm
  apply Finset.sum_bij (fun p _ => p.1 ∪ p.2)
  · intro p hp
    obtain ⟨hF, hS⟩ := Finset.mem_product.mp hp
    exact Finset.mem_powerset.mpr (Finset.union_subset_union
      (Finset.mem_powerset.mp hF) (Finset.mem_powerset.mp hS))
  · intro p hp q hq h
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hq
    have firstPart {F S : Finset E} (hF : F ∈ L.powerset) (hS : S ∈ T.powerset) :
        (F ∪ S) ∩ L = F := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, hl⟩
        · exact he
        · exact (Finset.disjoint_left.mp hdisj hl ((Finset.mem_powerset.mp hS) he)).elim
      · intro he
        exact ⟨Or.inl he, (Finset.mem_powerset.mp hF) he⟩
    have secondPart {F S : Finset E} (hF : F ∈ L.powerset) (hS : S ∈ T.powerset) :
        (F ∪ S) ∩ T = S := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨he | he, ht⟩
        · exact (Finset.disjoint_left.mp hdisj ((Finset.mem_powerset.mp hF) he) ht).elim
        · exact he
      · intro he
        exact ⟨Or.inr he, (Finset.mem_powerset.mp hS) he⟩
    exact Prod.ext
      (by simpa only [firstPart hp₁ hp₂, firstPart hq₁ hq₂] using congrArg (· ∩ L) h)
      (by simpa only [secondPart hp₁ hp₂, secondPart hq₁ hq₂] using congrArg (· ∩ T) h)
  · intro J hJ
    have hsub := Finset.mem_powerset.mp hJ
    refine ⟨(J ∩ L, J ∩ T), Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun h => h.elim And.left And.left, fun he => (Finset.mem_union.mp (hsub he)).elim
      (fun hl => Or.inl ⟨he, hl⟩) (fun ht => Or.inr ⟨he, ht⟩)⟩
  · intro p _
    rfl

private theorem massOn_union_le (G : Network V E) (w : E → ℝ)
    {L C : Finset E} (hdisj : Disjoint L C) (hw : ∀ e, 0 ≤ w e)
    (A : Finset E → Prop)
    (hA : ∀ F, IsForest G F → (A F ↔ A (F \ C))) :
    massOn G w (L ∪ C) A ≤ (∏ e ∈ C, (1 + w e)) *
      massOn G w L (fun F => A F ∧ Disjoint F C) := by
  classical
  unfold massOn
  rw [sum_powerset_union_split hdisj, Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F hF
  rw [mul_comm (∑ t ∈ C.powerset, ∏ i ∈ t, w i), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro D hD
  have hFsub : F ⊆ L := Finset.mem_powerset.mp hF
  have hDsub : D ⊆ C := Finset.mem_powerset.mp hD
  have hFD : Disjoint F D := Finset.disjoint_of_subset_left hFsub
    (Finset.disjoint_of_subset_right hDsub hdisj)
  have hFC : Disjoint F C := Finset.disjoint_of_subset_left hFsub hdisj
  by_cases h : IsForest G (F ∪ D) ∧ A (F ∪ D)
  · have hFforest : IsForest G F := forest_subset G Finset.subset_union_left h.1
    have hdiff : (F ∪ D) \ C = F := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(hxF | hxD), hxC⟩
        · exact hxF
        · exact False.elim (hxC (hDsub hxD))
      · intro hxF
        exact ⟨Or.inl hxF, fun hxC => Finset.disjoint_left.mp hFC hxF hxC⟩
    have hAF : A F := by
      have hoff := (hA (F ∪ D) h.1).mp h.2
      rwa [hdiff] at hoff
    simp only [h, hFforest, hAF, hFC, and_self, ↓reduceIte, Finset.prod_union hFD]
    exact le_rfl
  · simp only [h, ↓reduceIte]
    apply mul_nonneg
    · split_ifs
      · exact Finset.prod_nonneg fun e _ => hw e
      · exact le_rfl
    · exact Finset.prod_nonneg fun e _ => hw e

private theorem massOn_sdiff_avoid [Fintype E] (G : Network V E) (w : E → ℝ)
    (C : Finset E) (A : Finset E → Prop) :
    massOn G w (Finset.univ \ C) (fun F => A F ∧ Disjoint F C) =
      mass G w (fun F => A F ∧ Disjoint F C) := by
  classical
  rw [← massOn_univ]
  unfold massOn
  apply Finset.sum_subset
  · intro F hF
    exact Finset.mem_powerset.mpr
      ((Finset.mem_powerset.mp hF).trans Finset.sdiff_subset)
  · intro F _ hnot
    have hnd : ¬ Disjoint F C := by
      intro hd
      apply hnot
      apply Finset.mem_powerset.mpr
      intro e he
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heC =>
        Finset.disjoint_left.mp hd he heC⟩
    simp [hnd]

/-- A condition determined off a two-edge cut loses at most the weight of the
four possible label choices in that cut when the cut is required to be avoided. -/
public theorem mass_le_twoEdge_avoid [Fintype E] (G : Network V E) (lam : ℝ)
    (hlam : 0 ≤ lam) (C : Finset E) (hC : C.card = 2) (A : Finset E → Prop)
    (hA : ∀ F, IsForest G F → (A F ↔ A (F \ C))) :
    mass G (fun _ => lam) A ≤ (1 + lam) ^ 2 *
      mass G (fun _ => lam) (fun F => A F ∧ Disjoint F C) := by
  obtain ⟨e, f, hef, rfl⟩ := Finset.card_eq_two.mp hC
  have hbound := massOn_union_le G (fun _ : E => lam)
    (L := Finset.univ \ {e, f}) (C := {e, f}) (A := A)
    Finset.sdiff_disjoint (fun _ => hlam) hA
  rw [Finset.sdiff_union_of_subset (Finset.subset_univ _), massOn_univ,
    massOn_sdiff_avoid] at hbound
  simpa [Finset.prod_pair hef, pow_two] using hbound

private theorem mass_hit_le [Fintype E] (G : Network V E) (lam : ℝ)
    (hlam : 0 ≤ lam) (C : Finset E) (hC : C.card = 2) (A : Finset E → Prop)
    (hA : ∀ F, IsForest G F → (A F ↔ A (F \ C))) :
    mass G (fun _ => lam) (fun F => A F ∧ ¬ Disjoint F C) ≤
      (1 - (1 + lam)⁻¹ ^ 2) * mass G (fun _ => lam) A := by
  let a : ℝ := (1 + lam) ^ 2
  let M := mass G (fun _ : E => lam) A
  let H := mass G (fun _ : E => lam) (fun F => A F ∧ ¬ Disjoint F C)
  let N := mass G (fun _ : E => lam) (fun F => A F ∧ Disjoint F C)
  have ha : 0 < a := pow_pos (by change (0 : ℝ) < 1 + lam; linarith) 2
  have hMN : M ≤ a * N := mass_le_twoEdge_avoid G lam hlam C hC A hA
  have hsum : M = H + N := by
    calc
      M = mass G (fun _ : E => lam) (fun F =>
          (A F ∧ ¬ Disjoint F C) ∨ (A F ∧ Disjoint F C)) := by
        apply mass_congr
        intro F _
        tauto
      _ = H + N := by
        apply mass_or_disjoint
        intro F _ hHit hAvoid
        exact hHit.2 hAvoid.2
  have hN : 0 ≤ N := mass_nonneg G (fun _ : E => lam) (fun _ => hlam) _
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

/-- For pairwise-disjoint two-edge cuts, the mass meeting every cut is bounded
by the corresponding power of `1 - (1 + lam)⁻²`. -/
public theorem mass_all_inter_disjoint_le [Fintype E] (G : Network V E) (lam : ℝ)
    (hlam : 0 ≤ lam) (cuts : List (Finset E))
    (hcard : ∀ C ∈ cuts, C.card = 2) (hdisj : cuts.Pairwise Disjoint) :
    mass G (fun _ => lam) (fun F => ∀ C ∈ cuts, ¬ Disjoint F C) ≤
      (1 - (1 + lam)⁻¹ ^ 2) ^ cuts.length * mass G (fun _ => lam) (fun _ => True) := by
  induction cuts with
  | nil => simp
  | cons C cuts ih =>
      have hdisj' := List.pairwise_cons.mp hdisj
      have hA : ∀ F, IsForest G F →
          ((∀ D ∈ cuts, ¬ Disjoint F D) ↔ ∀ D ∈ cuts, ¬ Disjoint (F \ C) D) := by
        intro F _
        apply forall_congr'
        intro D
        apply imp_congr_right
        intro hD
        have hCD : Disjoint C D := hdisj'.1 D hD
        have hd : Disjoint F D ↔ Disjoint (F \ C) D := by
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
        mass G (fun _ : E => lam) (fun F => ∀ D ∈ C :: cuts, ¬ Disjoint F D) =
            mass G (fun _ : E => lam) (fun F =>
              (∀ D ∈ cuts, ¬ Disjoint F D) ∧ ¬ Disjoint F C) := by
          apply mass_congr
          intro F _
          simp only [List.mem_cons, forall_eq_or_imp]
          tauto
        _ ≤ (1 - (1 + lam)⁻¹ ^ 2) * mass G (fun _ : E => lam)
            (fun F => ∀ D ∈ cuts, ¬ Disjoint F D) :=
          mass_hit_le G lam hlam C (hcard C (by simp)) _ hA
        _ ≤ (1 - (1 + lam)⁻¹ ^ 2) *
            ((1 - (1 + lam)⁻¹ ^ 2) ^ cuts.length *
              mass G (fun _ : E => lam) (fun _ => True)) := by
          apply mul_le_mul_of_nonneg_left
          · exact ih (fun D hD => hcard D (by simp [hD])) hdisj'.2
          · have ha : (0 : ℝ) < (1 + lam) ^ 2 :=
              pow_pos (by change (0 : ℝ) < 1 + lam; linarith) 2
            have hinv : (1 + lam)⁻¹ ^ 2 ≤ 1 := by
              rw [inv_pow, inv_le_one₀ ha]
              nlinarith [sq_nonneg lam]
            linarith
        _ = (1 - (1 + lam)⁻¹ ^ 2) ^ (C :: cuts).length *
            mass G (fun _ : E => lam) (fun _ => True) := by
          simp only [List.length_cons, pow_succ]
          ring

end LargeFugacity.ExteriorMass

end
