module

public import LargeFugacity.Circuit
public import ForestCorrelations.Forest.MassInsertion

/-!
# Factorization of forest weights across circuit-separated label sets

The circuit hypothesis is kept separate from any graph-theoretic construction
of blocks.  Thus a block decomposition can discharge `CircuitsSeparated`
without this module depending on that construction.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.ForestFactor

open ForestCorrelations
open scoped Classical

variable {V E : Type} (G : Network V E)

/-- Every circuit in the available labels is contained in one of the two parts. -/
def CircuitsSeparated (L R : Finset E) : Prop :=
  ∀ C : Finset E, LargeFugacity.Circuit G C → C ⊆ L ∪ R → C ⊆ L ∨ C ⊆ R

/-- Every finite nonforest contains a circuit, that is, a minimal nonforest. -/
theorem exists_circuit_subset {S : Finset E} (hS : ¬ IsForest G S) :
    ∃ C : Finset E, C ⊆ S ∧ LargeFugacity.Circuit G C := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
      by_cases hmin : ∀ T : Finset E, T ⊂ S → IsForest G T
      · exact ⟨S, Finset.Subset.rfl, hS, hmin⟩
      · push Not at hmin
        obtain ⟨T, hTS, hT⟩ := hmin
        obtain ⟨C, hCT, hC⟩ := ih T hTS hT
        exact ⟨C, hCT.trans hTS.subset, hC⟩

/-- Forests on two circuit-separated parts are precisely pairs of forests. -/
theorem isForest_iff_isForest_inter {L R F : Finset E} (_hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (hF : F ⊆ L ∪ R) :
    IsForest G F ↔ IsForest G (F ∩ L) ∧ IsForest G (F ∩ R) := by
  constructor
  · intro hforest
    exact ⟨Circuit.isForest_of_subset G Finset.inter_subset_left hforest,
      Circuit.isForest_of_subset G Finset.inter_subset_left hforest⟩
  · rintro ⟨hFL, hFR⟩
    by_contra hnon
    obtain ⟨C, hCF, hC⟩ := exists_circuit_subset G hnon
    rcases hsep C hC (hCF.trans hF) with hCL | hCR
    · apply hC.1
      apply Circuit.isForest_of_subset G _ hFL
      intro e he
      exact Finset.mem_inter.mpr ⟨hCF he, hCL he⟩
    · apply hC.1
      apply Circuit.isForest_of_subset G _ hFR
      intro e he
      exact Finset.mem_inter.mpr ⟨hCF he, hCR he⟩

private theorem inter_union_eq_left {L R A B : Finset E} (hLR : Disjoint L R)
    (hA : A ⊆ L) (hB : B ⊆ R) : (A ∪ B) ∩ L = A := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heA | heB, heL⟩
    · exact heA
    · exact (Finset.disjoint_left.mp hLR heL (hB heB)).elim
  · intro heA
    exact ⟨Or.inl heA, hA heA⟩

private theorem inter_union_eq_right {L R A B : Finset E} (hLR : Disjoint L R)
    (hA : A ⊆ L) (hB : B ⊆ R) : (A ∪ B) ∩ R = B := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heA | heB, heR⟩
    · exact (Finset.disjoint_left.mp hLR (hA heA) heR).elim
    · exact heB
  · intro heB
    exact ⟨Or.inr heB, hB heB⟩

private theorem inter_union_inter_eq_self {L R F : Finset E} (hF : F ⊆ L ∪ R) :
    F ∩ L ∪ F ∩ R = F := by
  ext e
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
  · intro heF
    rcases Finset.mem_union.mp (hF heF) with heL | heR
    · exact Or.inl ⟨heF, heL⟩
    · exact Or.inr ⟨heF, heR⟩

/-- The subtype of forests contained in a specified set of labels. -/
def ForestIn (L : Finset E) : Type :=
  {F : Finset E // F ⊆ L ∧ IsForest G F}

/-- Restriction and union give an equivalence of forests on separated parts. -/
def forestRestrictionEquiv {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) :
    ForestIn G (L ∪ R) ≃ ForestIn G L × ForestIn G R where
  toFun F :=
    (⟨F.1 ∩ L, Finset.inter_subset_right,
        Circuit.isForest_of_subset G Finset.inter_subset_left F.2.2⟩,
      ⟨F.1 ∩ R, Finset.inter_subset_right,
        Circuit.isForest_of_subset G Finset.inter_subset_left F.2.2⟩)
  invFun P := ⟨P.1.1 ∪ P.2.1, Finset.union_subset (P.1.2.1.trans Finset.subset_union_left)
      (P.2.2.1.trans Finset.subset_union_right), by
    have h := (isForest_iff_isForest_inter G hLR hsep
      (Finset.union_subset (P.1.2.1.trans Finset.subset_union_left)
      (P.2.2.1.trans Finset.subset_union_right))).mpr ?_
    · exact h
    · rw [inter_union_eq_left hLR P.1.2.1 P.2.2.1,
        inter_union_eq_right hLR P.1.2.1 P.2.2.1]
      exact ⟨P.1.2.2, P.2.2.2⟩⟩
  left_inv F := by
    apply Subtype.ext
    exact inter_union_inter_eq_self F.2.1
  right_inv P := by
    apply Prod.ext
    · apply Subtype.ext
      exact inter_union_eq_left hLR P.1.2.1 P.2.2.1
    · apply Subtype.ext
      exact inter_union_eq_right hLR P.1.2.1 P.2.2.1

/-- The weight of forests splitting two separate events factors over the parts. -/
theorem massOn_union_separate {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (w : E → ℝ) (A B : Finset E → Prop) :
    massOn G w (L ∪ R) (fun F => A (F ∩ L) ∧ B (F ∩ R)) =
      massOn G w L A * massOn G w R B := by
  unfold massOn
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_bij' (fun F _ => (F ∩ L, F ∩ R)) (fun P _ => P.1 ∪ P.2)
  · intro F hF
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro P hP
    rw [Finset.mem_product] at hP
    exact Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp hP.1).trans Finset.subset_union_left)
      ((Finset.mem_powerset.mp hP.2).trans Finset.subset_union_right))
  · intro F hF
    exact inter_union_inter_eq_self (Finset.mem_powerset.mp hF)
  · intro P hP
    rw [Finset.mem_product] at hP
    have hP1 := Finset.mem_powerset.mp hP.1
    have hP2 := Finset.mem_powerset.mp hP.2
    apply Prod.ext
    · exact inter_union_eq_left hLR hP1 hP2
    · exact inter_union_eq_right hLR hP1 hP2
  · intro F hF
    have hFsub := Finset.mem_powerset.mp hF
    have hforest := isForest_iff_isForest_inter G hLR hsep hFsub
    have hd : Disjoint (F ∩ L) (F ∩ R) :=
      hLR.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : F ∩ L ∪ F ∩ R = F := inter_union_inter_eq_self hFsub
    by_cases hL : IsForest G (F ∩ L) ∧ A (F ∩ L)
    · by_cases hR : IsForest G (F ∩ R) ∧ B (F ∩ R)
      · have hFforest : IsForest G F := hforest.mpr ⟨hL.1, hR.1⟩
        rw [ite_eq_left ⟨hFforest, hL.2, hR.2⟩, ite_eq_left hL, ite_eq_left hR,
          ← Finset.prod_union hd, hunion]
      · have hFcond : ¬ (IsForest G F ∧ (A (F ∩ L) ∧ B (F ∩ R))) := by
          rintro ⟨hf, _, hB'⟩
          exact hR ⟨(hforest.mp hf).2, hB'⟩
        rw [ite_eq_right hFcond, ite_eq_left hL, ite_eq_right hR, mul_zero]
    · have hFcond : ¬ (IsForest G F ∧ (A (F ∩ L) ∧ B (F ∩ R))) := by
        rintro ⟨hf, hA', _⟩
        exact hL ⟨(hforest.mp hf).1, hA'⟩
      rw [ite_eq_right hFcond, ite_eq_right hL, zero_mul]

/-- The empty forest gives every restricted total mass a positive lower bound. -/
theorem massOn_true_pos (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (L : Finset E) :
    0 < massOn G w L (fun _ => True) := by
  have hmem : (∅ : Finset E) ∈ L.powerset := by simp
  have hle := Finset.single_le_sum
    (f := fun F : Finset E => if IsForest G F ∧ True then ∏ e ∈ F, w e else 0)
    (fun F _ => by
      split
      · exact Finset.prod_nonneg fun e _ => hw e
      · exact le_rfl) hmem
  have hone : (1 : ℝ) ≤ massOn G w L (fun _ => True) := by
    simpa [massOn, isForest_empty] using hle
  exact zero_lt_one.trans_le hone

/-- The normalized forest law restricted to a set of available labels. -/
def probOn (w : E → ℝ) (L : Finset E) (A : Finset E → Prop) : ℝ :=
  massOn G w L A / massOn G w L (fun _ => True)

section FiniteLabels

variable [Fintype E]

/-- Events depending on disjoint circuit-separated parts are independent. -/
theorem prob_separate {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (hcover : L ∪ R = Finset.univ)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (A B : Finset E → Prop)
    (hA : ∀ F, A F ↔ A (F ∩ L)) (hB : ∀ F, B F ↔ B (F ∩ R)) :
    prob G w (fun F => A F ∧ B F) = prob G w A * prob G w B := by
  have hm : ∀ (A B : Finset E → Prop),
      (∀ F, A F ↔ A (F ∩ L)) → (∀ F, B F ↔ B (F ∩ R)) →
      mass G w (fun F => A F ∧ B F) = massOn G w L A * massOn G w R B := by
    intro A' B' hA' hB'
    calc
      mass G w (fun F => A' F ∧ B' F) =
          massOn G w (L ∪ R) (fun F => A' F ∧ B' F) := by rw [hcover, massOn_univ]
      _ = massOn G w (L ∪ R) (fun F => A' (F ∩ L) ∧ B' (F ∩ R)) := by
        unfold massOn
        apply Finset.sum_congr rfl
        intro F _
        dsimp only
        simp [hA' F, hB' F]
      _ = _ := massOn_union_separate G hLR hsep w A' B'
  have hmAB := hm A B hA hB
  have hmA : mass G w A = massOn G w L A * massOn G w R (fun _ => True) := by
    calc
      mass G w A = mass G w (fun F => A F ∧ True) :=
        mass_congr G w _ _ (fun _ _ => by simp)
      _ = _ := hm A (fun _ => True) hA (fun _ => by simp)
  have hmB : mass G w B = massOn G w L (fun _ => True) * massOn G w R B := by
    calc
      mass G w B = mass G w (fun F => True ∧ B F) :=
        mass_congr G w _ _ (fun _ _ => by simp)
      _ = _ := hm (fun _ => True) B (fun _ => by simp) hB
  have hmT : mass G w (fun _ => True) =
      massOn G w L (fun _ => True) * massOn G w R (fun _ => True) := by
    calc
      mass G w (fun _ => True) = mass G w (fun F => True ∧ True) :=
        mass_congr G w _ _ (fun _ _ => by simp)
      _ = _ := hm (fun _ => True) (fun _ => True) (fun _ => by simp) (fun _ => by simp)
  have hL := massOn_true_pos G w hw L
  have hR := massOn_true_pos G w hw R
  unfold prob
  rw [hmAB, hmA, hmB, hmT]
  field_simp [hL.ne', hR.ne']

/-- An event on the left part has the same probability before and after restriction. -/
theorem prob_eq_probOn_left {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (hcover : L ∪ R = Finset.univ)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) (A : Finset E → Prop)
    (hA : ∀ F, A F ↔ A (F ∩ L)) :
    prob G w A = probOn G w L A := by
  have hm : ∀ (A B : Finset E → Prop),
      (∀ F, A F ↔ A (F ∩ L)) → (∀ F, B F ↔ B (F ∩ R)) →
      mass G w (fun F => A F ∧ B F) = massOn G w L A * massOn G w R B := by
    intro A' B' hA' hB'
    calc
      mass G w (fun F => A' F ∧ B' F) =
          massOn G w (L ∪ R) (fun F => A' F ∧ B' F) := by rw [hcover, massOn_univ]
      _ = massOn G w (L ∪ R) (fun F => A' (F ∩ L) ∧ B' (F ∩ R)) := by
        unfold massOn
        apply Finset.sum_congr rfl
        intro F _
        dsimp only
        simp [hA' F, hB' F]
      _ = _ := massOn_union_separate G hLR hsep w A' B'
  have hmA : mass G w A = massOn G w L A * massOn G w R (fun _ => True) := by
    calc
      mass G w A = mass G w (fun F => A F ∧ True) :=
        mass_congr G w _ _ (fun _ _ => by simp)
      _ = _ := hm A (fun _ => True) hA (fun _ => by simp)
  have hmT : mass G w (fun _ => True) =
      massOn G w L (fun _ => True) * massOn G w R (fun _ => True) := by
    calc
      mass G w (fun _ => True) = mass G w (fun F => True ∧ True) :=
        mass_congr G w _ _ (fun _ _ => by simp)
      _ = _ := hm (fun _ => True) (fun _ => True) (fun _ => by simp) (fun _ => by simp)
  have hR := massOn_true_pos G w hw R
  unfold prob probOn
  rw [hmA, hmT]
  field_simp [hR.ne']

/-- Two inclusion events on opposite parts are independent. -/
theorem cov_eq_zero_of_separated {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (hcover : L ∪ R = Finset.univ)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {e f : E} (he : e ∈ L) (hf : f ∈ R) :
    LargeFugacity.cov G w e f = 0 := by
  have he' : ∀ F : Finset E, e ∈ F ↔ e ∈ F ∩ L := by
    intro F
    simp [he]
  have hf' : ∀ F : Finset E, f ∈ F ↔ f ∈ F ∩ R := by
    intro F
    simp [hf]
  unfold LargeFugacity.cov
  rw [prob_separate G hLR hsep hcover w hw (fun F => e ∈ F) (fun F => f ∈ F) he' hf']
  ring

/-- Covariance computed with only the labels in `L` available. -/
def covOn (w : E → ℝ) (L : Finset E) (e f : E) : ℝ :=
  probOn G w L (fun F => e ∈ F ∧ f ∈ F) -
    probOn G w L (fun F => e ∈ F) * probOn G w L (fun F => f ∈ F)

/-- Covariance of two marks on one part is unchanged by deleting the other part. -/
theorem cov_eq_covOn {L R : Finset E} (hLR : Disjoint L R)
    (hsep : CircuitsSeparated G L R) (hcover : L ∪ R = Finset.univ)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) {e f : E} (he : e ∈ L) (hf : f ∈ L) :
    LargeFugacity.cov G w e f = covOn G w L e f := by
  have he' : ∀ F : Finset E, e ∈ F ↔ e ∈ F ∩ L := by
    intro F
    simp [he]
  have hf' : ∀ F : Finset E, f ∈ F ↔ f ∈ F ∩ L := by
    intro F
    simp [hf]
  have hef' : ∀ F : Finset E,
      (e ∈ F ∧ f ∈ F) ↔ (e ∈ F ∩ L ∧ f ∈ F ∩ L) := by
    intro F
    exact and_congr (he' F) (hf' F)
  unfold LargeFugacity.cov covOn
  rw [prob_eq_probOn_left G hLR hsep hcover w hw _ hef',
    prob_eq_probOn_left G hLR hsep hcover w hw _ he',
    prob_eq_probOn_left G hLR hsep hcover w hw _ hf']

end FiniteLabels

end LargeFugacity.ForestFactor
