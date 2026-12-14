module

public import LargeFugacity.ForestFactor
public import ForestCorrelations.Forest.Contract
import Mathlib.Tactic

/-!
# Replacing a label by a fresh weighted path

The path identities in this file keep the full path separate from all its
proper subsets.  This is the combinatorial input to the effective weight in
`large_fugacity.tex`, label `lem:core`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.EffectivePath

open ForestCorrelations

/-- The loopless labelled path with `l` edges and `l + 1` vertices. -/
def pathNetwork (l : ℕ) : Network (Fin (l + 1)) (Fin l) where
  src i := i.castSucc
  dst i := i.succ
  loopless _ := Fin.castSucc_lt_succ.ne

/-- Connectivity in a selected subset of a path uses every label on each
traversed interval. -/
theorem mem_of_conn_path {l : ℕ} {F : Finset (Fin l)} {x y : Fin (l + 1)}
    (h : Conn (pathNetwork l) F x y) {i : Fin l}
    (hlo : min x.val y.val ≤ i.val) (hhi : i.val < max x.val y.val) : i ∈ F := by
  induction h generalizing i with
  | rel a b h =>
      obtain ⟨j, hj, hlink⟩ := h
      rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
      · change j.castSucc = a at hs
        change j.succ = b at hd
        subst a
        subst b
        have hij : i = j := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ] at hlo hhi
          omega
        simpa [hij] using hj
      · change j.castSucc = b at hs
        change j.succ = a at hd
        subst a
        subst b
        have hij : i = j := by
          apply Fin.ext
          simp only [Fin.val_castSucc, Fin.val_succ] at hlo hhi
          omega
        simpa [hij] using hj
  | refl x =>
      simp only [min_self, max_self] at hlo hhi
      omega
  | symm x y _ ih =>
      apply ih
      · rwa [min_comm]
      · rwa [max_comm]
  | trans x y z _ _ ihx ihy =>
      by_cases hi : min x.val y.val ≤ i.val ∧ i.val < max x.val y.val
      · exact ihx hi.1 hi.2
      · apply ihy <;> omega

/-- Every subset of a simple path is a forest. -/
theorem isForest_path {l : ℕ} (F : Finset (Fin l)) : IsForest (pathNetwork l) F := by
  classical
  intro i hi hconn
  have hmem := mem_of_conn_path (x := (pathNetwork l).src i)
    (y := (pathNetwork l).dst i) hconn (i := i)
    (by simp [pathNetwork]) (by simp [pathNetwork])
  exact ((@Finset.mem_erase (Fin l) (Classical.decEq (Fin l)) i i F).mp hmem).1 rfl

/-- The total weight of all subsets of a constant-weight path is `(1 + t)^l`. -/
theorem massOn_path (l : ℕ) (t : ℝ) :
    massOn (pathNetwork l) (fun _ => t) Finset.univ (fun _ => True) = (1 + t) ^ l := by
  simp only [massOn, isForest_path, true_and, ↓reduceIte]
  rw [← Finset.prod_one_add]
  simp

/-- The full-path sector has weight `t^l`. -/
theorem massOn_path_full (l : ℕ) (t : ℝ) :
    massOn (pathNetwork l) (fun _ => t) Finset.univ (fun F => F = Finset.univ) = t ^ l := by
  classical
  simp [massOn, isForest_path]

/-- The proper-path sector has weight `(1 + t)^l - t^l`. -/
theorem massOn_path_proper (l : ℕ) (t : ℝ) :
    massOn (pathNetwork l) (fun _ => t) Finset.univ (fun F => F ≠ Finset.univ) =
      (1 + t) ^ l - t ^ l := by
  classical
  calc
    massOn (pathNetwork l) (fun _ => t) Finset.univ (fun F => F ≠ Finset.univ) =
        massOn (pathNetwork l) (fun _ => t) Finset.univ (fun _ => True) -
          massOn (pathNetwork l) (fun _ => t) Finset.univ (fun F => F = Finset.univ) := by
      unfold massOn
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro F _
      by_cases hF : F = Finset.univ <;> simp [hF, isForest_path]
    _ = (1 + t) ^ l - t ^ l := by rw [massOn_path, massOn_path_full]

/-- The total path weight is the sum of its proper and full sectors. -/
theorem path_weight_decomposition (l : ℕ) (t : ℝ) :
    (1 + t) ^ l = ((1 + t) ^ l - t ^ l) + t ^ l := by ring

/-- The proper-path normalizing factor. -/
def properPathWeight (l : ℕ) (t : ℝ) : ℝ := (1 + t) ^ l - t ^ l

/-- The effective weight of the label represented by a fresh path. -/
def effectiveWeight (l : ℕ) (t : ℝ) : ℝ := t ^ l / properPathWeight l t

/-- Multiplication by the proper-path sum turns the effective weight back into
exactly the full-path weight, under the necessary nonzero normalization. -/
theorem properPathWeight_mul_effectiveWeight {l : ℕ} {t : ℝ}
    (h : properPathWeight l t ≠ 0) : properPathWeight l t * effectiveWeight l t = t ^ l := by
  rw [effectiveWeight, mul_div_cancel₀ _ h]

/-- The effective weight is the manuscript's ratio
`p^l / (1 - p^l)` for `p = t / (1 + t)`. -/
theorem effectiveWeight_eq_p_ratio {l : ℕ} {t : ℝ} (ht : 1 + t ≠ 0) :
    effectiveWeight l t = (t / (1 + t)) ^ l / (1 - (t / (1 + t)) ^ l) := by
  rw [effectiveWeight, properPathWeight, div_pow]
  field_simp

/-- Proper subsets of the path labels, weighted by cardinality. -/
theorem sum_proper_path_weights (l : ℕ) (t : ℝ) :
    (∑ Q ∈ (Finset.univ : Finset (Fin l)).powerset,
      if Q ≠ Finset.univ then t ^ Q.card else 0) = properPathWeight l t := by
  simpa [massOn, isForest_path, properPathWeight] using massOn_path_proper l t

/-- The original labels other than `g`, retained as the left summand. -/
def oldLabels {E : Type} [Fintype E] {l : ℕ} (g : E) : Finset (E ⊕ Fin l) :=
  (Finset.univ.erase g).image Sum.inl

/-- The fresh labels of a path of length `l`. -/
def freshPathLabels {E : Type} [Fintype E] (l : ℕ) : Finset (E ⊕ Fin l) :=
  Finset.univ.image Sum.inr

/-- The old-label coordinates of a selected subset. -/
def oldPart {E : Type} [Fintype E] {l : ℕ} (F : Finset (E ⊕ Fin l)) : Finset E :=
  Finset.univ.filter fun e => Sum.inl e ∈ F

/-- The fresh-path coordinates of a selected subset. -/
def pathPart {E : Type} [Fintype E] {l : ℕ} (F : Finset (E ⊕ Fin l)) : Finset (Fin l) :=
  Finset.univ.filter fun i => Sum.inr i ∈ F

private theorem oldPart_image_union {E : Type} [Fintype E] {l : ℕ}
    (A : Finset E) (Q : Finset (Fin l)) :
    oldPart (A.image Sum.inl ∪ Q.image Sum.inr) = A := by
  ext e
  simp [oldPart]

private theorem pathPart_image_union {E : Type} [Fintype E] {l : ℕ}
    (A : Finset E) (Q : Finset (Fin l)) :
    pathPart (A.image Sum.inl ∪ Q.image Sum.inr) = Q := by
  ext i
  simp [pathPart]

private theorem image_oldPart_union_image_pathPart {E : Type} [Fintype E] {l : ℕ}
    {F : Finset (E ⊕ Fin l)} :
    (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr = F := by
  ext x
  rcases x with e | i <;> simp [oldPart, pathPart]

private theorem oldPart_subset_erase {E : Type} [Fintype E] {g : E} {l : ℕ}
    {F : Finset (E ⊕ Fin l)} (hF : F ⊆ oldLabels g ∪ freshPathLabels l) :
    oldPart F ⊆ Finset.univ.erase g := by
  intro e he
  have heF : Sum.inl e ∈ F := (Finset.mem_filter.mp he).2
  have he' := hF heF
  simp only [oldLabels, freshPathLabels, Finset.mem_union, Finset.mem_image] at he'
  rcases he' with ⟨a, ha, hae⟩ | ⟨i, _, h⟩
  · cases hae
    exact ha
  · contradiction

private theorem prod_image_union {E : Type} [Fintype E] {l : ℕ}
    (w : E → ℝ)
    (wh : E ⊕ Fin l → ℝ) (t : ℝ) (g : E)
    (hwold : ∀ e, e ≠ g → wh (Sum.inl e) = w e) (hwpath : ∀ i, wh (Sum.inr i) = t)
    (A : Finset E) (Q : Finset (Fin l)) (hA : A ⊆ Finset.univ.erase g) :
    (∏ x ∈ A.image Sum.inl ∪ Q.image Sum.inr, wh x) =
      (∏ e ∈ A, w e) * t ^ Q.card := by
  have hd : Disjoint (A.image Sum.inl) (Q.image Sum.inr) := by
    simp [Finset.disjoint_left]
  rw [Finset.prod_union hd]
  congr 1
  · rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro e he
      exact hwold e (Finset.mem_erase.mp (hA he)).1
    · intro a _ b _ hab
      exact Sum.inl.inj hab
  · rw [Finset.prod_image]
    · simp [hwpath]
    · intro a _ b _ hab
      exact Sum.inr.inj hab

/-- With positive proper-path mass, the original label weight is exactly the
effective path weight required by the replacement theorem. -/
theorem effectiveWeight_replacement {E : Type} [Fintype E]
    (w : E → ℝ) (g : E) {l : ℕ} (t : ℝ) (h : properPathWeight l t ≠ 0)
    (hw : w g = effectiveWeight l t) : properPathWeight l t * w g = t ^ l := by
  rw [hw, properPathWeight_mul_effectiveWeight h]

end LargeFugacity.EffectivePath
