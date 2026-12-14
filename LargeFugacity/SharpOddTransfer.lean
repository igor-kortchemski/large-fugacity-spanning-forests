module

public import LargeFugacity.SharpOdd
public import LargeFugacity.LayerTransferIteration
import Mathlib.Tactic

/-! The two-edge parallel path in `ex:layers` and sharpness at odd orders. -/

set_option autoImplicit false

public section

noncomputable section

namespace LargeFugacity.SharpOddTransfer

open ForestCorrelations LayerTransfer SharpGeometry SharpOdd
open EffectivePath
open scoped BigOperators Classical

private theorem firstMark_ne_lastMark (k : ℕ) : firstMark k ≠ lastMark k := by
  simp [firstMark, lastMark]

private theorem oddFirstMark_ne_oddLastMark (k : ℕ) : oddFirstMark k ≠ oddLastMark k :=
  fun h => firstMark_ne_lastMark k (oddLabel_injective h)

private def joinLabels {k : ℕ} (A : Finset (LayerEdge k)) (Q : Finset (Fin 2)) :
    Finset (OddLayerEdge k) :=
  A.image Sum.inl ∪ Q.image Sum.inr

private theorem oldPart_joinLabels {k : ℕ} (A : Finset (LayerEdge k)) (Q : Finset (Fin 2)) :
    oldPart (joinLabels A Q) = A := by
  ext e
  simp [oldPart, joinLabels]

private theorem pathPart_joinLabels {k : ℕ} (A : Finset (LayerEdge k)) (Q : Finset (Fin 2)) :
    pathPart (joinLabels A Q) = Q := by
  ext i
  simp [pathPart, joinLabels]

private theorem joinLabels_parts {k : ℕ} (F : Finset (OddLayerEdge k)) :
    joinLabels (oldPart F) (pathPart F) = F := by
  ext e
  rcases e with e | i <;> simp [joinLabels, oldPart, pathPart]

private theorem forest_insert {V E : Type} [d : DecidableEq E] (G : Network V E)
    {A : Finset E} {e : E} (he : e ∉ A) :
    IsForest G (insert e A) ↔ IsForest G A ∧ ¬ Conn G A (G.src e) (G.dst e) := by
  have hd : d = Classical.decEq E := Subsingleton.elim _ _
  cases hd
  exact isForest_insert_iff G he

private theorem forest_replacement_joinLabels (k : ℕ) (A : Finset (LayerEdge k))
    (ha : firstMark k ∉ A) (Q : Finset (Fin 2)) :
    IsForest (PathNetwork.replacementNetwork (layeredNetwork k) (firstMark k) 1)
        (joinLabels A Q) ↔
      IsForest (layeredNetwork k) A ∧
        (Q = Finset.univ → ¬ Conn (layeredNetwork k) A
          ((layeredNetwork k).src (firstMark k)) ((layeredNetwork k).dst (firstMark k))) := by
  convert PathNetwork.isForest_replacement_iff (layeredNetwork k) (firstMark k) A ha Q using 2
  ext x
  rcases x with e | i <;> simp [joinLabels]

private theorem forest_joinLabels (k : ℕ) (A : Finset (LayerEdge k)) (Q : Finset (Fin 2)) :
    IsForest (oddLayeredNetwork k) (joinLabels A Q) ↔
      IsForest (layeredNetwork k) A ∧
        (Q = Finset.univ → ¬ Conn (layeredNetwork k) A
          ((layeredNetwork k).src (firstMark k)) ((layeredNetwork k).dst (firstMark k))) := by
  by_cases ha : firstMark k ∈ A
  · let B := A.erase (firstMark k)
    have hB : firstMark k ∉ B := Finset.notMem_erase _ _
    have hBA : insert (firstMark k) B = A := Finset.insert_erase ha
    have hjoin : insert (oddFirstMark k) (joinLabels B Q) = joinLabels A Q := by
      ext e
      rcases e with e | i
      · simp [joinLabels, oddFirstMark, oddLabel, ← hBA]
      · simp [joinLabels, oddFirstMark, oddLabel]
    have hnot : oddFirstMark k ∉ joinLabels B Q := by
      simp [joinLabels, oddFirstMark, oddLabel, hB]
    rw [← hjoin, forest_insert _ hnot]
    by_cases hQ : Q = Finset.univ
    · subst Q
      have hpath : Conn (oddLayeredNetwork k) (joinLabels B Finset.univ)
          ((oddLayeredNetwork k).src (oddFirstMark k))
          ((oddLayeredNetwork k).dst (oddFirstMark k)) := by
        exact conn_trans _ (y := Sum.inr ())
          (conn_of_mem _ (e := Sum.inr 0) (by simp [joinLabels]))
          (conn_of_mem _ (e := Sum.inr 1) (by simp [joinLabels]))
      simp [hpath, conn_of_mem (layeredNetwork k) ha]
    · have hconn := conn_odd_proper_fresh_iff k B hQ
      change Conn (oddLayeredNetwork k) (joinLabels B Q)
          ((oddLayeredNetwork k).src (oddFirstMark k))
          ((oddLayeredNetwork k).dst (oddFirstMark k)) ↔ _ at hconn
      have hforest : IsForest (oddLayeredNetwork k) (joinLabels B Q) ↔
          IsForest (layeredNetwork k) B := by
        rw [isForest_odd_eq_replacement]
        simpa [hQ] using forest_replacement_joinLabels k B hB Q
      have hAforest := forest_insert (layeredNetwork k) hB
      rw [hBA] at hAforest
      rw [hconn, hforest, hAforest]
      simp [hQ]
  · rw [isForest_odd_eq_replacement]
    exact forest_replacement_joinLabels k A ha Q

private theorem freshSectorSum (k : ℕ) (w : LayerEdge k → ℝ) (t : ℝ)
    (P : Finset (LayerEdge k) → Prop) (A : Finset (LayerEdge k)) :
    (∑ Q ∈ (Finset.univ : Finset (Fin 2)).powerset,
      if IsForest (oddLayeredNetwork k) (joinLabels A Q) ∧ P A
      then ∏ e ∈ joinLabels A Q, PathNetwork.replacementWeights w t e else 0) =
    (1 + 2 * t) * (if IsForest (layeredNetwork k) A ∧ P A
      then ∏ e ∈ A, w e else 0) +
    t ^ 2 * (if (IsForest (layeredNetwork k) A ∧ P A) ∧
        ¬ Conn (layeredNetwork k) A ((layeredNetwork k).src (firstMark k))
          ((layeredNetwork k).dst (firstMark k))
      then ∏ e ∈ A, w e else 0) := by
  have hprod (Q : Finset (Fin 2)) :
      (∏ e ∈ joinLabels A Q, PathNetwork.replacementWeights w t e) =
        (∏ e ∈ A, w e) * t ^ Q.card := by
    unfold joinLabels
    convert prod_replacement_weights w t A Q using 2
    ext x
    rcases x with e | i <;> simp
  simp_rw [forest_joinLabels, hprod]
  rw [sum_two_edge_powerset]
  have h0 : (∅ : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h1 : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have h2 : ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
  have hfull : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  simp only [h0, h1, h2, hfull, false_implies, and_true, true_implies, Finset.card_empty,
    Finset.card_singleton, Finset.card_univ, Fintype.card_fin, pow_zero, pow_one]
  by_cases hF : IsForest (layeredNetwork k) A <;>
    by_cases hP : P A <;>
    by_cases hc : Conn (layeredNetwork k) A ((layeredNetwork k).src (firstMark k))
      ((layeredNetwork k).dst (firstMark k)) <;>
    simp [hF, hP, hc] <;> ring

-- Replace the full selected path by a single old mark of weight one.
private theorem fullSectorSum (k : ℕ) (w : LayerEdge k → ℝ)
    (P : Finset (LayerEdge k) → Prop) :
    (∑ A ∈ (Finset.univ : Finset (LayerEdge k)).powerset,
      if (IsForest (layeredNetwork k) A ∧ P A) ∧
          ¬ Conn (layeredNetwork k) A ((layeredNetwork k).src (firstMark k))
            ((layeredNetwork k).dst (firstMark k))
      then ∏ e ∈ A, w e else 0) =
    mass (layeredNetwork k) (Function.update w (firstMark k) 1)
      (fun F => firstMark k ∈ F ∧ P (F.erase (firstMark k))) := by
  rw [← Finset.sum_filter]
  unfold mass
  refine Finset.sum_bij' (fun A _ => insert (firstMark k) A)
    (fun F _ => F.erase (firstMark k)) ?_ ?_ ?_ ?_ ?_
  · intro A hA
    obtain ⟨_, ⟨hF, hP⟩, hsep⟩ := Finset.mem_filter.mp hA
    have he : firstMark k ∉ A := fun he => hsep (conn_of_mem _ he)
    have hforest := (forest_insert (layeredNetwork k) he).2 ⟨hF, hsep⟩
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_insert_self, Finset.erase_insert he]
    exact ⟨hforest, hP⟩
  · intro F hF
    simp only [Finset.mem_filter] at hF
    obtain ⟨_, hForest, he, hP⟩ := hF
    have hInsert : insert (firstMark k) (F.erase (firstMark k)) = F :=
      Finset.insert_erase he
    have h := forest_insert (layeredNetwork k) (Finset.notMem_erase (firstMark k) F)
    rw [hInsert] at h
    obtain ⟨hOld, hSep⟩ := h.mp hForest
    simp [hOld, hSep, hP]
  · intro A hA
    have he : firstMark k ∉ A := fun he =>
      (Finset.mem_filter.mp hA).2.2 (conn_of_mem _ he)
    exact Finset.erase_insert he
  · intro F hF
    simp only [Finset.mem_filter] at hF
    exact Finset.insert_erase hF.2.2.1
  · intro A hA
    have he : firstMark k ∉ A := fun he =>
      (Finset.mem_filter.mp hA).2.2 (conn_of_mem _ he)
    rw [Finset.prod_insert he, Function.update_self, one_mul]
    apply Finset.prod_congr rfl
    intro e heA
    have hne : e ≠ firstMark k := by
      rintro rfl
      exact he heA
    exact (Function.update_of_ne hne _ _).symm

private theorem mass_odd_oldPart (k : ℕ) (w : LayerEdge k → ℝ) (t : ℝ)
    (P : Finset (LayerEdge k) → Prop) :
    mass (oddLayeredNetwork k) (PathNetwork.replacementWeights w t) (fun F => P (oldPart F)) =
      (1 + 2 * t) * mass (layeredNetwork k) w P +
        t ^ 2 * mass (layeredNetwork k) (Function.update w (firstMark k) 1)
          (fun F => firstMark k ∈ F ∧ P (F.erase (firstMark k))) := by
  calc
    _ = ∑ A ∈ (Finset.univ : Finset (LayerEdge k)).powerset,
        ∑ Q ∈ (Finset.univ : Finset (Fin 2)).powerset,
          if IsForest (oddLayeredNetwork k) (joinLabels A Q) ∧ P A
          then ∏ e ∈ joinLabels A Q, PathNetwork.replacementWeights w t e else 0 := by
      rw [mass, Finset.sum_filter, ← Finset.sum_product']
      refine Finset.sum_bij' (fun F _ => (oldPart F, pathPart F))
        (fun AQ _ => joinLabels AQ.1 AQ.2) ?_ ?_ ?_ ?_ ?_
      · intro F _
        simp
      · intro AQ _
        simp
      · intro F _
        exact joinLabels_parts F
      · intro AQ _
        exact Prod.ext (oldPart_joinLabels AQ.1 AQ.2) (pathPart_joinLabels AQ.1 AQ.2)
      · intro F _
        rw [joinLabels_parts]
    _ = _ := by
      simp_rw [freshSectorSum, Finset.sum_add_distrib, ← Finset.mul_sum,
        fullSectorSum k w P]
      simp only [mass, Finset.sum_filter]

/-- The partition function in `ex:layers` acquires the proper-path factor
and a full-path term weighted by the derivative at the first mark. -/
theorem partitionFunction_oddLayeredNetwork (k : ℕ) (w : LayerEdge k → ℝ) (t : ℝ) :
    mass (oddLayeredNetwork k) (PathNetwork.replacementWeights w t) (fun _ => True) =
      (1 + 2 * t) * mass (layeredNetwork k) w (fun _ => True) +
        t ^ 2 * (ForestReflection.fugacityPartitionWeightDerivative
          (layeredNetwork k) w (firstMark k)).eval 1 := by
  rw [ForestReflection.fugacityPartitionWeightDerivative_eval_one]
  have h : @Function.update (LayerEdge k) (fun _ => ℝ) (Classical.decEq (LayerEdge k))
      w (firstMark k) 1 = Function.update w (firstMark k) 1 := by
    have hi : Classical.decEq (LayerEdge k) = (inferInstance : DecidableEq (LayerEdge k)) :=
      Subsingleton.elim _ _
    rw [hi]
  rw [h]
  simpa only [and_true] using mass_odd_oldPart k w t (fun _ => True)

private def unitMarks {E : Type} (e f : E) (t : ℝ) (g : E) : ℝ :=
  if g = e ∨ g = f then 1 else t

private theorem update_eq_unitMarks {E : Type} (d₁ d₂ : DecidableEq E) (e f : E) (t : ℝ) :
    @Function.update E (fun _ => ℝ) d₂
      (@Function.update E (fun _ => ℝ) d₁ (fun _ => t) e 1) f 1 = unitMarks e f t := by
  funext g
  by_cases hf : g = f
  · subst g
    simp [unitMarks]
  · by_cases he : g = e
    · subst g
      simp [Function.update_of_ne hf, unitMarks]
    · simp [unitMarks, hf, he]

private theorem replacementWeights_unitMarks (k : ℕ) (t : ℝ) :
    PathNetwork.replacementWeights (unitMarks (firstMark k) (lastMark k) t) t =
      unitMarks (oddFirstMark k) (oddLastMark k) t := by
  funext e
  rcases e with e | i <;>
    simp [PathNetwork.replacementWeights, unitMarks, oddFirstMark, oddLastMark, oddLabel]

private theorem mass_odd_without_first (k : ℕ) (t : ℝ) (P : Finset (LayerEdge k) → Prop)
    (hErase : ∀ F, P (F.erase (firstMark k)) ↔ P F) :
    let w := unitMarks (firstMark k) (lastMark k) t
    let w' := unitMarks (oddFirstMark k) (oddLastMark k) t
    mass (oddLayeredNetwork k) w' (fun F => oddFirstMark k ∉ F ∧ P (oldPart F)) =
      (1 + 2 * t) * mass (layeredNetwork k) w (fun F => firstMark k ∉ F ∧ P F) +
        t ^ 2 * mass (layeredNetwork k) w (fun F => firstMark k ∈ F ∧ P F) := by
  dsimp only
  have hw : unitMarks (firstMark k) (lastMark k) t (firstMark k) = 1 := by simp [unitMarks]
  have h := mass_odd_oldPart k (unitMarks (firstMark k) (lastMark k) t) t
    (fun F => firstMark k ∉ F ∧ P F)
  rw [replacementWeights_unitMarks, Function.update_eq_self_iff.mpr hw.symm] at h
  simp only [oldPart, Finset.mem_filter, Finset.mem_univ, oddFirstMark, oddLabel,
    Finset.notMem_erase, not_false_eq_true, true_and, hErase] at h ⊢
  exact h

private theorem mass_odd_with_first (k : ℕ) (t : ℝ) (P : Finset (LayerEdge k) → Prop) :
    mass (oddLayeredNetwork k) (unitMarks (oddFirstMark k) (oddLastMark k) t)
        (fun F => oddFirstMark k ∈ F ∧ P (oldPart F)) =
      (1 + 2 * t) * mass (layeredNetwork k) (unitMarks (firstMark k) (lastMark k) t)
        (fun F => firstMark k ∈ F ∧ P F) := by
  have hw : unitMarks (firstMark k) (lastMark k) t (firstMark k) = 1 := by simp [unitMarks]
  have h := mass_odd_oldPart k (unitMarks (firstMark k) (lastMark k) t) t
    (fun F => firstMark k ∈ F ∧ P F)
  rw [replacementWeights_unitMarks, Function.update_eq_self_iff.mpr hw.symm] at h
  have hzero : mass (layeredNetwork k) (unitMarks (firstMark k) (lastMark k) t)
      (fun F => firstMark k ∈ F ∧ firstMark k ∈ F.erase (firstMark k) ∧
        P (F.erase (firstMark k))) = 0 := by
    simp [mass]
  rw [hzero, mul_zero, add_zero] at h
  simpa only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and, oddFirstMark, oddLabel]
    using h

/-- Adding the two-edge path multiplies the cernay polynomial by `(1 + 2X)^2`. -/
theorem cernayPolynomial_oddLayeredNetwork (k : ℕ) :
    ForestReflection.cernayPolynomial (oddLayeredNetwork k) (fun _ => 1)
      (oddFirstMark k) (oddLastMark k) =
        (1 + Polynomial.C 2 * Polynomial.X) ^ 2 *
          ForestReflection.cernayPolynomial (layeredNetwork k) (fun _ => 1)
            (firstMark k) (lastMark k) := by
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_C, Polynomial.eval_X]
  rw [ForestReflection.cernayPolynomial_eval_smul _ _ (oddFirstMark_ne_oddLastMark k),
    ForestReflection.cernayPolynomial_eval_smul _ _ (firstMark_ne_lastMark k)]
  simp only [mul_one]
  rw [CovarianceBridge.cernayPolynomial_eval_one_eq_rayleigh _ _ (oddFirstMark_ne_oddLastMark k),
    CovarianceBridge.cernayPolynomial_eval_one_eq_rayleigh _ _ (firstMark_ne_lastMark k)]
  simp only [update_eq_unitMarks]
  have hnot (F : Finset (LayerEdge k)) :
      lastMark k ∉ F.erase (firstMark k) ↔ lastMark k ∉ F := by
    simp [Finset.mem_erase, (firstMark_ne_lastMark k).symm]
  have hmem (F : Finset (LayerEdge k)) :
      lastMark k ∈ F.erase (firstMark k) ↔ lastMark k ∈ F := by
    simp [Finset.mem_erase, (firstMark_ne_lastMark k).symm]
  have hA := mass_odd_without_first k t (fun F => lastMark k ∉ F) hnot
  have hB := mass_odd_with_first k t (fun F => lastMark k ∉ F)
  have hC := mass_odd_without_first k t (fun F => lastMark k ∈ F) hmem
  have hD := mass_odd_with_first k t (fun F => lastMark k ∈ F)
  simp only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and, oddLastMark, oddLabel]
    at hA hB hC hD
  exact rayleigh_sub_of_two_edge_sectors hA hB hC hD

/-- Reflection accounts for the two additional degrees in the fixed bound. -/
theorem rayleighNumerator_oddLayeredNetwork (k : ℕ) :
    ForestReflection.rayleighNumerator (oddLayeredNetwork k) (fun _ => 1)
      (oddFirstMark k) (oddLastMark k) =
        (Polynomial.X + Polynomial.C 2) ^ 2 *
          ForestReflection.rayleighNumerator (layeredNetwork k) (fun _ => 1)
            (firstMark k) (lastMark k) := by
  open Polynomial in
  let L : Polynomial ℝ := 1 + C 2 * X
  have hL : L.natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    simp [natDegree_C_mul_X 2 (by norm_num : (2 : ℝ) ≠ 0)]
  have hrefL : reflect 1 L = X + C 2 := by
    simp [L, reflect_add, reflect_C_mul]
  have hbound :
      2 * Fintype.card (OddLayerVertex k) - 4 = 2 + (2 * Fintype.card (LayerVertex k) - 4) := by
    simp [LayerVertex]
    omega
  rw [← ForestReflection.reflect_cernayPolynomial _ _ (oddFirstMark_ne_oddLastMark k),
    cernayPolynomial_oddLayeredNetwork, hbound,
    ← ForestReflection.reflect_cernayPolynomial _ _ (firstMark_ne_lastMark k)]
  change reflect _ (L ^ 2 * _) = _
  rw [reflect_mul _ _ (natDegree_pow_le_of_le 2 hL)
      (ForestReflection.natDegree_cernayPolynomial_le _ _ (firstMark_ne_lastMark k))]
  congr 1
  rw [pow_two, show 2 = 1 + 1 by rfl, reflect_mul _ _ hL hL, hrefL]
  ring

private theorem firstGrade_oddLayeredNetwork (k : ℕ) :
    (∀ d < k, (ForestReflection.rayleighNumerator (oddLayeredNetwork k) (fun _ => 1)
      (oddFirstMark k) (oddLastMark k)).coeff d = 0) ∧
    0 < (ForestReflection.rayleighNumerator (oddLayeredNetwork k) (fun _ => 1)
      (oddFirstMark k) (oddLastMark k)).coeff k := by
  rcases LayerTransferIteration.rayleighNumerator_first_grade k with ⟨hgrade, hpos⟩
  rcases CovarianceBridge.exists_X_pow_mul_of_coeff_eq_zero hgrade with ⟨Q, hQ⟩
  rw [hQ] at hpos
  rw [rayleighNumerator_oddLayeredNetwork, hQ, mul_left_comm]
  constructor
  · intro d hd
    rw [Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le_of_lt hd]
  · have hc (p : Polynomial ℝ) : (Polynomial.X ^ k * p).coeff k = p.coeff 0 := by
      simpa only [Nat.zero_add] using Polynomial.coeff_X_pow_mul p k 0
    rw [hc] at hpos
    rw [hc, Polynomial.mul_coeff_zero]
    have hfactor : (((Polynomial.X : Polynomial ℝ) + Polynomial.C 2) ^ 2).coeff 0 = 4 := by
      norm_num [pow_two, Polynomial.mul_coeff_zero, Polynomial.coeff_add]
    rw [hfactor]
    positivity

private theorem oddLayeredNetwork_connected (k : ℕ) :
    ∀ x y : OddLayerVertex k, Conn (oddLayeredNetwork k) Finset.univ x y := by
  have hOld (x y : LayerVertex k) :
      Conn (oddLayeredNetwork k) Finset.univ (Sum.inl x) (Sum.inl y) :=
    conn_mono _ (Finset.subset_univ _)
      ((conn_odd_old_iff k Finset.univ x y).mpr
        (LayerTransferIteration.layeredNetwork_connected k x y))
  have hExtra : Conn (oddLayeredNetwork k) Finset.univ (Sum.inl (0, 0)) (Sum.inr ()) :=
    conn_of_mem _ (e := Sum.inr 0) (Finset.mem_univ _)
  rintro (x | ⟨⟩) (y | ⟨⟩)
  · exact hOld x y
  · exact conn_trans _ (hOld x (0, 0)) hExtra
  · exact conn_trans _ (conn_symm _ hExtra) (hOld (0, 0) y)
  · exact conn_refl _ _ _

/-- Unit-weight decay for the graph with the additional vertex. -/
theorem oddLayeredNetwork_unit_decay (k : ℕ) :
    Decay (oddLayeredNetwork k) (fun _ => 1) (oddFirstMark k) (oddLastMark k) k := by
  obtain ⟨hgrade, hpos⟩ := firstGrade_oddLayeredNetwork k
  exact CovarianceBridge.decay_of_first_grade_of_connected
    (oddLayeredNetwork k) (oddLayeredNetwork_connected k) (fun _ => 1)
    (fun _ => zero_lt_one) (oddFirstMark_ne_oddLastMark k) hgrade hpos

/-- Sharpness at every odd block order in `ex:layers`. -/
theorem sharpness_odd_orders :
    ∀ n : ℕ, 3 ≤ n → n % 2 = 1 →
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
        (G : ForestCorrelations.Network V E) (e f : E),
        e ≠ f ∧ LargeFugacity.CommonCycle G e f ∧ LargeFugacity.blockOrder G e = n ∧
          LargeFugacity.EndpointDist G e f (n / 2 - 1) ∧
          LargeFugacity.Decay G (fun _ => 1) e f (n / 2 - 1) := by
  intro n hn hodd
  let k := n / 2 - 1
  have horder : 2 * k + 3 = n := by
    dsimp [k]
    omega
  exact ⟨OddLayerVertex k, OddLayerEdge k, inferInstance, inferInstance, oddLayeredNetwork k,
    oddFirstMark k, oddLastMark k, oddFirstMark_ne_oddLastMark k, commonCycle_oddLayeredNetwork k,
    (blockOrder_oddLayeredNetwork k).trans horder, endpointDist_oddLayeredNetwork k,
    oddLayeredNetwork_unit_decay k⟩

/-- The even and odd constructions give the full Roadmap sharpness result. -/
theorem sharpness : LargeFugacity.Sharpness := by
  intro n hn
  by_cases heven : n % 2 = 0
  · exact LayerTransferIteration.sharpness_even_orders n hn heven
  · exact sharpness_odd_orders n (by omega) (by omega)

end LargeFugacity.SharpOddTransfer
