module

public import ForestCorrelations.Matrix.ForestMerge
public import ForestCorrelations.Forest.Positive
public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Component grading of a labelled forest

The number of connectivity components, including isolated vertices, grades
the forest polynomial.  Its normalized constant coefficient is the weighted
spanning-tree sum.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.ForestGrade

open ForestCorrelations

universe u v

variable {V : Type u} {E : Type v}

/-- Empty connectivity is equality, including when the vertex type is empty. -/
private theorem conn_empty {G : Network V E} {x y : V} :
    Conn G (∅ : Finset E) x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => simp at h
    | refl x => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact conn_refl G ∅ x

/-- Component count after inserting a forest edge drops by exactly one. -/
private theorem card_components_insert [Fintype V] (G : Network V E) (F : Finset E)
    (e : E) (he : e ∉ F) (hF : IsForest G (insert e F)) :
    Fintype.card (Component G (insert e F)) + 1 = Fintype.card (Component G F) := by
  obtain ⟨-, hsep⟩ := (isForest_insert_iff G he).mp hF
  have hpos : 0 < Fintype.card (Component G F) :=
    Fintype.card_pos_iff.mpr ⟨componentOf G F (G.src e)⟩
  let _ : Fintype (MergedComponent G F e) := Subtype.fintype _
  rw [Fintype.card_congr (componentAfterInsertEquiv G F e hsep)]
  have hmerged : Fintype.card (MergedComponent G F e) =
      Fintype.card (Component G F) - 1 := by
    simpa only [MergedComponent, Fintype.card_subtype_eq] using
      (Fintype.card_subtype_compl (fun C : Component G F =>
        C = componentOf G F (G.dst e)))
  rw [hmerged]
  omega

/-- A forest on a finite vertex carrier satisfies `k(F) + |F| = |V|`.
In particular, the empty forest on the empty carrier has both sides zero. -/
theorem card_components_add_card [Fintype V] (G : Network V E) (F : Finset E)
    (hF : IsForest G F) :
    Fintype.card (Component G F) + F.card = Fintype.card V := by
  induction F using Finset.induction_on with
  | empty =>
      have hcard : Fintype.card (Component G (∅ : Finset E)) = Fintype.card V :=
        (Fintype.card_congr (Equiv.ofBijective (componentOf G ∅) ⟨fun x y hxy =>
          conn_empty.mp ((componentOf_eq_iff G ∅).mp hxy), componentOf_surjective G ∅⟩)).symm
      simpa using hcard
  | @insert e F he ih =>
      have h := (isForest_insert_iff G he).mp hF
      have hrec := ih h.1
      have hinsert := card_components_insert G F e he hF
      rw [Finset.card_insert_of_notMem he]
      omega

/-- A finite selected-label graph is connected exactly when its component
quotient has one element. -/
theorem connected_iff_card_components [Fintype V] [Nonempty V]
    (G : Network V E) (F : Finset E) :
    (∀ x y, Conn G F x y) ↔ Fintype.card (Component G F) = 1 := by
  constructor
  · intro hconn
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨componentOf G F (Classical.arbitrary V), ?_⟩
    intro C
    obtain ⟨x, rfl⟩ := componentOf_surjective G F C
    exact (componentOf_eq_iff G F).mpr (hconn _ _)
  · intro hcard x y
    obtain ⟨C, hC⟩ := Fintype.card_eq_one_iff.mp hcard
    exact (componentOf_eq_iff G F).mp ((hC _).trans (hC _).symm)

/-- Among forests on a nonempty carrier, having `|V| - 1` labels is
equivalent to being connected, hence to being a spanning tree. -/
theorem card_eq_pred_iff_connected [Fintype V] [Nonempty V]
    (G : Network V E) (F : Finset E) (hF : IsForest G F) :
    F.card = Fintype.card V - 1 ↔ ∀ x y, Conn G F x y := by
  rw [connected_iff_card_components]
  have hcard := card_components_add_card G F hF
  have hV : 0 < Fintype.card V := Fintype.card_pos
  omega

/-- The spanning-tree characterization, with forestness kept explicitly on
both sides so that no assertion is made about arbitrary label sets. -/
theorem forest_card_eq_pred_iff_spanning_tree [Fintype V] [Nonempty V]
    (G : Network V E) (F : Finset E) :
    IsForest G F ∧ F.card = Fintype.card V - 1 ↔
      IsForest G F ∧ ∀ x y, Conn G F x y := by
  by_cases hF : IsForest G F
  · simp only [hF, true_and]
    exact card_eq_pred_iff_connected G F hF
  · simp [hF]

/-- A connected finite network has a spanning tree in the labelled sense. -/
theorem exists_spanning_tree [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (hG : ∀ x y, Conn G Finset.univ x y) :
    ∃ F : Finset E, IsForest G F ∧ ∀ x y, Conn G F x y := by
  obtain ⟨F, -, hF, hEq⟩ := exists_spanning_forest G (Finset.univ : Finset E)
  exact ⟨F, hF, fun x y => (hEq x y).mpr (hG x y)⟩

/-- The normalized real forest polynomial
`P = Σ_F w^F X^(k(F)-1)`. -/
def normalizedForestPolynomial [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) : Polynomial ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
    Polynomial.C (∏ e ∈ F, w e) *
      Polynomial.X ^ (Fintype.card (Component G F) - 1)

/-- The total weight of labelled spanning trees. -/
def weightedTreeSum [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter
    (fun F => IsForest G F ∧ ∀ x y, Conn G F x y), ∏ e ∈ F, w e

/-- On a nonempty carrier, the constant coefficient of the normalized forest
polynomial is exactly the weighted spanning-tree sum. -/
theorem coeff_zero_normalizedForestPolynomial [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) :
    (normalizedForestPolynomial G w).coeff 0 = weightedTreeSum G w := by
  unfold normalizedForestPolynomial weightedTreeSum
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hF : IsForest G F
  · by_cases hconn : ∀ x y, Conn G F x y
    · have hcard : Fintype.card (Component G F) = 1 :=
        (connected_iff_card_components G F).mp hconn
      simp [hF, hconn, hcard]
    · have hcard : Fintype.card (Component G F) ≠ 1 := by
        intro heq
        exact hconn ((connected_iff_card_components G F).mpr heq)
      have hpos : 0 < Fintype.card (Component G F) :=
        Fintype.card_pos_iff.mpr ⟨componentOf G F (Classical.arbitrary V)⟩
      simp [hF, hconn, show (0 : ℕ) ≠ Fintype.card (Component G F) - 1 by omega]
  · simp [hF]

/-- Positive weights give the weighted spanning-tree sum a strictly positive
value on every nonempty connected finite network. -/
theorem weightedTreeSum_pos [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hG : ∀ x y, Conn G Finset.univ x y) : 0 < weightedTreeSum G w := by
  obtain ⟨F, hF, hconn⟩ := exists_spanning_tree G hG
  unfold weightedTreeSum
  apply Finset.sum_pos'
  · intro S _
    exact Finset.prod_nonneg fun e _ => (hw e).le
  · exact ⟨F, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hF, hconn⟩,
      Finset.prod_pos fun e _ => hw e⟩

/-- The normalized forest polynomial has strictly positive constant
coefficient for positive weights on a nonempty connected network. -/
theorem coeff_zero_normalizedForestPolynomial_pos [Fintype V] [Fintype E] [Nonempty V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (hG : ∀ x y, Conn G Finset.univ x y) :
    0 < (normalizedForestPolynomial G w).coeff 0 := by
  rw [coeff_zero_normalizedForestPolynomial]
  exact weightedTreeSum_pos G w hw hG

end LargeFugacity.ForestGrade

end
