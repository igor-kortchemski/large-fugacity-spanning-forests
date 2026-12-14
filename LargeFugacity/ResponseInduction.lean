module

public import LargeFugacity.ResponseMany
public import LargeFugacity.ResponseCrossBlock
public import LargeFugacity.ResponseOld
public import LargeFugacity.ResponseRoot
public import LargeFugacity.ResponseEdge
public import LargeFugacity.GreenSquare
public import LargeFugacity.WardDifferentiated
public import LargeFugacity.WardAssembly
public import LargeFugacity.FirstVoltage

import Mathlib.Tactic

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace LargeFugacity.ResponseInduction

open ForestCorrelations Matrix Polynomial TrivSqZeroExt
open WardOperator WardSlots ChargeRecursion ChargeSpan Pinned ResponseEdge GreenSquare
open scoped Classical DualNumber

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Network V E) (w : E → ℝ) (o : V) (e : E)

/-- Apply a coefficient homomorphism to both coordinates of a dual number. -/
def dualMap {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) : DualNumber A →+* DualNumber B where
  toFun p := ⟨f p.fst, f p.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by ext <;> simp only [fst_mk, snd_mk, fst_add, snd_add, map_add] <;> rfl
  map_mul' x y := by
    ext <;> simp only [fst_mk, snd_mk, fst_mul, snd_mul, smul_eq_mul,
      op_smul_eq_mul, map_add, map_mul] <;> rfl

local notation "liftDual" => dualMap (Polynomial.C : ℝ →+* ℝ[X])
private def evalDual (z : ℝ) := dualMap (Polynomial.evalRingHom z)

/-- The polynomial numerator of the weight derivative of the exterior quotient. -/
def responsePolynomial (B : Finset (V ⊕ E))
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) : ℝ[X] :=
  ResponseExtension.response G (liftDual ∘ WardWeightVariation.dualWeights w e)
    X B ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual) R

/-- The sum of the determinant variations from the stage-`r` weighted charges. -/
def leadingResponse (r : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) : ℝ :=
  ((families G w o e r).map fun c =>
    c.2 * slotVariation (pinnedGreen G w o) (potential G w o c.1) R).sum

/-- The minimal-family assertion for `prop:response`. -/
def MinimalGrade (r : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V),
    (∀ i, R i ∉ A G w o e r) →
    X ^ (r + 1) ∣ responsePolynomial G w o e (D G w o e r).toFinset R -
      X ^ r * C (leadingResponse G w o e r R)

private theorem eval_responsePolynomial (B : Finset (V ⊕ E))
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) (z : ℝ) :
    (responsePolynomial G w o e B R).eval z =
      ResponseExtension.response G (WardWeightVariation.dualWeights w e) z B
        (pinnedGreen G (WardWeightVariation.dualWeights w e) o) R := by
  let L := pinnedGreen G (WardWeightVariation.dualWeights w e) o
  have hc (p : DualNumber ℝ) : evalDual z (liftDual p) = p := by
    ext <;> exact Polynomial.eval_C
  have hw : evalDual z ∘ (liftDual ∘ WardWeightVariation.dualWeights w e) =
      WardWeightVariation.dualWeights w e := funext fun _ => hc _
  have hK : (L.map liftDual).map (evalDual z) = L := Matrix.ext fun _ _ => hc _
  have hx : evalDual z (inl X : DualNumber ℝ[X]) = algebraMap ℝ ℝ[ε] z := by
    ext
    · exact Polynomial.eval_X
    · exact Polynomial.eval_zero
  have hn {κ : Type} [Fintype κ] [DecidableEq κ] (S : κ → V) :
      evalDual z (numerator G (liftDual ∘ WardWeightVariation.dualWeights w e)
        (inl X) B (L.map liftDual) S) =
      numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z) B L S := by
    rw [WardConstantTerm.map_numerator, hw, hx, hK]
  have hm := hn (fun i : Empty => i.elim)
  unfold responsePolynomial ResponseExtension.response wr
  rw [eval_sub, eval_mul, eval_mul]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· * ·) (congrArg fst hm) (congrArg snd (hn R)))
    (congrArg₂ (· * ·) (congrArg snd hm) (congrArg fst (hn R)))

private theorem responsePolynomial_root [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) :
    responsePolynomial G w o e Finset.univ (fun _ : Unit => o) = 0 := by
  apply Polynomial.funext
  intro z
  rw [eval_responsePolynomial, eval_zero]
  let M := constant G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
    Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o)
  let N := numerator G (WardWeightVariation.dualWeights w e) (algebraMap ℝ ℝ[ε] z)
    Finset.univ (pinnedGreen G (WardWeightVariation.dualWeights w e) o) (fun _ : Unit => o)
  let P := WardWeightVariation.dualNormalizedForestPolynomial G
    (WardWeightVariation.dualWeights w e)
  let T := P.eval (algebraMap ℝ ℝ[ε] 0)
  have ht : T.fst ≠ 0 := by
    have h := ForestGrade.coeff_zero_normalizedForestPolynomial_pos G w hw hconn
    rw [coeff_zero_eq_eval_zero] at h
    -- The first coordinate is the undifferentiated normalized polynomial.
    change (P.eval (algebraMap ℝ ℝ[ε] 0)).fst ≠ 0
    apply ne_of_eq_of_ne _ h.ne'
    unfold P
    simp only [WardWeightVariation.dualNormalizedForestPolynomial,
      ForestGrade.normalizedForestPolynomial, eval_finsetSum, eval_mul, eval_C,
      eval_pow, eval_X, algebraMap_eq_inl, inl_pow, fst_sum, fst_mul, fst_inl]
    congr 1
    ext F
    congr 1
    change (fstHom ℝ ℝ ℝ) (∏ g ∈ F, WardWeightVariation.dualWeights w e g) =
      ∏ g ∈ F, w g
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro g _
    by_cases hg : g = e
    · subst g
      simp [WardWeightVariation.dualWeights, algebraMap_eq_inl]
    · simp [WardWeightVariation.dualWeights, Function.update_of_ne hg, algebraMap_eq_inl]
  have hop := fun u hu => WardAssembly.operatorEvaluation G u o hconn hu
  have hm : T * M = (1 + algebraMap ℝ ℝ[ε] z) * P.eval (algebraMap ℝ ℝ[ε] z) :=
    WardDifferentiated.ward_dual G w o hconn hw e hop z
  have hn : T * N = P.eval (algebraMap ℝ ℝ[ε] z) :=
    WardDifferentiated.probe_self_dual G w o hconn hw e hop z
  have H := LargeFugacity.wr_probe z T.fst T.snd M.fst M.snd N.fst N.snd
    (P.eval (algebraMap ℝ ℝ[ε] z)).fst (P.eval (algebraMap ℝ ℝ[ε] z)).snd 0 0
  have hm₀ := congrArg fst hm
  have hm₁ := congrArg snd hm
  have hn₀ := congrArg fst hn
  have hn₁ := congrArg snd hn
  simp [fst_mul, fst_add, algebraMap_eq_inl] at hm₀
  simp [fst_add, snd_add, algebraMap_eq_inl, add_comm] at hm₁
  simp [fst_mul] at hn₀
  simp [add_comm] at hn₁
  have hh := H hm₀ (by simpa only [add_comm, algebraMap_eq_inl] using hm₁) (by simpa using hn₀) (by simpa using hn₁)
  change wr M.fst M.snd N.fst N.snd = 0
  exact (show T.fst = 0 ∨ wr M.fst M.snd N.fst N.snd = 0 by simpa using hh).resolve_left ht

private theorem exterior_slot (r : ℕ) {j : V ⊕ E}
    (hj : j ∉ D G w o e r) (q : IndexSlot j) :
    slotVertex G ⟨j, q⟩ ∉ A G w o e r := by
  cases r with
  | zero => simp
  | succ r =>
    cases j with
    | inl x =>
      exact fun hx => hj (Or.inl ⟨x, hx, rfl⟩)
    | inr g =>
      cases q
      · exact fun hx => hj (Or.inr ⟨g, Or.inl hx, rfl⟩)
      · exact fun hx => hj (Or.inr ⟨g, Or.inr hx, rfl⟩)

private theorem index_snd_eq_zero
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) {j : V ⊕ E} (hj : j ∉ D G w o e r) :
    (indexCoefficient (liftDual ∘ WardWeightVariation.dualWeights w e) j).snd = 0 := by
  cases j with
  | inl x => rfl
  | inr g =>
    have he : Sum.inr e ∈ D G w o e r :=
      D_mono G w o e hconn hw (Nat.zero_le r) (by simp [D])
    have hg : g ≠ e := fun h => hj (h.symm ▸ he)
    change -C ((WardWeightVariation.dualWeights w e g).snd) = 0
    simp [WardWeightVariation.dualWeights, Function.update_of_ne hg, algebraMap_eq_inl]

private theorem compare_grade
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (hmin : MinimalGrade G w o e r)
    (B : Finset (V ⊕ E)) (hB : (D G w o e r).toFinset ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) (hR : ∀ i, R i ∉ A G w o e r) :
    X ^ (r + 2) ∣ responsePolynomial G w o e B R -
      responsePolynomial G w o e (D G w o e r).toFinset R -
      X ^ (r + 1) * ∑ j ∈ (B \ (D G w o e r).toFinset),
        ResponseMany.insertionContribution G (liftDual ∘ WardWeightVariation.dualWeights w e)
          (ResponseMany.polynomialMinor
            ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual))
          (fun S => C (leadingResponse G w o e r S)) j R := by
  let D₀ := (D G w o e r).toFinset
  let Y := B \ D₀
  have hdis : Disjoint D₀ Y := Finset.disjoint_sdiff
  have hout (j : V ⊕ E) (hj : j ∈ Y) : j ∉ D G w o e r :=
    fun h => (Finset.mem_sdiff.mp hj).2 (Set.mem_toFinset.mpr h)
  have h := ResponseMany.polynomial_response_union_grade G
    (liftDual ∘ WardWeightVariation.dualWeights w e) D₀ Y
    ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual)
    (A G w o e r)ᶜ (fun S => C (leadingResponse G w o e r S)) r
    hmin hdis (fun j hj => index_snd_eq_zero G w o e hconn hw r (hout j hj))
    (fun j hj q => exterior_slot G w o e r (hout j hj) q) R hR
  unfold responsePolynomial
  convert h using 3
  · congr 1
    ext j
    simp only [Finset.mem_union, Finset.mem_sdiff, D₀, Y]
    exact ⟨fun hj => by by_cases hd : j ∈ (D G w o e r).toFinset <;> tauto,
      fun hj => hj.elim (fun h => hB h) And.left⟩

/-- At every stage the minimal-family grade implies the same grade on all supersets. -/
theorem grade_of_minimal
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (hmin : MinimalGrade G w o e r)
    (B : Finset (V ⊕ E)) (hB : (D G w o e r).toFinset ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) (hR : ∀ i, R i ∉ A G w o e r) :
    X ^ (r + 1) ∣ responsePolynomial G w o e B R - X ^ r * C (leadingResponse G w o e r R) := by
  obtain ⟨a, ha⟩ := hmin R hR
  have h := compare_grade G w o e hconn hw r hmin B hB R hR
  generalize (∑ j ∈ (B \ (D G w o e r).toFinset),
    ResponseMany.insertionContribution G (liftDual ∘ WardWeightVariation.dualWeights w e)
      (ResponseMany.polynomialMinor
        ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual))
      (fun S => C (leadingResponse G w o e r S)) j R) = c at h
  obtain ⟨b, hb⟩ := h
  rw [show r + 2 = (r + 1) + 1 by omega, pow_succ] at hb
  refine ⟨a + c + X * b, ?_⟩
  linear_combination ha + hb

omit [Fintype V] [DecidableEq V] in
private theorem evalZero_map (L : Matrix V V (DualNumber ℝ)) :
    (L.map liftDual).map WardConstantTerm.dualEvalZero = L := by
  apply Matrix.ext
  intro i j
  apply TrivSqZeroExt.ext <;> exact Polynomial.eval_C

/-- The constant term of the marked response is the initial bipole variation. -/
theorem minimalGrade_zero
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) :
    MinimalGrade G w o e 0 := by
  intro ι _ _ R _
  unfold responsePolynomial
  have h := WardConstantTerm.X_dvd_response_sub_minor_variation G
    (liftDual ∘ WardWeightVariation.dualWeights w e) (D G w o e 0).toFinset
    ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual) R
  rw [evalZero_map] at h
  rw [show (0 : ℕ) + 1 = 1 by rfl, pow_one, pow_zero, one_mul]
  have hv : leadingResponse G w o e 0 R =
      slotVariation (pinnedGreen G w o) (pinnedGreen G w o *ᵥ bipole G e) R := by
    simp [leadingResponse, families, initialFamily, potential]
  rw [hv, ← det_potentialVariation_snd]
  have hK : potentialVariation (pinnedGreen G w o) (pinnedGreen G w o *ᵥ bipole G e) =
      pinnedGreen G (WardWeightVariation.dualWeights w e) o :=
    (WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e).symm
  rw [hK]
  exact h

omit [Fintype V] [DecidableEq V] in
private theorem slotVariation_singleton (K : Matrix V V ℝ) (p : V → ℝ) (v : V) :
    slotVariation K p (fun _ : Unit => v) = -(p v)^2 := by
  simp [slotVariation, Matrix.det_unique, vecMulVec_apply]
  ring

private theorem leadingResponse_singleton (v : V) (r : ℕ) :
    leadingResponse G w o e r (fun _ : Unit => v) =
      -voltageSquareSum G w o e v r := by
  unfold leadingResponse voltageSquareSum
  generalize families G w o e r = L
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, slotVariation_singleton]
    ring

private theorem rayleigh_probe [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) {f : E} (hef : e ≠ f) :
    -(C ((ForestGrade.normalizedForestPolynomial G w).coeff 0)^2 *
      responsePolynomial G w (G.src f) e Finset.univ (fun _ : Unit => G.dst f)) =
      (1 + X) * ForestReflection.rayleighNumerator G w e f := by
  apply Polynomial.funext
  intro z
  simp only [eval_neg, eval_mul, eval_pow, eval_C, eval_responsePolynomial,
    eval_add, eval_one, eval_X, ForestReflection.rayleighNumerator, eval_sub,
    ForestGrade.coeff_zero_normalizedForestPolynomial]
  exact WardDifferentiated.wr_probe_eval G w (G.src f) hconn hw hef
    (fun u hu => WardAssembly.operatorEvaluation G u (G.src f) hconn hu) rfl z

/-- The singleton specialization of `prop:response` gives the grade in
`lem:coefficient` once the minimal-family grade has been proved. -/
theorem singleton_response_of_minimal [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) {f : E} (hef : e ≠ f)
    (r : ℕ) (hmin : MinimalGrade G w (G.src f) e r)
    (hv : G.dst f ∉ A G w (G.src f) e r) :
    X ^ (r + 1) ∣ ForestReflection.rayleighNumerator G w e f -
      C ((ForestGrade.normalizedForestPolynomial G w).coeff 0 ^ 2 *
        voltageSquareSum G w (G.src f) e (G.dst f) r) * X ^ r := by
  have h := grade_of_minimal G w (G.src f) e hconn hw r hmin Finset.univ
    (Finset.subset_univ _) (fun _ : Unit => G.dst f) (fun _ => hv)
  rw [leadingResponse_singleton, map_neg, mul_neg, sub_neg_eq_add] at h
  have hh := wr_to_grade r X (C ((ForestGrade.normalizedForestPolynomial G w).coeff 0))
    _ _ _ (rayleigh_probe G w e hconn hw hef) h
  simpa only [← map_pow, ← map_mul, mul_comm (X ^ r)] using hh

private def correction {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : V → ℝ) (j : V ⊕ E) (R : ι → V) : ℝ :=
  slotVariation (pinnedGreen G w o) p (prependIndexSlots G j R) -
    ((pinnedGreen G w o).submatrix R R).det *
      slotVariation (pinnedGreen G w o) p (fun q : IndexSlot j => slotVertex G ⟨j, q⟩)

private def edgeIndices (B : Finset (V ⊕ E)) : Finset E :=
  Finset.univ.filter fun g => Sum.inr g ∈ B

private theorem sum_edgeIndices (B : Finset (V ⊕ E)) (F : V ⊕ E → ℝ)
    (hF : ∀ x, F (.inl x) = 0) :
    ∑ j ∈ B, F j = ∑ g ∈ edgeIndices B, F (Sum.inr g) := by
  calc
    ∑ j ∈ B, F j = ∑ j : V ⊕ E, if j ∈ B then F j else 0 := by
      rw [← Finset.sum_filter]
      congr
      ext j
      simp
    _ = _ := by
      rw [Fintype.sum_sum_type]
      simp [hF, edgeIndices, Finset.sum_filter]

private theorem sum_list_finset {T I : Type} (L : List T) (B : Finset I)
    (F : T → I → ℝ) :
    (∑ j ∈ B, (L.map fun c => F c j).sum) =
      (L.map fun c => ∑ j ∈ B, F c j).sum := by
  induction L with
  | nil => simp
  | cons c L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

private theorem leadingResponse_zero_of_vanish {ι : Type} [Fintype ι] [DecidableEq ι]
    {r : ℕ} (R : ι → V) (hp : ∀ c ∈ families G w o e r,
      ∀ i, potential G w o c.1 (R i) = 0) :
    leadingResponse G w o e r R = 0 := by
  unfold leadingResponse
  apply List.sum_eq_zero
  intro b hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  have hh : potential G w o c.1 ∘ R = 0 := funext (hp c hc)
  simp [slotVariation, hh]

private theorem family_vanish {r : ℕ} {x : V} (hx : x ∉ A G w o e (r + 1))
    {c : WeightedCharge V} (hc : c ∈ families G w o e r) :
    potential G w o c.1 x = 0 := by
  by_contra hn
  exact hx ⟨c, hc, hn⟩

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem index_fst_eq_C (j : V ⊕ E) :
    (indexCoefficient (liftDual ∘ WardWeightVariation.dualWeights w e) j).fst =
      C (indexCoefficient w j) := by
  cases j with
  | inl x => exact C.map_one.symm
  | inr g =>
    change -C ((WardWeightVariation.dualWeights w e g).fst) = C (-w g)
    rw [map_neg]
    congr 2
    by_cases hg : g = e
    · subst g
      simp [WardWeightVariation.dualWeights, algebraMap_eq_inl]
    · simp [WardWeightVariation.dualWeights, Function.update_of_ne hg, algebraMap_eq_inl]

-- When the tested minor has zero leading response, the normalized and
-- unnormalized insertion corrections agree at the next grade.
private theorem compare_zero
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (hmin : MinimalGrade G w o e r)
    (B : Finset (V ⊕ E)) (hB : (D G w o e r).toFinset ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) (hR : ∀ i, R i ∉ A G w o e r)
    (hzero : leadingResponse G w o e r R = 0) :
    X ^ (r + 2) ∣ responsePolynomial G w o e B R -
      responsePolynomial G w o e (D G w o e r).toFinset R -
      X ^ (r + 1) * C ((families G w o e r).map fun c =>
        ∑ j ∈ (B \ (D G w o e r).toFinset),
          indexCoefficient w j * (c.2 * correction G w o (potential G w o c.1) j R)).sum := by
  have h := compare_grade G w o e hconn hw r hmin B hB R hR
  have hminor : ResponseMany.polynomialMinor
      ((pinnedGreen G (WardWeightVariation.dualWeights w e) o).map liftDual) R =
        C (((pinnedGreen G w o).submatrix R R).det) := by
    unfold ResponseMany.polynomialMinor
    rw [evalZero_map, WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
    exact congrArg C (det_potentialVariation_fst _ _ _)
  simp only [ResponseMany.insertionContribution, hzero, map_zero, mul_zero, add_zero,
    hminor, index_fst_eq_C, ← map_mul, ← map_sub, ← map_sum] at h
  convert h using 3
  rw [← sum_list_finset]
  apply congrArg C
  apply Finset.sum_congr rfl
  intro j _
  unfold leadingResponse correction
  generalize families G w o e r = L
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

private theorem correction_root (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (p : V → ℝ) (hp : p o = 0) (j : V ⊕ E) :
    correction G w o p j (fun _ : Unit => o) =
      match j with
      | .inl _ => 0
      | .inr g => edgeDifference G p g ^ 2 := by
  let K := pinnedGreen G w o
  have hrow (x : V) : K o x = 1 := congrFun (pinnedGreen_row G w o hconn hw) x
  have hcol (x : V) : K x o = 1 :=
    ((pinnedGreen_isSymm G w o hconn hw).apply o x).trans (hrow x)
  have heq : correction G w o p j (fun _ : Unit => o) =
      (ResponseRoot.rootCorrection G (potentialVariation K p) j o).snd := by
    have hh : potentialVariation K p o o = 1 := by
      simp [potentialVariation, hp, hrow o, Matrix.smul_apply, vecMulVec_apply]
    unfold ResponseRoot.rootCorrection ResponseRoot.indexMinor ResponseRoot.exteriorMinor
      correction
    rw [hh, mul_one, snd_sub, det_potentialVariation_snd, det_potentialVariation_snd]
    simp [Matrix.det_unique, hrow o, K]
  rw [heq]
  cases j with
  | inl x =>
    rw [show ResponseRoot.rootCorrection G (potentialVariation K p) (Sum.inl x) o = -1 from
      ResponseRoot.rootCorrection_vertex_dual G K p x o hp (hcol x) (hrow x) (hrow o)]
    simp
  | inr g =>
    exact ResponseRoot.rootCorrection_edge_snd G K p g o hp (hcol _) (hcol _)
      (hrow _) (hrow _) (hrow _)

-- The exact Ward pin response turns the full-family comparison into the
-- positive contribution from the edges missing from the old family.
private theorem root_grade [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (hmin : MinimalGrade G w o e r) :
    X ^ (r + 2) ∣ responsePolynomial G w o e (D G w o e r).toFinset (fun _ : Unit => o) -
      X ^ (r + 1) * C (((families G w o e r).map fun c =>
        c.2 * ∑ g ∈ edgeIndices (Finset.univ \ (D G w o e r).toFinset),
          w g * edgeDifference G (potential G w o c.1) g ^ 2).sum) := by
  have ho : ∀ i : Unit, (fun _ : Unit => o) i ∉ A G w o e r :=
    fun _ => not_mem_A G w o e hconn hw r
  have hz := leadingResponse_zero_of_vanish G w o e (fun _ : Unit => o)
    (fun c hc _ => potential_grounded G w o e hconn hw r hc)
  have h := compare_zero G w o e hconn hw r hmin Finset.univ
    (Finset.subset_univ _) (fun _ : Unit => o) ho hz
  rw [responsePolynomial_root G w o e hconn hw] at h
  have heq : ((families G w o e r).map fun c =>
        ∑ j ∈ (Finset.univ \ (D G w o e r).toFinset),
          indexCoefficient w j * (c.2 * correction G w o (potential G w o c.1) j (fun _ : Unit => o))).sum =
      -(((families G w o e r).map fun c =>
        c.2 * ∑ g ∈ edgeIndices (Finset.univ \ (D G w o e r).toFinset),
          w g * edgeDifference G (potential G w o c.1) g ^ 2).sum) := by
    rw [← neg_one_mul, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro c hc
    have hp := potential_grounded G w o e hconn hw r hc
    rw [sum_edgeIndices _ _ (fun x => by rw [correction_root G w o hconn hw _ hp]; simp)]
    simp only [correction_root G w o hconn hw _ hp, indexCoefficient]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    ring
  rw [heq, map_neg, mul_neg, zero_sub, sub_neg_eq_add] at h
  obtain ⟨b, hb⟩ := h
  exact ⟨-b, by linear_combination -hb⟩

private theorem old_response
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) (r : ℕ)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V)
    (hR : ∀ i, R i ∉ A G w o e (r + 1))
    [Invertible ((pinnedGreen G w o).submatrix R R)] :
    let K := pinnedGreen G w o
    let Hr := K.submatrix R R
    let c := fun j => anchorResponse G w o (G.src e) (R j)
    responsePolynomial G w o e (D G w o e r).toFinset R =
      C (Hr.det * (c ⬝ᵥ ⅟Hr *ᵥ c)) *
        responsePolynomial G w o e (D G w o e r).toFinset (fun _ : Unit => o) := by
  dsimp only
  let K := pinnedGreen G w o
  let L := pinnedGreen G (WardWeightVariation.dualWeights w e) o
  let D₀ := (D G w o e r).toFinset
  let P := K.submatrix R R
  let F : ℝ →+* DualNumber ℝ[X] := (liftDual).comp (algebraMap ℝ (DualNumber ℝ))
  let c : ι → ℝ := fun i => K (R i) (G.src e)
  have hc : (fun j => anchorResponse G w o (G.src e) (R j)) = c := by
    funext j
    change (K *ᵥ Pi.single (G.src e) 1) (R j) = _
    rw [mulVec_single_one]
    rfl
  let : Invertible (P.map F) :=
    ⟨(⅟P).map F, by rw [← Matrix.map_mul, invOf_mul_self, Matrix.map_one F F.map_zero F.map_one],
      by rw [← Matrix.map_mul, mul_invOf_self, Matrix.map_one F F.map_zero F.map_one]⟩
  have hsym (x y : V) : L x y = L y x := by
    dsimp only [L]
    rw [WardWeightVariation.pinnedGreen_dualWeights G w o hconn hw e]
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, vecMulVec_apply]
    rw [(pinnedGreen_isSymm G w o hconn hw).apply x y, mul_comm
      ((algebraMap ℝ ℝ[ε] ∘ (K *ᵥ bipole G e)) x)]
  have hroot (x : V) : (L.map liftDual) x o = 1 := by
    have ho := not_mem_A G w o e hconn hw (r + 1)
    have h := ResponseCrossBlock.dualGreen_eq_inl_of_exterior_column G w o e hconn hw ho x
    have hcol : K x o = 1 :=
      ((pinnedGreen_isSymm G w o hconn hw).apply o x).trans
        (congrFun (pinnedGreen_row G w o hconn hw) x)
    change liftDual (L x o) = 1
    dsimp only [L]
    rw [h, show pinnedGreen G w o x o = 1 from hcol, map_one, map_one]
  have hcross (q : Slot V E) (hq : q.1 ∈ D₀) (i : ι) :
      (L.map liftDual) (slotVertex G q) (R i) = F (c i) := by
    exact congrArg liftDual (ResponseCrossBlock.dualGreen_old_slot_eq G w o e hconn hw
      (hR i) q (Set.mem_toFinset.mp hq))
  have h := ResponseOld.response_eq_det_mul_schur_mul_response G
    (liftDual ∘ WardWeightVariation.dualWeights w e) X D₀ (L.map liftDual) R
    (P.map F) (F ∘ c) o
    (fun i j => congrArg liftDual
      (ResponseCrossBlock.dualGreen_eq_inl_of_exterior_column G w o e hconn hw (hR j) (R i)))
    hcross
    (fun q hq i => (congrArg liftDual (hsym (R i) (slotVertex G q))).trans (hcross q hq i))
    (fun q => hroot (slotVertex G q))
    (fun q => (congrArg liftDual (hsym o (slotVertex G q))).trans (hroot (slotVertex G q)))
    (hroot o)
    (fun i j => by
      change C ((algebraMap ℝ ℝ[ε] (P i j)).snd) = 0
      simp [algebraMap_eq_inl])
    (fun i => by
      change C ((algebraMap ℝ ℝ[ε] (c i)).snd) = 0
      simp [algebraMap_eq_inl])
  have hdet : (P.map F).det.fst = C P.det :=
    congrArg fst (F.map_det P).symm
  have hquad : ((F ∘ c) ⬝ᵥ ⅟(P.map F) *ᵥ (F ∘ c)).fst =
      C (c ⬝ᵥ ⅟P *ᵥ c) := by
    change ((F ∘ c) ⬝ᵥ ((⅟P).map F) *ᵥ (F ∘ c)).fst = _
    have hm : (⅟P).map F *ᵥ (F ∘ c) = F ∘ (⅟P *ᵥ c) :=
      funext fun i => (F.map_mulVec (⅟P) c i).symm
    rw [hm, ← F.map_dotProduct]
    rfl
  rw [hdet, hquad, ← map_mul] at h
  rw [hc]
  exact h

omit [Fintype V] [DecidableEq V] in
private theorem slotVariation_quadratic {ι : Type} [Fintype ι] [DecidableEq ι]
    (K : Matrix V V ℝ) (p : V → ℝ) (R : ι → V)
    [Invertible (K.submatrix R R)] :
    slotVariation K p R = -(K.submatrix R R).det *
      ((p ∘ R) ⬝ᵥ ⅟(K.submatrix R R) *ᵥ (p ∘ R)) := by
  let P := K.submatrix R R
  let v := p ∘ R
  let B : Matrix Unit ι ℝ := vecMulVec (fun _ => 1) v
  let B' : Matrix ι Unit ℝ := vecMulVec v (fun _ => 1)
  have h₁ : B' * (1 : Matrix Unit Unit ℝ) * B = vecMulVec v v := by
    rw [Matrix.mul_one]
    ext i j
    simp [B, B', Matrix.mul_apply, vecMulVec_apply]
  have h₂ : (B * ⅟P * B') () () = v ⬝ᵥ ⅟P *ᵥ v := by
    dsimp only [B, B']
    rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec]
    simp [vecMulVec_apply]
  have h := Matrix.det_fromBlocks₂₂ (1 : Matrix Unit Unit ℝ) B B' P
  have h₃ : B' * B = vecMulVec v v := by simpa only [Matrix.mul_one] using h₁
  rw [Matrix.det_fromBlocks_one₁₁, h₃, Matrix.det_unique (1 - B * ⅟P * B')] at h
  change (P - vecMulVec v v).det - P.det = _
  rw [h]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, h₂]
  ring

private theorem correction_vertex {ι : Type} [Fintype ι] [DecidableEq ι]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (R : ι → V) [Invertible ((pinnedGreen G w o).submatrix R R)]
    (p : V → ℝ) (hp : ∀ i, p (R i) = 0) (x : V) :
    correction G w o p (.inl x) R = 0 := by
  have heq : prependIndexSlots G (Sum.inl x) R = joinSlots (fun _ : Unit => x) R := by
    funext j
    cases j <;> rfl
  unfold correction
  rw [heq]
  exact slotVariation_join_vertex _ x R p (pinnedGreen_isSymm G w o hconn hw) hp

private theorem correction_edge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (R : ι → V) [Invertible ((pinnedGreen G w o).submatrix R R)]
    (p : V → ℝ) (hp : ∀ i, p (R i) = 0) (g : E) :
    let K := pinnedGreen G w o
    let P := K.submatrix R R
    let v := fun i => edgeResponse G w o p g (R i)
    correction G w o p (.inr g) R = P.det * (v ⬝ᵥ ⅟P *ᵥ v) := by
  let K := pinnedGreen G w o
  let b : Bool ≃ Fin 2 := ⟨fun q => if q then 1 else 0, fun q => q = 1,
    by decide, by decide⟩
  let S := fun q : IndexSlot (Sum.inr g : V ⊕ E) => slotVertex G ⟨Sum.inr g, q⟩
  let T : Fin 2 → V := ![G.src g, G.dst g]
  have hb : T ∘ b = S := by
    funext q
    cases q <;> rfl
  have hj : joinSlots T R ∘ Equiv.sumCongr b (Equiv.refl ι) =
      prependIndexSlots G (Sum.inr g) R := by
    funext q
    cases q with
    | inl x => exact congrFun hb x
    | inr i => rfl
  have hs {α : Type} [CommRing α] (L : Matrix V V α) :
      ((L.submatrix S S).det) = (L.submatrix T T).det :=
    (det_submatrix_comp_equiv L b T S hb).symm
  have ht {α : Type} [CommRing α] (L : Matrix V V α) :
      (L.submatrix (prependIndexSlots G (Sum.inr g) R)
        (prependIndexSlots G (Sum.inr g) R)).det =
      (L.submatrix (joinSlots T R) (joinSlots T R)).det :=
    (det_submatrix_comp_equiv L _ _ _ hj).symm
  have h₁ : slotVariation K p S = slotVariation K p T :=
    by simp only [← det_potentialVariation_snd, hs]
  have h₂ : slotVariation K p (prependIndexSlots G (Sum.inr g) R) =
      slotVariation K p (joinSlots T R) := by
    simp only [← det_potentialVariation_snd, ht]
  unfold correction
  rw [h₂, h₁]
  exact slotVariation_join_edge_eq_green K R p _ _ (pinnedGreen_isSymm G w o hconn hw) hp

omit [Fintype V] [DecidableEq V] in
private theorem det_zero_of_not_injective {α ι : Type} [CommRing α] [Fintype ι]
    [DecidableEq ι] (K : Matrix V V α) (R : ι → V) (hR : ¬ Function.Injective R) :
    (K.submatrix R R).det = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, R i = R j ∧ i ≠ j := by
    simpa [Function.Injective] using hR
  exact Matrix.det_zero_of_row_eq hne (funext fun k => congrArg (fun x => K x (R k)) hij)

private theorem repeated_slots {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Finset (V ⊕ E)) (r : ℕ) (R : ι → V) (hR : ¬ Function.Injective R) :
    responsePolynomial G w o e B R = 0 ∧ leadingResponse G w o e r R = 0 := by
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, R i = R j ∧ i ≠ j := by
    simpa [Function.Injective] using hR
  have hn {J : Finset (V ⊕ E)} : ¬ Function.Injective (appendSlots G (J := J) R) :=
    fun h => hne (Sum.inr.inj (h (a₁ := Sum.inr i) (a₂ := Sum.inr j) hij))
  constructor
  · simp [responsePolynomial, ResponseExtension.response, wr, numerator,
      det_zero_of_not_injective _ _ hn]
  · unfold leadingResponse
    apply List.sum_eq_zero
    intro b hb
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hb
    rw [← det_potentialVariation_snd, det_zero_of_not_injective _ _ hR]
    simp

private theorem anchored_restriction {ι : Type} (R : ι → V) (p : V → ℝ) (g : E) :
    (fun j => edgeResponse G w o p g (R j)) -
      edgeDifference G p g • (fun j => anchorResponse G w o (G.src e) (R j)) =
      potential G w o (anchoredCharge G p (G.src e) g) ∘ R :=
  funext fun j => edgeResponse_sub_anchorResponse G w o p (G.src e) g (R j)

private theorem edgeResponse_on_old {ι : Type} (R : ι → V)
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (hR : ∀ i, R i ∉ A G w o e (r + 1))
    (p : V → ℝ) (g : E) (hg : Sum.inr g ∈ D G w o e r) :
    (fun j => edgeResponse G w o p g (R j)) =
      edgeDifference G p g • (fun j => anchorResponse G w o (G.src e) (R j)) := by
  have ha : G.src e ∈ U G w o e r :=
    U_mono G w o e hconn hw (Nat.zero_le r) (by simp)
  have hs := ResponseCrossBlock.slotVertex_mem_U G w o e r ⟨Sum.inr g, false⟩ hg
  have hd := ResponseCrossBlock.slotVertex_mem_U G w o e r ⟨Sum.inr g, true⟩ hg
  funext j
  have hs' := ResponseCrossBlock.green_eq_on_U G w o e hconn hw (hR j) hs ha
  have hd' := ResponseCrossBlock.green_eq_on_U G w o e hconn hw (hR j) hd ha
  change pinnedGreen G w o (R j) (G.src g) = _ at hs'
  change pinnedGreen G w o (R j) (G.dst g) = _ at hd'
  simp only [edgeResponse, anchorResponse, potential, unanchoredCharge, edgeDifference,
    Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change p (G.dst g) * (pinnedGreen G w o *ᵥ Pi.single (G.src g) 1) (R j) -
    p (G.src g) * (pinnedGreen G w o *ᵥ Pi.single (G.dst g) 1) (R j) = _
  simp only [show unitVector (G.src e) = Pi.single (G.src e) (1 : ℝ) by rfl,
    Matrix.mulVec_single_one, Matrix.col_apply, hs', hd']
  ring

-- Complete the square for one parent charge before summing over the family.
private theorem next_coefficient_charge {ι : Type} [Fintype ι] [DecidableEq ι]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (R : ι → V) (hR : ∀ i, R i ∉ A G w o e (r + 1))
    [Invertible ((pinnedGreen G w o).submatrix R R)]
    (a : WeightedCharge V) (ha : a ∈ families G w o e r) :
    let D₀ := (D G w o e r).toFinset
    let D₁ := (D G w o e (r + 1)).toFinset
    let P := (pinnedGreen G w o).submatrix R R
    let p := potential G w o a.1
    let c := fun j => anchorResponse G w o (G.src e) (R j)
    (P.det * (c ⬝ᵥ ⅟P *ᵥ c)) *
        (a.2 * ∑ g ∈ edgeIndices (Finset.univ \ D₀), w g * edgeDifference G p g ^ 2) +
      (∑ j ∈ D₁ \ D₀, indexCoefficient w j * (a.2 * correction G w o p j R)) =
        ∑ g, (a.2 * w g) * slotVariation (pinnedGreen G w o)
          (potential G w o (updatedCharge G w o (G.src e) a.1 g)) R := by
  dsimp only
  let D₀ := (D G w o e r).toFinset
  let D₁ := (D G w o e (r + 1)).toFinset
  let K := pinnedGreen G w o
  let P := K.submatrix R R
  let p := potential G w o a.1
  let d := edgeDifference G p
  let c := fun j => anchorResponse G w o (G.src e) (R j)
  let v := fun g j => edgeResponse G w o p g (R j)
  let q := fun x : ι → ℝ => x ⬝ᵥ ⅟P *ᵥ x
  have hp (i : ι) : p (R i) = 0 := family_vanish G w o e (hR i) ha
  have hpD (x : V) (hx : x ∉ A G w o e (r + 1)) : p x = 0 :=
    family_vanish G w o e hx ha
  have hξ := families_mem_Dip G w o e hconn hw r a ha
  have hpPoisson := groundedPoisson_pinnedGreen G w o hconn hw a.1 (mem_Dip.mp hξ).2
  have hDip (η : V → ℝ) (hη : η ∈ Dip (U G w o e r)) (j : ι) :
      potential G w o η (R j) = 0 := by
    by_contra hn
    exact hR j (dip_potential_support G w o e hconn hw r hη hn)
  have hAnchor : G.src e ∈ U G w o e r :=
    U_mono G w o e hconn hw (Nat.zero_le r) (by simp)
  have hSquare : (∑ g, w g * (d g ^ 2 * q c - q (v g))) =
      -∑ g, w g * q (v g - d g • c) :=
    weighted_response_difference_of_squares G w o p a.1 hpPoisson.1 hpPoisson.2
      hconn hw hξ hAnchor hDip hp ⅟P
  have hOld (g : E) (hg : Sum.inr g ∈ D₀) :
      q (v g) = d g ^ 2 * q c := by
    rw [show v g = d g • c from edgeResponse_on_old G w o e R hconn hw r hR p g
      (Set.mem_toFinset.mp hg)]
    simp only [q, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hOutside (g : E) (hg : Sum.inr g ∉ D₁) : q (v g) = 0 := by
    have hs : G.src g ∉ A G w o e (r + 1) :=
      fun h => hg (Set.mem_toFinset.mpr (Or.inr ⟨g, Or.inl h, rfl⟩))
    have ht : G.dst g ∉ A G w o e (r + 1) :=
      fun h => hg (Set.mem_toFinset.mpr (Or.inr ⟨g, Or.inr h, rfl⟩))
    have hv : v g = 0 := by
      funext j
      simp [v, edgeResponse, unanchoredCharge, hpD _ hs, hpD _ ht, potential]
    simp [q, hv]
  change P.det * q c * (a.2 * ∑ g ∈ edgeIndices (Finset.univ \ D₀), w g * d g ^ 2) +
      (∑ j ∈ D₁ \ D₀, indexCoefficient w j * (a.2 * correction G w o p j R)) =
        ∑ g, (a.2 * w g) * slotVariation K
          (potential G w o (updatedCharge G w o (G.src e) a.1 g)) R
  rw [sum_edgeIndices _ _ (fun x => by rw [correction_vertex G w o hconn hw R p hp x]; simp)]
  have hEdge (g : E) :
      indexCoefficient (V := V) w (Sum.inr g) * (a.2 * correction G w o p (Sum.inr g) R) =
        -(P.det * a.2) * (w g * q (v g)) := by
    rw [correction_edge G w o hconn hw R p hp g]
    change -w g * (a.2 * (P.det * q (v g))) = _
    ring
  have hChild (g : E) :
      (a.2 * w g) * slotVariation K
          (potential G w o (updatedCharge G w o (G.src e) a.1 g)) R =
        -(P.det * a.2) * (w g * q (v g - d g • c)) := by
    rw [slotVariation_quadratic, updatedCharge_eq_anchoredCharge,
      ← anchored_restriction G w o e R p g]
    change a.2 * w g * (-P.det * q (v g - d g • c)) = _
    ring
  simp only [hEdge, hChild]
  calc
    _ = (P.det * a.2) * ∑ g, w g * (d g ^ 2 * q c - q (v g)) := by
      rw [← Finset.mul_sum, neg_mul, ← sub_eq_add_neg]
      have hfactor :
          P.det * q c * (a.2 * ∑ g ∈ edgeIndices (Finset.univ \ D₀), w g * d g ^ 2) -
            P.det * a.2 * ∑ g ∈ edgeIndices (D₁ \ D₀), w g * q (v g) =
          (P.det * a.2) *
            (q c * (∑ g ∈ edgeIndices (Finset.univ \ D₀), w g * d g ^ 2) -
              ∑ g ∈ edgeIndices (D₁ \ D₀), w g * q (v g)) := by ring
      rw [hfactor]
      apply congrArg ((P.det * a.2) * ·)
      simp only [edgeIndices, Finset.sum_filter, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro g _
      by_cases hg : Sum.inr g ∈ D₀
      · simp [hg, hOld g hg]
      · by_cases hg' : Sum.inr g ∈ D₁
        · simp only [hg, hg', not_false_eq_true, and_self, ite_true]
          ring
        · simp only [hg, hg', not_false_eq_true, false_and, ite_true, ite_false, hOutside g hg']
          ring
    _ = _ := by rw [hSquare, ← Finset.mul_sum]; ring

private theorem sum_flatMap {T : Type} (L : List T) (F : T → List ℝ) :
    (L.flatMap F).sum = (L.map fun x => (F x).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem next_coefficient {ι : Type} [Fintype ι] [DecidableEq ι]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (R : ι → V) (hR : ∀ i, R i ∉ A G w o e (r + 1))
    [Invertible ((pinnedGreen G w o).submatrix R R)] :
    let L := families G w o e r
    let D₀ := (D G w o e r).toFinset
    let D₁ := (D G w o e (r + 1)).toFinset
    let P := (pinnedGreen G w o).submatrix R R
    let c := fun i => anchorResponse G w o (G.src e) (R i)
    (P.det * (c ⬝ᵥ ⅟P *ᵥ c)) * (L.map fun a => a.2 *
      ∑ g ∈ edgeIndices (Finset.univ \ D₀), w g *
        edgeDifference G (potential G w o a.1) g ^ 2).sum +
      (L.map fun a => ∑ j ∈ D₁ \ D₀,
        indexCoefficient w j * (a.2 * correction G w o (potential G w o a.1) j R)).sum =
      leadingResponse G w o e (r + 1) R := by
  dsimp only
  have hz := leadingResponse_zero_of_vanish G w o e R
    (fun _ ha i => family_vanish G w o e (hR i) ha)
  simp only [leadingResponse, families, updatedFamily, List.map_append, List.sum_append,
    List.map_flatMap, sum_flatMap, List.map_map, Function.comp_apply,
    Finset.sum_map_toList]
  rw [show ((families G w o e r).map fun a => a.2 * slotVariation (pinnedGreen G w o)
    (potential G w o a.1) R).sum = 0 from hz, zero_add,
    ← List.sum_map_mul_left, ← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro a ha
  exact next_coefficient_charge G w o e hconn hw r R hR a ha

/-- The successor step of `prop:response` on the minimal deleted family. -/
theorem minimalGrade_succ [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) (r : ℕ)
    (hmin : MinimalGrade G w o e r) : MinimalGrade G w o e (r + 1) := by
  intro ι _ _ R hR
  by_cases hinj : Function.Injective R
  · let P := (pinnedGreen G w o).submatrix R R
    let : Invertible P := ((pinnedGreen_posDef G w o hconn hw).submatrix hinj).isUnit.invertible
    let B := (D G w o e (r + 1)).toFinset
    have hB : (D G w o e r).toFinset ⊆ B :=
      fun _ h => Set.mem_toFinset.mpr (D_mono_succ G w o e hconn hw r (Set.mem_toFinset.mp h))
    have hout (i : ι) : R i ∉ A G w o e r :=
      fun h => hR i (A_mono_succ G w o e r h)
    have hz := leadingResponse_zero_of_vanish G w o e R
      (fun _ hc i => family_vanish G w o e (hR i) hc)
    have hc := compare_zero G w o e hconn hw r hmin B hB R hout hz
    have ho := old_response G w o e hconn hw r R hR
    have hp := root_grade G w o e hconn hw r hmin
    have he := next_coefficient G w o e hconn hw r R hR
    dsimp only at ho he
    rw [← he, map_add, map_mul, mul_add]
    rw [ho] at hc
    obtain ⟨b, hb⟩ := hc
    obtain ⟨p, hp⟩ := hp
    let S := C (P.det * ((fun i => anchorResponse G w o (G.src e) (R i)) ⬝ᵥ
      ⅟P *ᵥ (fun i => anchorResponse G w o (G.src e) (R i))))
    refine ⟨b + S * p, ?_⟩
    dsimp only [S, P, B]
    linear_combination hb + S * hp
  · obtain ⟨hW, hv⟩ := repeated_slots G w o e _ (r + 1) R hinj
    rw [hW, hv, map_zero, mul_zero, sub_zero]
    exact dvd_zero _

/-- The exterior response asserted by `prop:response`, in polynomial grade form. -/
theorem response_grade [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (r : ℕ) (B : Finset (V ⊕ E)) (hB : (D G w o e r).toFinset ⊆ B)
    {ι : Type} [Fintype ι] [DecidableEq ι] (R : ι → V) (hR : ∀ i, R i ∉ A G w o e r) :
    X ^ (r + 1) ∣ responsePolynomial G w o e B R - X ^ r * C (leadingResponse G w o e r R) := by
  have hmin (n : ℕ) : MinimalGrade G w o e n := by
    induction n with
    | zero => exact minimalGrade_zero G w o e hconn hw
    | succ n ih => exact minimalGrade_succ G w o e hconn hw n ih
  exact grade_of_minimal G w o e hconn hw r (hmin r) B hB R hR

/-- The singleton Rayleigh response in `lem:coefficient`. -/
theorem singleton_response [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i) {f : E} (hef : e ≠ f) :
    ∀ r, G.dst f ∉ A G w (G.src f) e r →
      X ^ (r + 1) ∣ ForestReflection.rayleighNumerator G w e f -
        C ((ForestGrade.normalizedForestPolynomial G w).coeff 0 ^ 2 *
          voltageSquareSum G w (G.src f) e (G.dst f) r) * X ^ r := by
  intro r hv
  apply singleton_response_of_minimal G w e hconn hw hef r _ hv
  intro ι _ _ R hR
  exact response_grade G w (G.src f) e hconn hw r _ (Finset.Subset.refl _) R hR

-- This application checks the exact hresponse interface of FirstVoltage.
private theorem decay_within_distance [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    {f : E} (hef : e ≠ f) (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    {d : ℕ} (hd : EndpointDist G e f d) :
    ∃ m ≤ d, Decay G w e f m :=
  FirstVoltage.decay_within_distance_of_response G w e f hconn hw hdel hef hd
    (singleton_response G w e hconn hw hef)

end LargeFugacity.ResponseInduction
end
