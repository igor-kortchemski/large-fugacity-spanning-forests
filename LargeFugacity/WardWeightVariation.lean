module

public import LargeFugacity.WardOperator
public import LargeFugacity.WardComponents
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real weight derivatives of the Ward numerator

The rank-one update of the pinned Laplacian gives an entrywise derivative
at zero, as in `eq:variation`. Finite sums, products and determinants
transport these derivatives to the numerator in `eq:F`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace LargeFugacity.WardWeightVariation

open ForestCorrelations Matrix Pinned WardOperator Filter
open scoped DualNumber Topology

variable {V E ι α : Type*}

private theorem pinnedLaplacian_update [CommRing α] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : Network V E) (w : E → α) (o : V) (e : E) (t : α) :
    pinnedLaplacian G (Function.update w e (w e + t)) o =
      pinnedLaplacian G w o + t • vecMulVec (bipole G e (R := α)) (bipole G e) := by
  let B (g : E) : Matrix V V α := vecMulVec (bipole G g) (bipole G g)
  change (∑ g, Function.update w e (w e + t) g • B g) + pinMatrix o =
    (∑ g, w g • B g) + pinMatrix o + t • B e
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ e),
    ← Finset.sum_erase_add (s := Finset.univ) (f := fun g => w g • B g) _]
  · simp only [Function.update_self, add_smul]
    have hsum : (∑ g ∈ Finset.univ.erase e, Function.update w e (w e + t) g • B g) =
        ∑ g ∈ Finset.univ.erase e, w g • B g := by
      exact Finset.sum_congr rfl fun g hg => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hg)]
    rw [hsum]
    abel
  · exact Finset.mem_univ e

section Green

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (G : Network V E) (w : E → ℝ) (o : V)
variable (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
variable (e : E)

omit [Fintype E] in
include hw in
/-- The single-edge path stays inside the positive weights near zero. -/
theorem eventually_positive_update :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ g, 0 < Function.update w e (w e + t) g := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, -w e < t := lt_mem_nhds (neg_neg_of_pos (hw e))
  filter_upwards [he] with t ht g
  by_cases hg : g = e
  · subst g
    simp only [Function.update_self]
    linarith
  · simpa only [Function.update_of_ne hg] using hw g

include hconn hw

/-- The Sherman–Morrison formula for the pinned Green matrix along one weight. -/
theorem pinnedGreen_update (t : ℝ)
    (ht : 1 + t * (bipole G e ⬝ᵥ (pinnedGreen G w o *ᵥ bipole G e)) ≠ 0) :
    let K := pinnedGreen G w o
    let b := bipole G e (R := ℝ)
    let p := K *ᵥ b
    pinnedGreen G (Function.update w e (w e + t)) o =
      K - (t / (1 + t * (b ⬝ᵥ p))) • vecMulVec p p := by
  dsimp only
  let A := pinnedLaplacian G w o
  let K := pinnedGreen G w o
  let b := bipole G e (R := ℝ)
  let p := K *ᵥ b
  let c := b ⬝ᵥ p
  let B := vecMulVec b b
  let Q := vecMulVec p p
  let s := t / (1 + t * c)
  change 1 + t * c ≠ 0 at ht
  change (pinnedLaplacian G (Function.update w e (w e + t)) o)⁻¹ = K - s • Q
  rw [pinnedLaplacian_update]
  change (A + t • B)⁻¹ = K - s • Q
  have hAK : A * K = 1 := pinnedLaplacian_mul_pinnedGreen G w o hconn hw
  have hbK : b ᵥ* K = p := by
    change b ᵥ* pinnedGreen G w o = pinnedGreen G w o *ᵥ b
    rw [← vecMul_transpose, (pinnedGreen_isSymm G w o hconn hw).eq]
  have hAQ : A * Q = B * K := by
    dsimp only [Q, B, p]
    rw [mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, hAK, one_mulVec, hbK]
  have hBQ : B * Q = c • (B * K) := by
    dsimp only [B, Q]
    rw [vecMulVec_mul_vecMulVec, vecMulVec_mul, hbK, vecMulVec_smul]
  have hs : t - s - t * s * c = 0 := by
    dsimp [s]
    field_simp [ht]
    ring
  apply inv_eq_right_inv
  rw [add_mul, mul_sub, mul_sub, hAK, Matrix.mul_smul, hAQ, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, hBQ, smul_smul, smul_smul]
  calc
    _ = 1 + (t - s - t * s * c) • (B * K) := by
      rw [sub_smul, sub_smul]
      abel
    _ = 1 := by rw [hs, zero_smul, add_zero]

/-- Entrywise real derivative of the pinned Green matrix, as in `eq:variation`. -/
theorem hasDerivAt_pinnedGreen (i j : V) :
    let p := pinnedGreen G w o *ᵥ bipole G e
    HasDerivAt (fun t : ℝ => pinnedGreen G (Function.update w e (w e + t)) o i j)
      (-(p i * p j)) 0 := by
  dsimp only
  let K := pinnedGreen G w o
  let p := K *ᵥ bipole G e
  let c := bipole G e ⬝ᵥ p
  have hden : HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
  have hden0 : (1 : ℝ) + 0 * c ≠ 0 := by simp
  have hnz : ∀ᶠ t : ℝ in 𝓝 0, 1 + t * c ≠ 0 :=
    hden.continuousAt.eventually_ne hden0
  have hrat : HasDerivAt (fun t : ℝ => t / (1 + t * c)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_div hden hden0
  have hentry : HasDerivAt (fun t : ℝ => K i j - (t / (1 + t * c)) * (p i * p j))
      (-(p i * p j)) 0 := by
    simpa only [one_mul] using (hrat.mul_const (p i * p j)).const_sub (K i j)
  refine hentry.congr_of_eventuallyEq ?_
  filter_upwards [hnz] with t ht
  rw [pinnedGreen_update G w o hconn hw e t ht]
  rfl

end Green

/-- The two dual coordinates give the value and derivative of a real function at zero. -/
private def HasJet (f : ℝ → ℝ) (a : ℝ[ε]) : Prop :=
  f 0 = a.fst ∧ HasDerivAt f a.snd 0

namespace HasJet

private theorem const (r : ℝ) : HasJet (fun _ => r) (algebraMap ℝ ℝ[ε] r) :=
  ⟨rfl, hasDerivAt_const _ _⟩

private theorem neg {f : ℝ → ℝ} {a : ℝ[ε]} (h : HasJet f a) :
    HasJet (fun t => -f t) (-a) :=
  ⟨by simp [h.1], h.2.neg⟩

private theorem mul {f g : ℝ → ℝ} {a b : ℝ[ε]} (hf : HasJet f a) (hg : HasJet g b) :
    HasJet (fun t => f t * g t) (a * b) := by
  refine ⟨by simp [hf.1, hg.1], ?_⟩
  simpa [hf.1, hg.1, add_comm] using hf.2.fun_mul hg.2

private theorem sum {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℝ) (a : κ → ℝ[ε])
    (h : ∀ k ∈ S, HasJet (f k) (a k)) :
    HasJet (fun t => ∑ k ∈ S, f k t) (∑ k ∈ S, a k) := by
  constructor
  · change _ = (TrivSqZeroExt.fstHom ℝ ℝ ℝ) _
    rw [map_sum]
    exact Finset.sum_congr rfl fun k hk => (h k hk).1
  · change HasDerivAt _ ((TrivSqZeroExt.sndHom ℝ ℝ) _) _
    rw [map_sum]
    exact HasDerivAt.fun_sum fun k hk => (h k hk).2

private theorem prod {κ : Type*} (S : Finset κ) (f : κ → ℝ → ℝ) (a : κ → ℝ[ε])
    (h : ∀ k ∈ S, HasJet (f k) (a k)) :
    HasJet (fun t => ∏ k ∈ S, f k t) (∏ k ∈ S, a k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, map_one] using const 1
  | insert k S hk ih =>
    simp only [Finset.prod_insert hk]
    exact (h k (Finset.mem_insert_self k S)).mul
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem det [Fintype ι] [DecidableEq ι] (M : ℝ → Matrix ι ι ℝ)
    (A : Matrix ι ι ℝ[ε]) (h : ∀ i j, HasJet (fun t => M t i j) (A i j)) :
    HasJet (fun t => (M t).det) A.det := by
  simp only [Matrix.det_apply']
  apply sum
  intro σ _
  simpa only [map_intCast] using
    (const (↑(Equiv.Perm.sign σ) : ℝ)).mul
      (prod Finset.univ _ _ fun i _ => h (σ i) i)

end HasJet

section DualVariation

variable [DecidableEq E]

/-- Insert a unit dual part at the selected weight. -/
def dualWeights (w : E → ℝ) (e : E) : E → ℝ[ε] :=
  let wd := algebraMap ℝ ℝ[ε] ∘ w
  Function.update wd e (wd e + ε)

private theorem update_hasJet (w : E → ℝ) (e g : E) :
    HasJet (fun t => Function.update w e (w e + t) g) (dualWeights w e g) := by
  by_cases hg : g = e
  · subst g
    simp only [dualWeights, Function.update_self, Function.comp_apply]
    constructor
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simpa [TrivSqZeroExt.algebraMap_eq_inl] using
        (hasDerivAt_id (0 : ℝ)).const_add (w e)
  · simpa only [dualWeights, Function.update_of_ne hg, Function.comp_apply] using
      HasJet.const (w g)

variable [Fintype V] [DecidableEq V] [Fintype E]
variable (G : Network V E) (w : E → ℝ) (o : V)

omit [DecidableEq E] [Fintype V] [Fintype E] in
private theorem map_bipole (g : E) :
    bipole G g (R := ℝ[ε]) = algebraMap ℝ ℝ[ε] ∘ bipole G g (R := ℝ) := by
  funext i
  simp [bipole, unitVector, Pi.single_apply]

omit [DecidableEq E] [Fintype V] in
private theorem map_pinnedLaplacian :
    pinnedLaplacian G (algebraMap ℝ ℝ[ε] ∘ w) o =
      (pinnedLaplacian G w o).map (algebraMap ℝ ℝ[ε]) := by
  apply Matrix.ext
  intro i j
  simp only [pinnedLaplacian, weightedLaplacian, pinMatrix, map_bipole G, Matrix.map_apply,
    Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Function.comp_apply, map_add, map_sum, map_mul]
  congr 1
  by_cases hi : i = o <;> by_cases hj : j = o <;>
    simp [unitVector, hi, hj]

omit [Fintype V] in
private theorem pinnedLaplacian_dualWeights (e : E) :
    pinnedLaplacian G (dualWeights w e) o =
      (pinnedLaplacian G w o).map (algebraMap ℝ ℝ[ε]) +
        (ε : ℝ[ε]) • vecMulVec (bipole G e) (bipole G e) := by
  change pinnedLaplacian G
      (Function.update (algebraMap ℝ ℝ[ε] ∘ w) e ((algebraMap ℝ ℝ[ε] ∘ w) e + ε)) o = _
  rw [pinnedLaplacian_update, map_pinnedLaplacian]

/-- The derivative bridge for the determinant multiplying the Ward numerator. -/
theorem hasDerivAt_pinnedLaplacian_det (e : E) :
    HasDerivAt
      (fun t : ℝ => (pinnedLaplacian G (Function.update w e (w e + t)) o).det)
      (pinnedLaplacian G (dualWeights w e) o).det.snd 0 := by
  let A (t : ℝ) := pinnedLaplacian G (Function.update w e (w e + t)) o
  have h : HasJet (fun t => (A t).det) (pinnedLaplacian G (dualWeights w e) o).det := by
    refine HasJet.det A _ ?_
    intro i j
    rw [pinnedLaplacian_dualWeights G w o e]
    simp only [A, pinnedLaplacian_update, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
      map_bipole G, vecMulVec_apply, smul_eq_mul, Function.comp_apply, ← map_mul]
    constructor
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simpa [TrivSqZeroExt.algebraMap_eq_inl] using
        ((hasDerivAt_id (0 : ℝ)).mul_const (bipole G e i * bipole G e j)).const_add
          (pinnedLaplacian G w o i j)
  exact h.2

variable (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ e, 0 < w e)
variable (e : E)

include hconn hw

/-- The actual dual-weight evaluation of the Green matrix has the rank-one
second coordinate of `eq:variation`. -/
theorem pinnedGreen_dualWeights :
    let a := algebraMap ℝ ℝ[ε]
    let K := pinnedGreen G w o
    let p := K *ᵥ bipole G e
    pinnedGreen G (dualWeights w e) o =
      K.map a - (ε : ℝ[ε]) • vecMulVec (a ∘ p) (a ∘ p) := by
  dsimp only
  change (pinnedLaplacian G (dualWeights w e) o)⁻¹ = _
  rw [pinnedLaplacian_dualWeights G w o e, map_bipole G]
  rw [pinnedGreen_inverseVariation G w o hconn hw e]
  have hmap := funext (RingHom.map_mulVec (algebraMap ℝ ℝ[ε])
    (pinnedGreen G w o) (bipole G e))
  rw [← hmap]
  rfl

private theorem green_hasJet (i j : V) :
    HasJet (fun t => pinnedGreen G (Function.update w e (w e + t)) o i j)
      (pinnedGreen G (dualWeights w e) o i j) := by
  rw [pinnedGreen_dualWeights G w o hconn hw e]
  constructor
  · simp [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, TrivSqZeroExt.algebraMap_eq_inl]
  · simpa [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      vecMulVec_apply, TrivSqZeroExt.algebraMap_eq_inl] using hasDerivAt_pinnedGreen G w o hconn hw e i j

omit hconn hw [Fintype V] [DecidableEq V] [Fintype E] in
private theorem coefficient_hasJet (i : V ⊕ E) :
    HasJet (fun t => indexCoefficient (Function.update w e (w e + t)) i)
      (indexCoefficient (dualWeights w e) i) := by
  cases i with
  | inl i => simpa only [indexCoefficient, map_one] using HasJet.const 1
  | inr g => exact (update_hasJet w e g).neg

variable [Fintype ι] [DecidableEq ι]

/-- The real weight derivative of the Ward numerator equals its second coordinate
at the dual weights. The indices, external slots and scalar fugacity are fixed. -/
theorem hasDerivAt_numerator (z : ℝ) (D : Finset (V ⊕ E)) (R : ι → V) :
    HasDerivAt
      (fun t : ℝ =>
        let wt := Function.update w e (w e + t)
        numerator G wt z D (pinnedGreen G wt o) R)
      (numerator G (dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
        (pinnedGreen G (dualWeights w e) o) R).snd 0 := by
  let wt (t : ℝ) := Function.update w e (w e + t)
  have hnum : HasJet (fun t => numerator G (wt t) z D (pinnedGreen G (wt t) o) R)
      (numerator G (dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
        (pinnedGreen G (dualWeights w e) o) R) := by
    simp only [numerator]
    apply HasJet.sum
    intro J _
    have hz : HasJet (fun _ => z ^ J.card) ((algebraMap ℝ ℝ[ε] z) ^ J.card) := by
      rw [← map_pow]
      exact HasJet.const _
    have hc := HasJet.prod J _ _ (fun i _ => coefficient_hasJet w e i)
    refine (hz.mul hc).mul (HasJet.det _ _ ?_)
    intro i j
    exact green_hasJet G w o hconn hw e (appendSlots G R i) (appendSlots G R j)
  exact hnum.2

/-- The same bridge for the empty external slot list `M_D`. -/
theorem hasDerivAt_constant (z : ℝ) (D : Finset (V ⊕ E)) :
    HasDerivAt
      (fun t : ℝ =>
        let wt := Function.update w e (w e + t)
        WardOperator.constant G wt z D (pinnedGreen G wt o))
      (WardOperator.constant G (dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
        (pinnedGreen G (dualWeights w e) o)).snd 0 :=
  hasDerivAt_numerator G w o hconn hw e z D (fun x : Empty => x.elim)

/-- The same bridge for the single external vertex used by the Ward probe. -/
theorem hasDerivAt_probe (z : ℝ) (D : Finset (V ⊕ E)) (x : V) :
    HasDerivAt
      (fun t : ℝ =>
        let wt := Function.update w e (w e + t)
        probe G wt z D (pinnedGreen G wt o) x)
      (probe G (dualWeights w e) (algebraMap ℝ ℝ[ε] z) D
        (pinnedGreen G (dualWeights w e) o) x).snd 0 :=
  hasDerivAt_numerator G w o hconn hw e z D (fun _ : Unit => x)

end DualVariation

section Forest

open scoped Classical

variable [Fintype V] [Fintype E]

/-- The dual-number polynomial for the normalized forest sum `P`. -/
def dualNormalizedForestPolynomial (G : Network V E) (w : E → ℝ[ε]) : Polynomial ℝ[ε] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (IsForest G),
    Polynomial.C (∏ g ∈ F, w g) * Polynomial.X ^ (Fintype.card (Component G F) - 1)

/-- The dual-number polynomial for the probe term `P_f`, with the factor at `f` erased. -/
def dualStrippedEdgeForestPolynomial (G : Network V E) (w : E → ℝ[ε]) (f : E) :
    Polynomial ℝ[ε] :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ f ∈ F),
    Polynomial.C (∏ g ∈ F.erase f, w g) * Polynomial.X ^ (Fintype.card (Component G F) - 1)

private def forestsContaining (G : Network V E) (f : E) : Finset (Finset E) :=
  Finset.univ.powerset.filter (fun F => IsForest G F ∧ f ∈ F)

variable [DecidableEq E]

private def gradedForestPolynomial [CommSemiring α] (S : Finset (Finset E))
    (edges : Finset E → Finset E) (degree : Finset E → ℕ) (w : E → α) : Polynomial α :=
  ∑ F ∈ S, Polynomial.C (∏ g ∈ edges F, w g) * Polynomial.X ^ degree F

omit [Fintype E] in
private theorem forestCoeff_hasJet (S : Finset (Finset E)) (edges : Finset E → Finset E)
    (degree : Finset E → ℕ) (w : E → ℝ) (e : E) (k : ℕ) :
    HasJet (fun t => (gradedForestPolynomial S edges degree (Function.update w e (w e + t))).coeff k)
      ((gradedForestPolynomial S edges degree (dualWeights w e)).coeff k) := by
  simp only [gradedForestPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  apply HasJet.sum
  intro F _
  split_ifs with h
  · exact HasJet.prod (edges F) _ _ fun g _ => update_hasJet w e g
  · simpa only [map_zero] using HasJet.const 0

omit [Fintype E] in
private theorem forestEval_hasJet (S : Finset (Finset E)) (edges : Finset E → Finset E)
    (degree : Finset E → ℕ) (w : E → ℝ) (e : E) (z : ℝ) :
    HasJet (fun t => (gradedForestPolynomial S edges degree (Function.update w e (w e + t))).eval z)
      ((gradedForestPolynomial S edges degree (dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)) := by
  simp only [gradedForestPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  apply HasJet.sum
  intro F _
  have hz : HasJet (fun _ => z ^ degree F) ((algebraMap ℝ ℝ[ε] z) ^ degree F) := by
    rw [← map_pow]
    exact HasJet.const _
  exact (HasJet.prod (edges F) _ _ fun g _ => update_hasJet w e g).mul hz

/-- Coefficientwise weight derivative of the normalized forest sum. -/
theorem hasDerivAt_normalizedForest_coeff (G : Network V E) (w : E → ℝ) (e : E) (k : ℕ) :
    HasDerivAt
      (fun t : ℝ => (ForestGrade.normalizedForestPolynomial G
        (Function.update w e (w e + t))).coeff k)
      ((dualNormalizedForestPolynomial G (dualWeights w e)).coeff k).snd 0 :=
  (forestCoeff_hasJet (Finset.univ.powerset.filter (IsForest G)) id
    (fun F => Fintype.card (Component G F) - 1) w e k).2

/-- Coefficientwise weight derivative of the stripped probe term. -/
theorem hasDerivAt_strippedEdgeForest_coeff (G : Network V E) (w : E → ℝ) (e f : E) (k : ℕ) :
    HasDerivAt
      (fun t : ℝ => (WardComponents.strippedEdgeForestPolynomial G
        (Function.update w e (w e + t)) f).coeff k)
      ((dualStrippedEdgeForestPolynomial G (dualWeights w e) f).coeff k).snd 0 :=
  (forestCoeff_hasJet (forestsContaining G f)
    (fun F => @Finset.erase E (Classical.decEq E) F f)
    (fun F => Fintype.card (Component G F) - 1) w e k).2

/-- Weight derivative of the normalized forest sum at fixed scalar fugacity. -/
theorem hasDerivAt_normalizedForest_eval (G : Network V E) (w : E → ℝ) (e : E) (z : ℝ) :
    HasDerivAt
      (fun t : ℝ => (ForestGrade.normalizedForestPolynomial G
        (Function.update w e (w e + t))).eval z)
      ((dualNormalizedForestPolynomial G (dualWeights w e)).eval (algebraMap ℝ ℝ[ε] z)).snd 0 :=
  (forestEval_hasJet (Finset.univ.powerset.filter (IsForest G)) id
    (fun F => Fintype.card (Component G F) - 1) w e z).2

/-- Weight derivative of the stripped probe term at fixed scalar fugacity. -/
theorem hasDerivAt_strippedEdgeForest_eval (G : Network V E) (w : E → ℝ) (e f : E) (z : ℝ) :
    HasDerivAt
      (fun t : ℝ => (WardComponents.strippedEdgeForestPolynomial G
        (Function.update w e (w e + t)) f).eval z)
      ((dualStrippedEdgeForestPolynomial G (dualWeights w e) f).eval
        (algebraMap ℝ ℝ[ε] z)).snd 0 :=
  (forestEval_hasJet (forestsContaining G f)
    (fun F => @Finset.erase E (Classical.decEq E) F f)
    (fun F => Fintype.card (Component G F) - 1) w e z).2

end Forest

end LargeFugacity.WardWeightVariation

end
