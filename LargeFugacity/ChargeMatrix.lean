module

public import LargeFugacity.ChargeSpan

import Mathlib.Tactic

/-!
# The fixed matrix recursion for weighted charges

This file proves the purely algebraic part of `cor:matrix`.  It deliberately
does not identify the resulting diagonal coefficient with a Rayleigh
coefficient.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.ChargeMatrix

open ForestCorrelations Matrix
open LargeFugacity.ChargeSpan
open LargeFugacity.Pinned

universe u v

variable {V : Type u} {E : Type v}

/-- The oriented anchored edge matrix `B_g` from `cor:matrix`. -/
def edgeMatrix [DecidableEq V] (G : Network V E) (a : V) (g : E) : Matrix V V ℝ :=
  vecMulVec (unitVector (G.src g) - unitVector a) (unitVector (G.dst g)) -
    vecMulVec (unitVector (G.dst g) - unitVector a) (unitVector (G.src g))

/-- The positive linear map `Q ↦ ∑ g, w g • B_g K Q K B_gᵀ`. -/
def matrixUpdate [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ where
  toFun Q := ∑ g, w g •
    edgeMatrix G a g * pinnedGreen G w o * Q * pinnedGreen G w o * (edgeMatrix G a g)ᵀ
  map_add' Q R := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Q := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, RingHom.id_apply]
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [smul_smul]

/-- The second-moment matrix of a list of weighted charges. -/
def secondMoment (ℒ : ChargeFamily V) : Matrix V V ℝ :=
  (ℒ.map fun c => c.2 • vecMulVec c.1 c.1).sum

/-- The charge update is multiplication by `B_g` on the potential. -/
theorem updatedCharge_eq_edgeMatrix_mulVec [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (ξ : V → ℝ) (g : E) :
    updatedCharge G w o a ξ g = edgeMatrix G a g *ᵥ potential G w o ξ := by
  simp [updatedCharge, edgeMatrix, sub_mulVec, vecMulVec_mulVec, sub_smul]
  module

/-- The outer product of a matrix image is the corresponding two-sided
conjugation of the original outer product. -/
theorem vecMulVec_image [Fintype V] (A : Matrix V V ℝ) (ξ : V → ℝ) :
    vecMulVec (A *ᵥ ξ) (A *ᵥ ξ) = A * vecMulVec ξ ξ * Aᵀ := by
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- One edge-labelled child contributes the corresponding summand of the
matrix update. -/
theorem weighted_updatedCharge [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) (c : WeightedCharge V) (g : E)
    (hK : (pinnedGreen G w o).IsSymm) :
    (c.2 * w g) • vecMulVec (updatedCharge G w o a c.1 g)
        (updatedCharge G w o a c.1 g) =
      w g • edgeMatrix G a g * pinnedGreen G w o *
        (c.2 • vecMulVec c.1 c.1) * pinnedGreen G w o * (edgeMatrix G a g)ᵀ := by
  rw [updatedCharge_eq_edgeMatrix_mulVec, potential, mulVec_mulVec,
    vecMulVec_image, transpose_mul, hK.eq, Matrix.mul_smul]
  simp only [Matrix.smul_mul, smul_smul]
  rw [mul_comm c.2 (w g)]
  simp only [Matrix.mul_assoc]

private theorem sum_map_toList {ι M : Type*} [AddCommMonoid M] (s : Finset ι) (f : ι → M) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  change ((s.toList : Multiset ι).map f).sum = (s.1.map f).sum
  rw [Finset.coe_toList]

/-- The retained list has second moment `Q + 𝒯(Q)`. -/
theorem secondMoment_updatedFamily [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {ℒ : ChargeFamily V}
    (hK : (pinnedGreen G w o).IsSymm) :
    secondMoment (updatedFamily G w o a ℒ) =
      secondMoment ℒ + matrixUpdate G w o a (secondMoment ℒ) := by
  simp only [updatedFamily, secondMoment, List.map_append, List.sum_append]
  congr 1
  symm
  change (matrixUpdate G w o a) (secondMoment ℒ) = ((ℒ.flatMap fun c =>
    Finset.univ.toList.map fun g => (updatedCharge G w o a c.1 g, c.2 * w g)).map
      fun c => c.2 • vecMulVec c.1 c.1).sum
  simp only [List.map_flatMap, List.map_map, Function.comp_def]
  induction ℒ with
  | nil => simp [matrixUpdate, secondMoment]
  | cons c ℒ ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons,
        List.sum_cons, map_add, secondMoment]
      change _ + (matrixUpdate G w o a) (secondMoment ℒ) = _
      rw [ih]
      congr 1
      rw [sum_map_toList]
      change (∑ g, w g • edgeMatrix G a g * pinnedGreen G w o *
        (c.2 • vecMulVec c.1 c.1) * pinnedGreen G w o * (edgeMatrix G a g)ᵀ) = _
      apply Finset.sum_congr rfl
      intro g _
      exact (weighted_updatedCharge G w o a c g hK).symm

private theorem posSemidef_smul_real [Fintype V] {Q : Matrix V V ℝ} (hQ : Q.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • Q).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, conjTranspose_smul, hQ.isHermitian.eq]
    simp
  · simpa [Matrix.smul_mulVec, dotProduct_smul] using
      mul_nonneg hc (hQ.dotProduct_mulVec_nonneg x)

private theorem vecMulVec_posSemidef_real [Fintype V] (ξ : V → ℝ) :
    (vecMulVec ξ ξ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]
  · simpa [Pinned.dotProduct_vecMulVec_mulVec, dotProduct_comm ξ x] using
      mul_self_nonneg (x ⬝ᵥ ξ)

/-- The matrix update preserves positive semidefiniteness. -/
theorem matrixUpdate_posSemidef [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o a : V) {Q : Matrix V V ℝ}
    (hK : (pinnedGreen G w o).IsSymm) (hw : ∀ g, 0 < w g)
    (hQ : Q.PosSemidef) : (matrixUpdate G w o a Q).PosSemidef := by
  change (∑ g, w g • edgeMatrix G a g * pinnedGreen G w o * Q *
    pinnedGreen G w o * (edgeMatrix G a g)ᵀ).PosSemidef
  simp only [Matrix.smul_mul]
  classical
  let s : Finset E := Finset.univ
  change (∑ g ∈ s, w g • (edgeMatrix G a g * pinnedGreen G w o * Q *
    pinnedGreen G w o * (edgeMatrix G a g)ᵀ)).PosSemidef
  induction s using Finset.induction_on with
  | empty => exact Matrix.PosSemidef.zero
  | @insert g s hg ih =>
      rw [Finset.sum_insert hg]
      apply Matrix.PosSemidef.add _ ih
      apply posSemidef_smul_real _ (hw g).le
      have h := hQ.mul_mul_conjTranspose_same (edgeMatrix G a g * pinnedGreen G w o)
      simpa only [conjTranspose_eq_transpose_of_trivial, transpose_mul, hK.eq,
        Matrix.mul_assoc] using h

/-- The recursively retained families, repeated here to keep this module
independent of the later support recursion. -/
def retainedFamilies [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → ChargeFamily V
  | 0 => initialFamily G e
  | r + 1 => updatedFamily G w o (G.src e) (retainedFamilies G w o e r)

/-- The unretained iterates `Q_{r+1} = 𝒯(Q_r)`. -/
def unretainedMoments [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → Matrix V V ℝ
  | 0 => secondMoment (initialFamily G e)
  | r + 1 => matrixUpdate G w o (G.src e) (unretainedMoments G w o e r)

/-- The initial matrix is the bipole's unweighted outer product. -/
@[simp] theorem unretainedMoments_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    unretainedMoments G w o e 0 = vecMulVec (bipole G e) (bipole G e) := by
  simp [unretainedMoments, secondMoment, initialFamily]

private theorem binomial_sum_step {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (q : ℕ → M) (r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) • q j) +
        (∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) • q (j + 1)) =
      ∑ j ∈ Finset.range (r + 2), ((r + 1).choose j : ℝ) • q j := by
  rw [Finset.sum_range_succ' (fun j => (r.choose j : ℝ) • q j) r,
    Finset.sum_range_succ (fun j => (r.choose j : ℝ) • q (j + 1)) r,
    Finset.sum_range_succ (fun j => ((r + 1).choose j : ℝ) • q j) (r + 1),
    Finset.sum_range_succ' (fun j => ((r + 1).choose j : ℝ) • q j) r]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_smul,
    Nat.choose_succ_succ, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  abel

/-- Binomial expansion of the retained second moments under iteration. -/
theorem secondMoment_retainedFamilies [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hK : (pinnedGreen G w o).IsSymm) (r : ℕ) :
    secondMoment (retainedFamilies G w o e r) =
      ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) • unretainedMoments G w o e j := by
  induction r with
  | zero => simp [retainedFamilies, unretainedMoments]
  | succ r ih =>
      rw [retainedFamilies, secondMoment_updatedFamily G w o (G.src e) hK, ih,
        map_sum]
      simp only [map_smul]
      exact binomial_sum_step (unretainedMoments G w o e) r

/-- The binomial transform of a real sequence, with the upper endpoint
included. -/
def binomialTransform (q : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * q j

/-- Diagonal response `(K Q K)_{vv}`. -/
def greenDiagonal [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o v : V) (Q : Matrix V V ℝ) : ℝ :=
  (pinnedGreen G w o * Q * pinnedGreen G w o) v v

/-- Diagonal response of an unretained iterate. -/
def unretainedResponse [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V) (r : ℕ) : ℝ :=
  greenDiagonal G w o v (unretainedMoments G w o e r)

/-- Diagonal response of a retained family. -/
def retainedResponse [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V) (r : ℕ) : ℝ :=
  greenDiagonal G w o v (secondMoment (retainedFamilies G w o e r))

/-- The response form of the binomial expansion. -/
theorem retainedResponse_eq_binomialTransform [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V)
    (hK : (pinnedGreen G w o).IsSymm) (r : ℕ) :
    retainedResponse G w o e v r =
      binomialTransform (unretainedResponse G w o e v) r := by
  have h := congrArg (greenDiagonal G w o v) (secondMoment_retainedFamilies G w o e hK r)
  simpa only [retainedResponse, unretainedResponse, greenDiagonal, binomialTransform,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul] using h

/-- Every unretained second-moment iterate is positive semidefinite. -/
theorem unretainedMoments_posSemidef [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hK : (pinnedGreen G w o).IsSymm) (hw : ∀ g, 0 < w g) (r : ℕ) :
    (unretainedMoments G w o e r).PosSemidef := by
  induction r with
  | zero =>
      simpa [unretainedMoments, secondMoment, initialFamily] using
        (vecMulVec_posSemidef_real (bipole (R := ℝ) G e))
  | succ r ih => exact matrixUpdate_posSemidef G w o (G.src e) hK hw ih

/-- Nonnegativity of every unretained diagonal summand. -/
theorem unretainedResponse_nonneg [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V)
    (hK : (pinnedGreen G w o).IsSymm) (hw : ∀ g, 0 < w g) (r : ℕ) :
    0 ≤ unretainedResponse G w o e v r := by
  have h := (unretainedMoments_posSemidef G w o e hK hw r).mul_mul_conjTranspose_same
    (pinnedGreen G w o)
  have hpsd : (pinnedGreen G w o * unretainedMoments G w o e r *
      pinnedGreen G w o).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hK.eq] using h
  exact hpsd.diag_nonneg

/-- A binomial transform vanishes before the first positive term of a
nonnegative sequence. -/
theorem binomialTransform_eq_zero_of_lt_first {q : ℕ → ℝ}
    (hq : ∃ r, 0 < q r) (hnonneg : ∀ r, 0 ≤ q r)
    {r : ℕ} (hr : r < Nat.find hq) : binomialTransform q r = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hjr : j < r + 1 := Finset.mem_range.mp hj
  have hjfirst : j < Nat.find hq := by omega
  have hnot : ¬0 < q j := Nat.find_min hq hjfirst
  have hzero : q j = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg j)
  simp [hzero]

/-- At the first positive index, all earlier binomial terms vanish and the
new term has coefficient one. -/
theorem binomialTransform_firstPositiveValue {q : ℕ → ℝ}
    (hq : ∃ r, 0 < q r) (hnonneg : ∀ r, 0 ≤ q r) :
    binomialTransform q (Nat.find hq) = q (Nat.find hq) := by
  classical
  unfold binomialTransform
  rw [Finset.sum_eq_single (Nat.find hq)]
  · simp
  · intro j hj hjne
    have hjle : j ≤ Nat.find hq := by
      have := Finset.mem_range.mp hj
      omega
    have hjlt : j < Nat.find hq := lt_of_le_of_ne hjle hjne
    have hnot : ¬0 < q j := Nat.find_min hq hjlt
    have hzero : q j = 0 := le_antisymm (le_of_not_gt hnot) (hnonneg j)
    simp [hzero]
  · simp

/-- Nonnegative summands make the first positive index of the retained and
unretained sequences agree. -/
theorem binomialTransform_firstPositiveIndex {q : ℕ → ℝ}
    (hq : ∃ r, 0 < q r) (hnonneg : ∀ r, 0 ≤ q r)
    (hc : ∃ r, 0 < binomialTransform q r) :
    Nat.find hc = Nat.find hq := by
  have hm : 0 < binomialTransform q (Nat.find hq) := by
    rw [binomialTransform_firstPositiveValue hq hnonneg]
    exact Nat.find_spec hq
  apply le_antisymm
  · exact Nat.find_min' hc hm
  · by_contra hnot
    have hlt : Nat.find hc < Nat.find hq := Nat.lt_of_not_ge hnot
    have hzero := binomialTransform_eq_zero_of_lt_first hq hnonneg hlt
    exact (Nat.find_spec hc).ne' hzero

/-- For the matrix recursion, the first positive retained and unretained
indices agree. -/
theorem retainedResponse_firstPositiveIndex [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V)
    (hK : (pinnedGreen G w o).IsSymm) (hw : ∀ g, 0 < w g)
    (hq : ∃ r, 0 < unretainedResponse G w o e v r)
    (hc : ∃ r, 0 < retainedResponse G w o e v r) :
    Nat.find hc = Nat.find hq := by
  have hm : 0 < retainedResponse G w o e v (Nat.find hq) := by
    rw [retainedResponse_eq_binomialTransform G w o e v hK,
      binomialTransform_firstPositiveValue hq
        (unretainedResponse_nonneg G w o e v hK hw)]
    exact Nat.find_spec hq
  apply le_antisymm
  · exact Nat.find_min' hc hm
  · by_contra hnot
    have hlt : Nat.find hc < Nat.find hq := Nat.lt_of_not_ge hnot
    have hzero := binomialTransform_eq_zero_of_lt_first hq
      (unretainedResponse_nonneg G w o e v hK hw) hlt
    have hzero' : retainedResponse G w o e v (Nat.find hc) = 0 := by
      rw [retainedResponse_eq_binomialTransform G w o e v hK]
      exact hzero
    exact (Nat.find_spec hc).ne' hzero'

/-- The two responses also have the same value at their common first positive
index. -/
theorem retainedResponse_firstPositiveValue [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V)
    (hK : (pinnedGreen G w o).IsSymm) (hw : ∀ g, 0 < w g)
    (hq : ∃ r, 0 < unretainedResponse G w o e v r) :
    retainedResponse G w o e v (Nat.find hq) = unretainedResponse G w o e v (Nat.find hq) := by
  rw [retainedResponse_eq_binomialTransform G w o e v hK]
  exact binomialTransform_firstPositiveValue hq
    (unretainedResponse_nonneg G w o e v hK hw)

end LargeFugacity.ChargeMatrix
