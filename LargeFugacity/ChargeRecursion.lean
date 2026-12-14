module

public import LargeFugacity.ChargeSpan
public import LargeFugacity.GroundedMinimum

import Mathlib.Tactic

/-!
# Iteration of the anchored charge construction

This file packages the recursion in `sec:one`.  The charge families remain
lists: updating retains every parent and all edge-labelled children, including
zero charges and repetitions.  `A`, `U`, and `D` use the manuscript's indices,
so `U (r + 1) = N[A r]` and `D 0 = {e}`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.ChargeRecursion

open ForestCorrelations Matrix
open LargeFugacity.ChargeSpan
open LargeFugacity.Pinned

universe u v

variable {V : Type u} {E : Type v}

/-- The recursively retained and enlarged list of weighted charges. -/
def families [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → ChargeFamily V
  | 0 => initialFamily G e
  | r + 1 => updatedFamily G w o (G.src e) (families G w o e r)

/-- The potential-support sets `A_r`, with `A_0 = ∅`. -/
def A [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → Set V
  | 0 => ∅
  | r + 1 => potentialSupport G w o (families G w o e r)

/-- The charge-support sets `U_r`; for `r ≥ 1`, `U_r = N[A_r]`. -/
def U [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → Set V
  | 0 => {G.src e, G.dst e}
  | r + 1 => closedNeighborhood G (A G w o e (r + 1))

/-- Vertices and incident edges deleted at each stage, encoded in `V ⊕ E`. -/
def D [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) : ℕ → Set (V ⊕ E)
  | 0 => {Sum.inr e}
  | r + 1 => Sum.inl '' A G w o e (r + 1) ∪
      Sum.inr '' {g : E | G.src g ∈ A G w o e (r + 1) ∨ G.dst g ∈ A G w o e (r + 1)}

@[simp] theorem A_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    A G w o e 0 = ∅ := rfl

@[simp] theorem U_zero [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    U G w o e 0 = {G.src e, G.dst e} := rfl

@[simp] theorem U_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (r : ℕ) :
    U G w o e (r + 1) = closedNeighborhood G (A G w o e (r + 1)) := rfl

@[simp] theorem A_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (r : ℕ) :
    A G w o e (r + 1) = potentialSupport G w o (families G w o e r) := rfl

/-- Every old potential support is retained at the next stage. -/
theorem A_mono_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (r : ℕ) :
    A G w o e r ⊆ A G w o e (r + 1) := by
  cases r with
  | zero => simp
  | succ r => exact potentialSupport_subset_updatedFamily G w o (G.src e)

theorem A_mono [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) :
    Monotone (A G w o e) :=
  monotone_nat_of_le_succ (A_mono_succ G w o e)

/-- The initial potential has unequal endpoint values. -/
theorem initialPotential_endpoints [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    0 < potential G w o (bipole G e) (G.src e) -
      potential G w o (bipole G e) (G.dst e) := by
  have hb : bipole (R := ℝ) G e ≠ 0 := by
    intro hb
    have h := congrFun hb (G.src e)
    simp [bipole, unitVector, G.loopless e] at h
  simpa [potential, bipole_dotProduct] using
    (pinnedGreen_posDef G w o hconn hw).dotProduct_mulVec_pos hb

/-- The exceptional base inclusion `U_0 ⊆ U_1`. -/
theorem U_zero_subset_U_one [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    U G w o e 0 ⊆ U G w o e 1 := by
  have hdiff := (initialPotential_endpoints G w o e hconn hw).ne'
  change {G.src e, G.dst e} ⊆
    closedNeighborhood G (potentialSupport G w o (initialFamily G e))
  by_cases hs : potential G w o (bipole G e) (G.src e) = 0
  · have hd : potential G w o (bipole G e) (G.dst e) ≠ 0 := by
      intro hd
      exact hdiff (by simp [hs, hd])
    have hdA : G.dst e ∈ potentialSupport G w o (initialFamily G e) :=
      ⟨(bipole G e, 1), by simp [initialFamily], hd⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨e, Or.inl ⟨rfl, hdA⟩⟩
    · have : x = G.dst e := by simpa using hx
      subst x
      exact Or.inl hdA
  · have hsA : G.src e ∈ potentialSupport G w o (initialFamily G e) :=
      ⟨(bipole G e, 1), by simp [initialFamily], hs⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Or.inl hsA
    · have : x = G.dst e := by simpa using hx
      subst x
      exact Or.inr ⟨e, Or.inr ⟨rfl, hsA⟩⟩

/-- The initial deleted label is incident to the first potential support. -/
theorem D_zero_subset_D_one [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    D G w o e 0 ⊆ D G w o e 1 := by
  have hdiff := (initialPotential_endpoints G w o e hconn hw).ne'
  have hincident : G.src e ∈ A G w o e 1 ∨ G.dst e ∈ A G w o e 1 := by
    by_cases hs : potential G w o (bipole G e) (G.src e) = 0
    · exact Or.inr ⟨(bipole G e, 1), by simp [families, initialFamily], by
        intro hd
        exact hdiff (by simp [hs, hd])⟩
    · exact Or.inl ⟨(bipole G e, 1), by simp [families, initialFamily], hs⟩
  intro d hdmem
  have : d = Sum.inr e := by simpa [D] using hdmem
  subst d
  exact Or.inr ⟨e, hincident, rfl⟩

/-- The retained charge lists give monotone support and neighbourhood sets. -/
theorem U_mono_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    U G w o e r ⊆ U G w o e (r + 1) := by
  cases r with
  | zero => exact U_zero_subset_U_one G w o e hconn hw
  | succ r =>
      exact closedNeighborhood_mono G (A_mono_succ G w o e (r + 1))

theorem U_mono [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    Monotone (U G w o e) :=
  monotone_nat_of_le_succ (U_mono_succ G w o e hconn hw)

/-- `lem:span`, including both inclusions in the exact family span. -/
theorem familySpan_eq_dip [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    familySpan (families G w o e r) = Dip (U G w o e r) := by
  induction r with
  | zero =>
      apply le_antisymm
      · rw [familySpan]
        apply Submodule.span_le.2
        rintro ξ ⟨α, hξ⟩
        exact initialFamily_mem_Dip G e (ξ, α) hξ
      · exact dip_pair_le_initialFamily_span G e
  | succ r ih =>
      have hfamily : ∀ c ∈ families G w o e r, c.1 ∈ Dip (U G w o e r) := by
        intro c hc
        rw [← ih]
        exact Submodule.subset_span ⟨c.2, hc⟩
      have haU : G.src e ∈ U G w o e r := by
        apply U_mono G w o e hconn hw (Nat.zero_le r)
        simp
      have haN : G.src e ∈ closedNeighborhood G (A G w o e (r + 1)) := by
        apply U_mono_succ G w o e hconn hw r haU
      have hnew := updatedFamily_mem_Dip G w o (G.src e) hfamily
        (U_mono_succ G w o e hconn hw r) haN
      have hspan := dip_closedNeighborhood_le_updatedFamily_span G w o (G.src e)
        hconn hw ih.ge hfamily haU (U_mono_succ G w o e hconn hw r)
      apply le_antisymm _ hspan
      rw [familySpan]
      apply Submodule.span_le.2
      rintro ξ ⟨α, hξ⟩
      exact hnew (ξ, α) hξ


/-- Retention gives the full deleted-set inclusion after the initial step. -/
theorem D_mono_succ [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    D G w o e r ⊆ D G w o e (r + 1) := by
  cases r with
  | zero => exact D_zero_subset_D_one G w o e hconn hw
  | succ r =>
      rintro d (⟨x, hx, rfl⟩ | ⟨g, hg, rfl⟩)
      · exact Or.inl ⟨x, A_mono_succ G w o e (r + 1) hx, rfl⟩
      · exact Or.inr ⟨g, hg.elim (fun h => Or.inl (A_mono_succ G w o e (r + 1) h))
          (fun h => Or.inr (A_mono_succ G w o e (r + 1) h)), rfl⟩

theorem D_mono [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) :
    Monotone (D G w o e) :=
  monotone_nat_of_le_succ (D_mono_succ G w o e hconn hw)

/-- All list weights are positive, including every retained repetition. -/
theorem positiveWeights_families [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (hw : ∀ g, 0 < w g) (r : ℕ) :
    PositiveWeights (families G w o e r) := by
  induction r with
  | zero => exact positiveWeights_initialFamily G e
  | succ r ih => exact positiveWeights_updatedFamily G w o (G.src e) ih hw

/-- The source support and zero-sum properties of every listed charge. -/
theorem families_mem_Dip [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    ∀ c ∈ families G w o e r, c.1 ∈ Dip (U G w o e r) := by
  intro c hc
  rw [← familySpan_eq_dip G w o e hconn hw r]
  exact Submodule.subset_span ⟨c.2, hc⟩

/-- Every listed potential is grounded at `o`. -/
theorem potential_grounded [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ)
    {c : WeightedCharge V} (hc : c ∈ families G w o e r) :
    potential G w o c.1 o = 0 :=
  (groundedPoisson_pinnedGreen G w o hconn hw c.1
    (mem_Dip.1 (families_mem_Dip G w o e hconn hw r c hc)).2).2

/-- No potential support in the recursion contains the ground. -/
theorem not_mem_A [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ) :
    o ∉ A G w o e r := by
  cases r with
  | zero => simp
  | succ r =>
      rintro ⟨c, hc, ho⟩
      exact ho (potential_grounded G w o e hconn hw r hc)

/-- The support consequence of `lem:span`, with the manuscript's `A_(r+1)`. -/
theorem dip_potential_support [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g) (r : ℕ)
    {ξ : V → ℝ} (hξ : ξ ∈ Dip (U G w o e r)) :
    Function.support (potential G w o ξ) ⊆ A G w o e (r + 1) :=
  potential_support_of_mem_familySpan G w o
    ((familySpan_eq_dip G w o e hconn hw r).ge hξ)

/-- The list sum of positively weighted voltage squares, retaining all repeats. -/
def voltageSquareSum [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E) (v : V) (r : ℕ) : ℝ :=
  ((families G w o e r).map fun c => c.2 * (potential G w o c.1 v) ^ 2).sum

/-- Vanishing of the nonnegative list sum forces every listed voltage to vanish. -/
theorem potential_eq_zero_of_voltageSquareSum_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (_hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {v : V} {r : ℕ} (hC : voltageSquareSum G w o e v r = 0)
    {c : WeightedCharge V} (hc : c ∈ families G w o e r) :
    potential G w o c.1 v = 0 := by
  have hz := List.all_zero_of_le_zero_le_of_sum_eq_zero
    (l := (families G w o e r).map fun c => c.2 * (potential G w o c.1 v) ^ 2)
    (by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact mul_nonneg (positiveWeights_families G w o e hw r d hd).le (sq_nonneg _))
    (by simpa only [voltageSquareSum] using hC) (List.mem_map.2 ⟨c, hc, rfl⟩)
  have hsquare : (potential G w o c.1 v) ^ 2 = 0 :=
    (mul_eq_zero.mp hz).resolve_left (positiveWeights_families G w o e hw r c hc).ne'
  exact sq_eq_zero_iff.mp hsquare

/-- If the voltage squares vanish, the next support also avoids the probe. -/
theorem not_mem_A_succ_of_voltageSquareSum_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {v : V} {r : ℕ} (hC : voltageSquareSum G w o e v r = 0) :
    v ∉ A G w o e (r + 1) := by
  rintro ⟨c, hc, hv⟩
  exact hv (potential_eq_zero_of_voltageSquareSum_eq_zero G w o e hconn hw hC hc)

/-- The support-growth consequence in `lem:coefficient`.  The second
connectivity hypothesis is precisely connectivity after deleting `y` in the
block; no global two-connectivity assertion is hidden in the statement.  The
source hypothesis `v ∉ A_r` is retained as `_hv`, although the vanishing sum
and minimum principle already suffice for this inclusion. -/
theorem U_subset_A_succ_of_voltageSquareSum_eq_zero
    [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (o : V) (e : E)
    (hconn : ∀ x y : V, Conn G Finset.univ x y) (hw : ∀ g, 0 < w g)
    {v : V} {r : ℕ} (hov : o ≠ v) (_hv : v ∉ A G w o e r)
    (hC : voltageSquareSum G w o e v r = 0)
    (hconnDeleted : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b) :
    U G w o e r ⊆ A G w o e (r + 1) := by
  have hvA := not_mem_A_succ_of_voltageSquareSum_eq_zero G w o e hconn hw hC
  intro y hyU
  by_contra hyA
  obtain ⟨x, hxU, hxy⟩ : ∃ x, x ∈ U G w o e r ∧ x ≠ y := by
    by_cases hx : G.src e = y
    · refine ⟨G.dst e, ?_, ?_⟩
      · apply U_mono G w o e hconn hw (Nat.zero_le r)
        simp
      · simpa [hx] using (G.loopless e).symm
    · refine ⟨G.src e, ?_, hx⟩
      apply U_mono G w o e hconn hw (Nat.zero_le r)
      simp
  let ξ : V → ℝ := unitVector x - unitVector y
  have hξ : ξ ∈ Dip (U G w o e r) := by
    constructor
    · intro z hz
      by_cases hzx : z = x
      · exact hzx ▸ hxU
      · by_cases hzy : z = y
        · exact hzy ▸ hyU
        · exact False.elim (hz (by simp [ξ, unitVector, hzx, hzy]))
    · simp [ξ, Finset.sum_sub_distrib]
  have hsupp := dip_potential_support G w o e hconn hw r hξ
  have hpy : potential G w o ξ y = 0 := by
    by_contra hpy
    exact hyA (hsupp hpy)
  have hpv : potential G w o ξ v = 0 := by
    by_contra hpv
    exact hvA (hsupp hpv)
  have hsol := groundedPoisson_pinnedGreen G w o hconn hw ξ (mem_Dip.1 hξ).2
  change weightedLaplacian G w *ᵥ potential G w o ξ = ξ ∧ potential G w o ξ o = 0 at hsol
  let q : V → ℝ := fun z => potential G w o ξ z - potential G w o ξ y
  have hconst (c : ℝ) : weightedLaplacian G w *ᵥ (fun _ : V => c) = 0 := by
    ext z
    simp [GroundedMinimum.weightedLaplacian_mulVec_apply, GroundedMinimum.vertexTerm]
  have hq : weightedLaplacian G w *ᵥ q = unitVector x - unitVector y := by
    change weightedLaplacian G w *ᵥ
      (potential G w o ξ - fun _ => potential G w o ξ y) = ξ
    rw [mulVec_sub, hsol.1, hconst, sub_zero]
  have hqy : q y = 0 := by simp [q]
  have hpos (z : V) (hzy : z ≠ y) : 0 < q z :=
    GroundedMinimum.dipole_pos G w hw x y hxy (hconnDeleted y) q hq hqy hzy
  have hqo : q o = 0 := by simp [q, hsol.2, hpy]
  have hqv : q v = 0 := by simp [q, hpv, hpy]
  by_cases hoy : o = y
  · have hvy : v ≠ y := by
      intro hvy
      exact hov (hoy.trans hvy.symm)
    exact (lt_irrefl 0 (hqv ▸ hpos v hvy))
  · exact lt_irrefl 0 (hqo ▸ hpos o hoy)

end LargeFugacity.ChargeRecursion

end
