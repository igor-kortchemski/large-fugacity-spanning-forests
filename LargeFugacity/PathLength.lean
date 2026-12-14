module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long paths with prescribed parity

This module contains the real-analytic part of the long-path construction in
`large_fugacity.tex` (Lemma 6.1).  No logarithms or rounding are used: the
length is literally the least positive integer of the requested parity whose
power is below the target.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.PathLength

open Filter
open scoped Classical Topology

/-- The probability associated with fugacity `t`. -/
def p (t : ℝ) : ℝ := t / (1 + t)

/-- The target probability associated with effective weight `w`. -/
def q (w : ℝ) : ℝ := w / (1 + w)

/-- The effective weight associated with a path probability `x`. -/
def effectiveWeight (x : ℝ) : ℝ := x / (1 - x)

/-- Integers of the requested parity whose power is at most `target`. -/
def Admissible (prob target : ℝ) (residue n : ℕ) : Prop :=
  0 < n ∧ n % 2 = residue % 2 ∧ prob ^ n ≤ target

/-- The least positive admissible length, with value zero if none exists. -/
noncomputable def leastLength (prob target : ℝ) (residue : ℕ) : ℕ :=
  if h : ∃ n, Admissible prob target residue n then Nat.find h else 0

lemma p_pos {t : ℝ} (ht : 0 < t) : 0 < p t := by
  exact div_pos ht (by linarith)

lemma p_lt_one {t : ℝ} (ht : 0 < t) : p t < 1 := by
  rw [p, div_lt_one (by linarith)]
  linarith

lemma q_pos {w : ℝ} (hw : 0 < w) : 0 < q w := by
  exact div_pos hw (by linarith)

lemma q_lt_one {w : ℝ} (hw : 0 < w) : q w < 1 := by
  rw [q, div_lt_one (by linarith)]
  linarith

lemma tendsto_p : Tendsto p atTop (𝓝 1) := by
  have hadd : Tendsto (fun t : ℝ => 1 + t) atTop atTop := by
    simpa [add_comm] using (tendsto_atTop_add_const_right atTop 1 tendsto_id)
  have hinv : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hadd
  have heq : p =ᶠ[atTop] fun t : ℝ => 1 - (1 + t)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [p]
    field_simp
    ring
  simpa using (tendsto_const_nhds.sub hinv).congr' heq.symm

lemma effectiveWeight_q {w : ℝ} (hw : 0 < w) : effectiveWeight (q w) = w := by
  rw [effectiveWeight, q]
  field_simp
  ring

lemma exists_admissible {prob target : ℝ} (hprob : 0 < prob) (hprob_one : prob < 1)
    (htarget : 0 < target) (residue : ℕ) :
    ∃ n, Admissible prob target residue n := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one htarget
    (pow_lt_one₀ hprob.le hprob_one (by norm_num : 2 ≠ 0))
  refine ⟨residue % 2 + 2 * (k + 1), by omega, ?_, ?_⟩
  · simp [Nat.add_mod]
  · calc
      prob ^ (residue % 2 + 2 * (k + 1)) ≤ prob ^ (2 * k) :=
        pow_le_pow_of_le_one hprob.le hprob_one.le (by omega)
      _ = (prob ^ 2) ^ k := by rw [pow_mul]
      _ ≤ target := hk.le

lemma leastLength_spec {prob target : ℝ} {residue : ℕ}
    (h : ∃ n, Admissible prob target residue n) :
    Admissible prob target residue (leastLength prob target residue) := by
  classical
  unfold leastLength
  split_ifs
  exact Nat.find_spec h

lemma not_admissible_of_lt {prob target : ℝ} {residue : ℕ}
    (h : ∃ n, Admissible prob target residue n) {m : ℕ}
    (hm : m < leastLength prob target residue) : ¬ Admissible prob target residue m := by
  classical
  unfold leastLength at hm
  split_ifs at hm
  exact Nat.find_min h hm

lemma eventually_leastLength_spec {w : ℝ} (hw : 0 < w) (residue : ℕ) :
    ∀ᶠ t : ℝ in atTop, Admissible (p t) (q w) residue
      (leastLength (p t) (q w) residue) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact leastLength_spec (exists_admissible (p_pos ht) (p_lt_one ht) (q_pos hw) residue)

/-- Least admissible lengths of either parity tend to infinity. -/
theorem tendsto_leastLength {w : ℝ} (hw : 0 < w) (residue : ℕ) :
    Tendsto (fun t : ℝ => leastLength (p t) (q w) residue) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  have hpow : Tendsto (fun t : ℝ => p t ^ N) atTop (𝓝 1) := by
    simpa using tendsto_p.pow N
  filter_upwards [(tendsto_order.1 hpow).1 (q w) (q_lt_one hw),
    eventually_leastLength_spec hw residue, eventually_gt_atTop (0 : ℝ)] with t hN hs ht
  by_contra hle
  have hle' : leastLength (p t) (q w) residue ≤ N := by omega
  have hmono : p t ^ N ≤ p t ^ leastLength (p t) (q w) residue :=
    pow_le_pow_of_le_one (p_pos ht).le (p_lt_one ht).le hle'
  exact (not_lt_of_ge (hmono.trans hs.2.2)) hN

/-- Eventually the least admissible power lies in `(prob² * target, target]`. -/
theorem eventually_pow_bounds {w : ℝ} (hw : 0 < w) (residue : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      p t ^ 2 * q w < p t ^ leastLength (p t) (q w) residue ∧
        p t ^ leastLength (p t) (q w) residue ≤ q w := by
  have hbig : ∀ᶠ t : ℝ in atTop, 2 < leastLength (p t) (q w) residue :=
    (tendsto_atTop.1 (tendsto_leastLength hw residue)) 3
  have hbig' : ∀ᶠ t : ℝ in atTop, 2 < leastLength (p t) (q w) residue :=
    hbig.mono fun _ h => by omega
  filter_upwards [eventually_leastLength_spec hw residue, hbig',
    eventually_gt_atTop (0 : ℝ)] with t hs hn ht
  refine ⟨?_, hs.2.2⟩
  let n := leastLength (p t) (q w) residue
  have hprev : n - 2 < n := by omega
  have hnot := not_admissible_of_lt
    (exists_admissible (p_pos ht) (p_lt_one ht) (q_pos hw) residue) hprev
  have hs' : Admissible (p t) (q w) residue n := hs
  have hpar : (n - 2) % 2 = residue % 2 := by
    rw [show n = n - 2 + 2 by omega] at hs'
    simpa [Nat.add_mod] using hs'.2.1
  have hlt : q w < p t ^ (n - 2) := by
    by_contra! hle
    exact hnot ⟨by omega, hpar, hle⟩
  calc
    p t ^ 2 * q w < p t ^ 2 * p t ^ (n - 2) :=
      mul_lt_mul_of_pos_left hlt (pow_pos (p_pos ht) 2)
    _ = p t ^ n := by rw [← pow_add]; congr 1; omega

lemma effectiveWeight_mono {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    effectiveWeight x ≤ effectiveWeight y := by
  rw [effectiveWeight, effectiveWeight, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The effective weights of the least prescribed-parity paths tend to `w`. -/
theorem tendsto_effectiveWeight {w : ℝ} (hw : 0 < w) (residue : ℕ) :
    Tendsto (fun t : ℝ => effectiveWeight
      (p t ^ leastLength (p t) (q w) residue)) atTop (𝓝 w) := by
  have hbase : Tendsto (fun t : ℝ => p t ^ 2 * q w) atTop (𝓝 (q w)) := by
    simpa using tendsto_p.pow 2 |>.mul_const (q w)
  have hlower : Tendsto (fun t : ℝ => effectiveWeight (p t ^ 2 * q w)) atTop
      (𝓝 (effectiveWeight (q w))) := by
    exact hbase.div (tendsto_const_nhds.sub hbase)
      (sub_ne_zero.mpr (ne_of_gt (q_lt_one hw)))
  have hlower' : Tendsto (fun t : ℝ => effectiveWeight (p t ^ 2 * q w)) atTop
      (𝓝 w) := by
    simpa only [effectiveWeight_q hw] using hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_pow_bounds hw residue,
      eventually_leastLength_spec hw residue] with t hb hs
    exact effectiveWeight_mono hb.1.le (hs.2.2.trans_lt (q_lt_one hw))
  · filter_upwards [eventually_leastLength_spec hw residue] with t hs
    exact (effectiveWeight_mono hs.2.2 (q_lt_one hw)).trans_eq (effectiveWeight_q hw)

end LargeFugacity.PathLength

end
