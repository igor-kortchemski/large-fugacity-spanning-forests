module

public import ForestCorrelations.Edge.Sectors
public import ForestCorrelations.Edge.Degenerate
public import ForestCorrelations.Forest.Insertion
public import ForestCorrelations.Terminal.ThreeMasses
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Ring

/-!
Candidate statements for the third revision of large_fugacity.tex, with a few
proved reductions. The manuscript's three theorems remain open. See PLAN.md
for the characterization lemmas still needed for the graph encodings.
-/

@[expose] public section
noncomputable section
namespace LargeFugacity
open ForestCorrelations Filter Asymptotics
open scoped Classical

variable {V E : Type} (G : Network V E)

/-- Minimal dependent sets of labels. In particular two parallel labels form a circuit. -/
def Circuit (S : Finset E) : Prop :=
  ¬ IsForest G S ∧ ∀ T : Finset E, T ⊂ S → IsForest G T

def CommonCycle (e f : E) : Prop :=
  ∃ S : Finset E, Circuit G S ∧ e ∈ S ∧ f ∈ S

def Incident (e : E) (x : V) : Prop := G.src e = x ∨ G.dst e = x

/-- Count the fewest labels needed to connect any pair of endpoints.
The minimum is required to be attained, even when it is zero. -/
def EndpointDist (e f : E) (d : ℕ) : Prop :=
  IsLeast {k | ∃ (S : Finset E) (x y : V),
    Incident G e x ∧ Incident G f y ∧ Conn G S x y ∧ S.card = k} d

variable [Fintype V] [Fintype E]

def blockOrder (e : E) : ℕ :=
  (Finset.univ.filter fun x : V =>
    ∃ g, (g = e ∨ CommonCycle G e g) ∧ Incident G g x).card

/-- Here u already includes the fugacity. -/
def cov (u : E → ℝ) (e f : E) : ℝ :=
  prob G u (fun F => e ∈ F ∧ f ∈ F) -
    prob G u (fun F => e ∈ F) * prob G u (fun F => f ∈ F)

def scaledCov (w : E → ℝ) (e f : E) (t : ℝ) : ℝ :=
  cov G (fun g => t * w g) e f

def Decay (w : E → ℝ) (e f : E) (m : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun t => scaledCov G w e f t + c / t ^ m) =O[atTop]
      (fun t : ℝ => 1 / t ^ (m + 1))

/-- The all-fugacities part of Theorem 1.1. -/
def OffCycle : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∀ e f, e ≠ f → ¬ CommonCycle G e f →
    ∀ t : ℝ, 0 < t → scaledCov G w e f t = 0

def MainTarget : Prop :=
  OffCycle ∧
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∃ L : ℝ, 0 ≤ L ∧ ∀ t > L, ∀ e f, e ≠ f →
      scaledCov G w e f t ≤ 0 ∧ (scaledCov G w e f t < 0 ↔ CommonCycle G e f)

def OrderBound : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∀ e f, e ≠ f → CommonCycle G e f →
      ∃ m d : ℕ, Decay G w e f m ∧ EndpointDist G e f d ∧
        m ≤ d ∧ 2 * d + 2 ≤ blockOrder G e

def Sharpness : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Network V E) (e f : E),
      e ≠ f ∧ CommonCycle G e f ∧ blockOrder G e = n ∧
      EndpointDist G e f (n / 2 - 1) ∧ Decay G (fun _ => 1) e f (n / 2 - 1)

def OrderTarget : Prop := OrderBound ∧ Sharpness

/-- Graph restrictions for §6, still on labelled networks. -/
def degree (x : V) : ℕ := (Finset.univ.filter fun i => Incident G i x).card

def SimpleBipartiteGirth (g : ℕ) : Prop :=
  (∀ i j, Link G j (G.src i) (G.dst i) → i = j) ∧
  (∃ color : V → Bool, ∀ i, color (G.src i) ≠ color (G.dst i)) ∧
  (∀ S, Circuit G S → g ≤ S.card)

def Core (g : ℕ) : Prop :=
  SimpleBipartiteGirth G g ∧ (∀ x y, Conn G Finset.univ x y) ∧
  (∀ x, degree G x ≤ 3) ∧ 4 ≤ (Finset.univ.filter fun x => degree G x = 2).card ∧
  ∀ S, Circuit G S →
    3 ≤ (Finset.univ.filter fun x => degree G x = 2 ∧ ∃ i ∈ S, Incident G i x).card

def Cubic (g : ℕ) : Prop :=
  SimpleBipartiteGirth G g ∧ (∀ x, degree G x = 3) ∧ 4 ≤ Fintype.card V ∧
  ∀ S : Finset V, S.card ≤ 2 → ∀ x ∉ S, ∀ y ∉ S, Reach G (fun _ => 1) S x y

def Weighted : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (u : E → ℝ),
    (∀ i, 0 < u i) → ∀ e f, e ≠ f → cov G u e f ≤ 0

def TestAt (P : ∀ {V E : Type}, Network V E → [Fintype V] → [Fintype E] → ℕ → Prop)
    (g : ℕ) (t : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
    P G g → ∀ e f, e ≠ f → cov G (fun _ => t) e f ≤ 0

def CubicTarget : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ Λ : Set ℝ, (∀ t ∈ Λ, 0 < t) → ¬ BddAbove Λ →
    (Weighted ↔ ∀ t ∈ Λ, TestAt Cubic g t)

section Reductions

omit [Fintype V]

/-- Exact normalization of the Rayleigh difference, with the two marked
weights removed from the four coefficients. Includes parallel marks. -/
theorem cov_eq_rayleigh (u : E → ℝ) (hu : ∀ i, 0 ≤ u i) {e f : E} (hef : e ≠ f) :
    let unit := Function.update (Function.update u e 1) f 1
    let A := mass G unit (fun F => e ∉ F ∧ f ∉ F)
    let B := mass G unit (fun F => e ∈ F ∧ f ∉ F)
    let C := mass G unit (fun F => e ∉ F ∧ f ∈ F)
    let D := mass G unit (fun F => e ∈ F ∧ f ∈ F)
    cov G u e f = -(u e * u f) * (B * C - A * D) / mass G u (fun _ => True) ^ 2 := by
  dsimp only
  obtain ⟨hZ, he, hf⟩ := two_label_sector_masses G u e f
  obtain ⟨hA, hB, hC, hD⟩ := two_label_weight_coefficients G u hef (u e) (u f)
  simp only [Function.update_eq_self] at hA hB hC hD
  have hp := total_mass_pos G u hu
  unfold cov prob
  rw [div_mul_div_comm, ← mul_div_mul_right (mass G u (fun F => e ∈ F ∧ f ∈ F))
    (mass G u (fun _ => True)) hp.ne', ← sub_div, sq]
  congr 1
  rw [he, hf, hZ, hA, hB, hC, hD]
  ring

theorem marginal_pos (u : E → ℝ) (hu : ∀ i, 0 < u i) (e : E) :
    0 < prob G u (fun F => e ∈ F) := by
  have hn : ∀ i, 0 ≤ u i := fun i => (hu i).le
  apply div_pos _ (total_mass_pos G u hn)
  apply (mass_pos_iff G u hn _).mpr
  refine ⟨{e}, ?_, Finset.mem_singleton_self _, fun i _ => hu i⟩
  have he : e ∉ (∅ : Finset E) := Finset.notMem_empty _
  exact (isForest_insert_iff G he).mpr
    ⟨isForest_empty G, fun h => G.loopless e ((conn_empty_iff G _ _).mp h)⟩

theorem parallel_strict (u : E → ℝ) (hu : ∀ i, 0 < u i) {e f : E} (hef : e ≠ f)
    (hp : Link G f (G.src e) (G.dst e)) : cov G u e f < 0 := by
  unfold cov
  rw [edge_joint_eq_zero G u (fun i => (hu i).le) hef (.inr (.inr hp))]
  exact sub_neg.mpr (mul_pos (marginal_pos G u hu e) (marginal_pos G u hu f))

theorem eventually_negative {w : E → ℝ} {e f : E} {m : ℕ} (h : Decay G w e f m) :
    ∀ᶠ t in atTop, scaledCov G w e f t < 0 := by
  obtain ⟨c, hc, hO⟩ := h
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  filter_upwards [hC, eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (C / c)]
    with t ht ht0 htC
  have hpow : 0 < t ^ m := pow_pos ht0 _
  have hnext : 0 < 1 / t ^ (m + 1) := one_div_pos.mpr (pow_pos ht0 _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hnext] at ht
  have hlt : C * (1 / t ^ (m + 1)) < c / t ^ m := by
    rw [← mul_div_assoc, mul_one, pow_succ, mul_comm (t ^ m), ← div_div,
      div_lt_div_iff_of_pos_right hpow, div_lt_iff₀ ht0, mul_comm c]
    exact (div_lt_iff₀ hc).mp htC
  exact lt_of_add_lt_add_right (by
    rw [zero_add]
    exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt ht hlt))

/-- Finite intersection across the marked labels places the threshold
before both marks. The two substantive inputs are still open. -/
theorem main_of_order (hoff : OffCycle) (horder : OrderBound) : MainTarget := by
  refine ⟨hoff, ?_⟩
  intro V E _ _ G w hw
  have hall : ∀ᶠ t in atTop, ∀ e f, e ≠ f →
      scaledCov G w e f t ≤ 0 ∧ (scaledCov G w e f t < 0 ↔ CommonCycle G e f) := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun f => ?_
    by_cases h : e = f
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    by_cases hc : CommonCycle G e f
    · obtain ⟨_, _, hd, _⟩ := horder G w hw e f h hc
      exact (eventually_negative G hd).mono fun _ ht _ => ⟨ht.le, iff_of_true ht hc⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    intro _
    rw [hoff G w hw e f h hc t ht]
    exact ⟨le_rfl, iff_of_false (lt_irrefl _) hc⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hall
  exact ⟨max 0 L, le_max_left _ _, fun t ht => hL t ((le_max_right _ _).trans ht.le)⟩

/-- These two inputs are the sign consequences required of 6.1 and 6.3. -/
theorem cubic_of_reductions
    (approx : ∀ g, 3 ≤ g → ¬ Weighted → ∀ᶠ t in atTop, ¬ TestAt Core g t)
    (complete : ∀ g, 3 ≤ g → ∀ t, 0 < t → TestAt Cubic g t → TestAt Core g t) :
    CubicTarget := by
  intro g hg Λ hpos hunb
  constructor
  · intro h t ht V E _ _ G _ e f hef
    exact h G (fun _ => t) (fun _ => hpos t ht) e f hef
  · intro h
    by_contra hbad
    obtain ⟨L, hL⟩ := eventually_atTop.1 (approx g hg hbad)
    obtain ⟨t, ht, hLt⟩ := not_bddAbove_iff.mp hunb L
    exact hL t hLt.le (complete g hg t (hpos t ht) (h t ht))

end Reductions
end LargeFugacity
