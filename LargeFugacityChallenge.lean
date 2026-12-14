module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Large fugacity in random spanning forests

The finite labelled forest law and the statements `thm:main`, `thm:order`,
and `thm:cubic`. The forest model follows the
[ForestCorrelations challenge](https://github.com/igor-kortchemski/forest-correlations/blob/44cb4121aca1031932982aed7d6b3426ac37c440/Challenge.lean)
(Apache-2.0).
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace ForestCorrelations

universe u v

/-- An arbitrary choice of order for the two ends of each undirected edge. -/
structure Network (V : Type u) (E : Type v) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e

section Model

variable {V : Type u} {E : Type v} (G : Network V E) (w : E → ℝ)

/-- The label joins the two vertices in either orientation. -/
def Link (e : E) (x y : V) : Prop :=
  (G.src e = x ∧ G.dst e = y) ∨ (G.src e = y ∧ G.dst e = x)

/-- Connectivity using only the selected labels. -/
def Conn (F : Finset E) : V → V → Prop :=
  Relation.EqvGen (fun x y => ∃ e ∈ F, Link G e x y)

/-- Every chosen label is a bridge. Isolated vertices are retained. -/
def IsForest (F : Finset E) : Prop :=
  ∀ e ∈ F, ¬ Conn G (F.erase e) (G.src e) (G.dst e)

/-- Positive connectivity in the graph induced outside S. -/
def Reach (S : Finset V) (x y : V) : Prop :=
  x ∉ S ∧ y ∉ S ∧
    Relation.EqvGen (fun i j => i ∉ S ∧ j ∉ S ∧ ∃ e, 0 < w e ∧ Link G e i j) x y

variable [Fintype E]

/-- Total product weight of the forests satisfying the event. -/
def mass (P : Finset E → Prop) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset E).powerset.filter (fun F => IsForest G F ∧ P F),
    ∏ e ∈ F, w e

/-- Forest mass divided by the total mass. -/
def prob (P : Finset E → Prop) : ℝ := mass G w P / mass G w (fun _ => True)

end Model
end ForestCorrelations

namespace LargeFugacity
open ForestCorrelations Filter Asymptotics
open scoped Classical

variable {V E : Type} (G : Network V E)

/-- Minimal dependent sets of labels. In particular two parallel labels form a circuit. -/
def Circuit (S : Finset E) : Prop :=
  ¬ IsForest G S ∧ ∀ T : Finset E, T ⊂ S → IsForest G T

/-- The two labels lie in a common circuit. -/
def CommonCycle (e f : E) : Prop :=
  ∃ S : Finset E, Circuit G S ∧ e ∈ S ∧ f ∈ S

/-- The vertex is an endpoint of the label. -/
def Incident (e : E) (x : V) : Prop := G.src e = x ∨ G.dst e = x

/-- Count the fewest labels needed to connect any pair of endpoints.
The minimum is required to be attained, even when it is zero. -/
def EndpointDist (e f : E) (d : ℕ) : Prop :=
  IsLeast {k | ∃ (S : Finset E) (x y : V),
    Incident G e x ∧ Incident G f y ∧ Conn G S x y ∧ S.card = k} d

variable [Fintype V] [Fintype E]

/-- The number of vertices incident to the label or an edge sharing a circuit with it. -/
def blockOrder (e : E) : ℕ :=
  (Finset.univ.filter fun x : V =>
    ∃ g, (g = e ∨ CommonCycle G e g) ∧ Incident G g x).card

/-- Here u already includes the fugacity. -/
def cov (u : E → ℝ) (e f : E) : ℝ :=
  prob G u (fun F => e ∈ F ∧ f ∈ F) -
    prob G u (fun F => e ∈ F) * prob G u (fun F => f ∈ F)

/-- Inclusion covariance after multiplying all weights by the fugacity. -/
def scaledCov (w : E → ℝ) (e f : E) (t : ℝ) : ℝ :=
  cov G (fun g => t * w g) e f

/-- A negative leading term of order `t⁻ᵐ` and an error of the next order. -/
def Decay (w : E → ℝ) (e f : E) (m : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    (fun t => scaledCov G w e f t + c / t ^ m) =O[atTop]
      (fun t : ℝ => 1 / t ^ (m + 1))

/-- The all-fugacities part of `thm:main`. -/
def OffCycle : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∀ e f, e ≠ f → ¬ CommonCycle G e f →
    ∀ t : ℝ, 0 < t → scaledCov G w e f t = 0

/-- Eventual nonpositive covariance, with strictness exactly on common circuits. -/
def MainTarget : Prop :=
  OffCycle ∧
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∃ L : ℝ, 0 ≤ L ∧ ∀ t > L, ∀ e f, e ≠ f →
      scaledCov G w e f t ≤ 0 ∧ (scaledCov G w e f t < 0 ↔ CommonCycle G e f)

/-- Bounds on the decay exponent and the endpoint distance. -/
def OrderBound : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (w : E → ℝ),
    (∀ i, 0 < w i) → ∀ e f, e ≠ f → CommonCycle G e f →
      ∃ m d : ℕ, Decay G w e f m ∧ EndpointDist G e f d ∧
        m ≤ d ∧ 2 * d + 2 ≤ blockOrder G e

/-- Networks attaining the order bound for each block size. -/
def Sharpness : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Network V E) (e f : E),
      e ≠ f ∧ CommonCycle G e f ∧ blockOrder G e = n ∧
      EndpointDist G e f (n / 2 - 1) ∧ Decay G (fun _ => 1) e f (n / 2 - 1)

/-- The decay-order bounds and their sharpness. -/
def OrderTarget : Prop := OrderBound ∧ Sharpness

/-- The number of labels incident to the vertex. -/
def degree (x : V) : ℕ := (Finset.univ.filter fun i => Incident G i x).card

/-- Simplicity, bipartiteness, and a lower bound on circuit size. -/
def SimpleBipartiteGirth (g : ℕ) : Prop :=
  (∀ i j, Link G j (G.src i) (G.dst i) → i = j) ∧
  (∃ color : V → Bool, ∀ i, color (G.src i) ≠ color (G.dst i)) ∧
  (∀ S, Circuit G S → g ≤ S.card)

/-- Cubic test graphs that remain positively connected after deleting up to two vertices. -/
def Cubic (g : ℕ) : Prop :=
  SimpleBipartiteGirth G g ∧ (∀ x, degree G x = 3) ∧ 4 ≤ Fintype.card V ∧
  ∀ S : Finset V, S.card ≤ 2 → ∀ x ∉ S, ∀ y ∉ S, Reach G (fun _ => 1) S x y

/-- Nonpositive edge-inclusion covariance for all positive weights. -/
def Weighted : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E) (u : E → ℝ),
    (∀ i, 0 < u i) → ∀ e f, e ≠ f → cov G u e f ≤ 0

/-- Nonpositive edge-inclusion covariance at a fixed constant weight. -/
def TestAt (P : ∀ {V E : Type}, Network V E → [Fintype V] → [Fintype E] → ℕ → Prop)
    (g : ℕ) (t : ℝ) : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
    P G g → ∀ e f, e ≠ f → cov G (fun _ => t) e f ≤ 0

/-- Equivalence with cubic tests at any unbounded set of positive weights. -/
def CubicTarget : Prop :=
  ∀ g : ℕ, 3 ≤ g → ∀ Λ : Set ℝ, (∀ t ∈ Λ, 0 < t) → ¬ BddAbove Λ →
    (Weighted ↔ ∀ t ∈ Λ, TestAt Cubic g t)

-- The three proof holes are the declarations selected by Comparator.
set_option warn.sorry false in
/-- Eventual negative correlation and the common-circuit criterion (`thm:main`). -/
theorem largeFugacity : MainTarget := by sorry

set_option warn.sorry false in
/-- The order bounds and their sharpness (`thm:order`). -/
theorem decayOrder : OrderTarget := by sorry

set_option warn.sorry false in
/-- Reduction to unweighted cubic tests (`thm:cubic`). -/
theorem cubicEquivalence : CubicTarget := by sorry

end LargeFugacity
