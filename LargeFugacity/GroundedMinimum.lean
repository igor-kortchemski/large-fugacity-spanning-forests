module

public import LargeFugacity.Pinned
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic

/-!
# The strong minimum principle for a grounded dipole

The sink is grounded at zero.  Connectivity is expressed by `Reach` on the
network with the singleton containing the sink deleted.  No assumption on any
other component is needed.
-/

@[expose] public section

noncomputable section

namespace LargeFugacity.GroundedMinimum

open ForestCorrelations LargeFugacity.Pinned Matrix

universe u v

variable {V : Type u} {E : Type v}

/-- The contribution of an edge to the weighted Laplace equation at `x`. -/
def vertexTerm [DecidableEq V] (G : Network V E) (w : E → ℝ) (p : V → ℝ) (x : V) (e : E) : ℝ :=
  w e * (bipole G e (R := ℝ)) x * (p (G.src e) - p (G.dst e))

/-- Weighted Laplace equation at one vertex, written as a sum of oriented
edge contributions. -/
theorem weightedLaplacian_mulVec_apply [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p : V → ℝ) (x : V) :
    (weightedLaplacian G w *ᵥ p) x = ∑ e, vertexTerm G w p x e := by
  simp [weightedLaplacian, vertexTerm, sum_mulVec, smul_mulVec, vecMulVec_mulVec, mul_assoc]

/-- The vertexwise equation for a unit dipole from `x` to `y`. -/
theorem dipole_vertexEquation [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y) (z : V) :
    ∑ e, vertexTerm G w p z e = unitVector x z - unitVector y z := by
  rw [← weightedLaplacian_mulVec_apply]
  exact congrFun hp z

private theorem harmonic_vertexEquation [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    ∑ e, vertexTerm G w p z e = 0 := by
  rw [dipole_vertexEquation G w x y p hp]
  simp [unitVector, hzx, hzy]

private theorem source_vertexEquation [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y) (hxy : x ≠ y) :
    ∑ e, vertexTerm G w p x e = 1 := by
  rw [dipole_vertexEquation G w x y p hp]
  simp [unitVector, hxy]

private theorem vertexTerm_nonpos_of_min [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) (p : V → ℝ) {m : V}
    (hmin : ∀ z, p m ≤ p z) (e : E) : vertexTerm G w p m e ≤ 0 := by
  classical
  by_cases hs : G.src e = m
  · by_cases hd : G.dst e = m
    · exact (G.loopless e (hs.trans hd.symm)).elim
    · simp [vertexTerm, bipole, unitVector, hs, hd]
      exact mul_nonpos_of_nonneg_of_nonpos (hw e).le (sub_nonpos.mpr (hmin _))
  · by_cases hd : G.dst e = m
    · simp [vertexTerm, bipole, unitVector, hs, hd]
      have h := mul_nonneg (hw e).le (sub_nonneg.mpr (hmin (G.src e)))
      nlinarith
    · simp [vertexTerm, bipole, unitVector, hs, hd]

private theorem eq_of_vertexTerm_eq_zero_of_link [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (p : V → ℝ) {m z : V} {e : E}
    (hwe : 0 < w e) (hlink : Link G e m z)
    (hzero : vertexTerm G w p m e = 0) : p z = p m := by
  rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · have hmz : m ≠ z := by simpa only [hs, hd] using G.loopless e
    simp [vertexTerm, bipole, unitVector, hs, hd, hmz, ne_of_gt hwe] at hzero
    exact (sub_eq_zero.mp hzero).symm
  · have hmz : m ≠ z := by simpa only [hs, hd] using (G.loopless e).symm
    simp [vertexTerm, bipole, unitVector, hs, hd, hmz, ne_of_gt hwe] at hzero
    exact sub_eq_zero.mp hzero

private theorem source_not_min [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    (hxy : x ≠ y) {m : V} (hmin : ∀ z, p m ≤ p z) : m ≠ x := by
  intro hmx
  subst m
  have hsum := source_vertexEquation G w x y p hp hxy
  have hnonpos : ∑ e, vertexTerm G w p x e ≤ 0 :=
    Finset.sum_nonpos fun e _ => vertexTerm_nonpos_of_min G w hw p hmin e
  linarith

/-- A global minimum propagates across one positive edge avoiding the sink. -/
private theorem eq_of_min_of_link [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    (hxy : x ≠ y) {a b : V} (hmin : ∀ z, p a ≤ p z)
    (hab : a ∉ ({y} : Finset V) ∧ b ∉ ({y} : Finset V) ∧ ∃ e, 0 < w e ∧ Link G e a b) : p b = p a := by
  obtain ⟨hay, hby, e, hwe, hlink⟩ := hab
  have hax : a ≠ x := source_not_min G w hw x y p hp hxy hmin
  have hsum := harmonic_vertexEquation G w x y p hp hax (by simpa using hay)
  have he : vertexTerm G w p a e = 0 :=
    (Finset.sum_eq_zero_iff_of_nonpos
      (fun e _ => vertexTerm_nonpos_of_min G w hw p hmin e)).mp hsum e (Finset.mem_univ e)
  exact eq_of_vertexTerm_eq_zero_of_link G w p hwe hlink he

/-- A minimum value propagates along every positive-weight connection
avoiding the grounded sink. -/
private theorem eq_of_min_of_reach [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e)
    (x y : V) (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    (hxy : x ≠ y) {m : V} (hmin : ∀ z, p m ≤ p z) {z : V}
    (hmz : Reach G w {y} m z) : p z = p m := by
  let r : V → V → Prop := fun a b =>
    a ∉ ({y} : Finset V) ∧ b ∉ ({y} : Finset V) ∧ ∃ e, 0 < w e ∧ Link G e a b
  let _ : Std.Symm r :=
    { symm := by
        intro a b h
        obtain ⟨ha, hb, e, hwe, hlink⟩ := h
        refine ⟨hb, ha, e, hwe, ?_⟩
        rcases hlink with h | h
        · exact Or.inr h
        · exact Or.inl h }
  obtain ⟨hmy, hzy, hmz⟩ := hmz
  change Relation.EqvGen r m z at hmz
  clear hmy hzy
  have hwalk : Relation.ReflTransGen r m z := by
    rw [← Relation.EqvGen.eqvGen_eq_reflTransGen]
    exact hmz
  clear hmz
  induction hwalk with
  | refl => rfl
  | @tail b c hab hbc ih =>
      have hba : p b = p m := ih
      have hminb : ∀ a, p b ≤ p a := by
        intro a
        rw [hba]
        exact hmin a
      exact (eq_of_min_of_link G w hw x y p hp hxy hminb hbc).trans hba

/-- A grounded unit dipole is nonnegative on a positively weighted network
whose vertices other than the sink lie in one `Reach` component. -/
theorem dipole_nonneg [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) (x y : V)
    (hxy : x ≠ y)
    (hconn : ∀ a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    (hpy : p y = 0) (z : V) : 0 ≤ p z := by
  let _ : Nonempty V := ⟨x⟩
  obtain ⟨m, hmin⟩ := Finite.exists_min p
  suffices 0 ≤ p m from this.trans (hmin z)
  by_contra hmin0
  have hmlt : p m < 0 := lt_of_not_ge hmin0
  have hmy : m ≠ y := by
    intro hmy
    subst m
    linarith
  have hpx : p x = p m := eq_of_min_of_reach G w hw x y p hp hxy hmin (hconn m x hmy hxy)
  have hminx : ∀ a, p x ≤ p a := by
    intro a
    rw [hpx]
    exact hmin a
  exact (source_not_min G w hw x y p hp hxy hminx) rfl

/-- Strict positivity of a grounded unit dipole away from its sink.  The sink
is at zero, the source charge is `+1`, and the sink charge is `-1`. -/
theorem dipole_pos [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) (x y : V)
    (hxy : x ≠ y)
    (hconn : ∀ a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    (p : V → ℝ)
    (hp : weightedLaplacian G w *ᵥ p = unitVector x - unitVector y)
    (hpy : p y = 0) {z : V} (hzy : z ≠ y) : 0 < p z := by
  have hz0 := dipole_nonneg G w hw x y hxy hconn p hp hpy z
  rcases hz0.eq_or_lt with hz | hz
  · have hmin : ∀ a, p z ≤ p a := by
      intro a
      rw [← hz]
      exact dipole_nonneg G w hw x y hxy hconn p hp hpy a
    have hpx : p x = p z := eq_of_min_of_reach G w hw x y p hp hxy hmin (hconn z x hzy hxy)
    have hminx : ∀ a, p x ≤ p a := by
      intro a
      rw [hpx]
      exact hmin a
    exact ((source_not_min G w hw x y p hp hxy hminx) rfl).elim
  · exact hz

/-- The pinned-Green potential of a unit dipole is strictly positive away
from its grounded sink. -/
theorem pinnedGreen_dipole_pos [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) (w : E → ℝ) (hw : ∀ e, 0 < w e) (x y : V)
    (hxy : x ≠ y)
    (hconnAll : ∀ a b : V, Conn G Finset.univ a b)
    (hconn : ∀ a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    {z : V} (hzy : z ≠ y) :
    0 < (pinnedGreen G w y *ᵥ (unitVector x - unitVector y)) z := by
  classical
  let ξ : V → ℝ := unitVector x - unitVector y
  have hξ : ∑ a, ξ a = 0 := by
    simp [ξ, unitVector, Finset.sum_sub_distrib, Pi.single_apply]
  have hsol := groundedPoisson_pinnedGreen G w y hconnAll hw ξ hξ
  exact dipole_pos G w hw x y hxy hconn _ hsol.1 hsol.2 hzy

end LargeFugacity.GroundedMinimum

end
