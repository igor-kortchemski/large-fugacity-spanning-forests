module

public import LargeFugacity.ChargeRecursion
public import LargeFugacity.Circuit
public import LargeFugacity.CovarianceBridge

/-!
# A positive voltage test within the endpoint distance

Zero tests grow the charge support across each edge on a connecting walk.
-/

@[expose] public section
noncomputable section

namespace LargeFugacity.FirstVoltage

open ForestCorrelations Circuit ChargeRecursion
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
variable (G : Network V E) (w : E → ℝ) (e f : E)

/-- Every voltage test is nonnegative. -/
theorem voltageSquareSum_nonneg (hw : ∀ i, 0 < w i) (o v : V) (r : ℕ) :
    0 ≤ voltageSquareSum G w o e v r := by
  unfold voltageSquareSum
  apply List.sum_nonneg
  intro y hy
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
  exact mul_nonneg (positiveWeights_families G w o e hw r c hc).le (sq_nonneg _)

/-- If the indicated consecutive tests vanish, one edge of the walk can be
traversed for each step of the charge iteration. -/
theorem walk_end_mem_U
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    {o v : V} (hov : o ≠ v) {a b : V} (p : Circuit.LabelledWalk G a b)
    (k : ℕ) (ha : a ∈ U G w o e k)
    (hzero : ∀ r, k ≤ r → r < k + p.edges.length → voltageSquareSum G w o e v r = 0) :
    b ∈ U G w o e (k + p.edges.length) := by
  induction p generalizing k with
  | nil a => simpa using ha
  | @cons a x b i hi p ih =>
      have hk : voltageSquareSum G w o e v k = 0 :=
        hzero k le_rfl (by simp)
      have hv : v ∉ A G w o e k := fun hv =>
        not_mem_A_succ_of_voltageSquareSum_eq_zero G w o e hconn hw hk
          (A_mono_succ G w o e k hv)
      have ha' := U_subset_A_succ_of_voltageSquareSum_eq_zero G w o e hconn hw hov hv hk hdel ha
      have hx : x ∈ U G w o e (k + 1) := by
        rw [U_succ]
        right
        rcases hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact ⟨i, Or.inr ⟨h₂, h₁ ▸ ha'⟩⟩
        · exact ⟨i, Or.inl ⟨h₁, h₂ ▸ ha'⟩⟩
      have hlen : k + (Circuit.LabelledWalk.cons i hi p).edges.length = k + 1 + p.edges.length := by
        simp only [Circuit.LabelledWalk.edges_cons, List.length_cons]
        omega
      rw [hlen]
      exact ih (k + 1) hx (fun r hr hlen' => hzero r (by omega) (by omega))

/-- The first strictly positive voltage test is at most the length of any
walk joining the endpoint sets. Grounding and the probe use the two ends of
the second marked label. -/
theorem first_positive_of_walk
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    {a b : V} (ha : Incident G e a) (hb : Incident G f b)
    (p : Circuit.LabelledWalk G a b) :
    let o := G.src f
    let v := G.dst f
    ∃ m ≤ p.edges.length, 0 < voltageSquareSum G w o e v m ∧
      (∀ j < m, voltageSquareSum G w o e v j = 0) ∧ v ∉ A G w o e m := by
  dsimp only
  let o := G.src f
  let v := G.dst f
  have hov : o ≠ v := G.loopless f
  let C := voltageSquareSum G w o e v
  have hex : ∃ m, m ≤ p.edges.length ∧ 0 < C m := by
    by_contra hn
    have hz (r : ℕ) (hr : r ≤ p.edges.length) : C r = 0 :=
      le_antisymm (le_of_not_gt fun h => hn ⟨r, hr, h⟩)
        (voltageSquareSum_nonneg G w e hw o v r)
    have ha₀ : a ∈ U G w o e 0 := by
      rw [U_zero]
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, Incident, eq_comm] using ha
    have hp : b ∈ U G w o e p.edges.length := by
      simpa only [zero_add] using
        walk_end_mem_U G w e hconn hw hdel hov p 0 ha₀
          (fun r _ hr => hz r (by omega))
    have hC := hz p.edges.length le_rfl
    have hv := not_mem_A_succ_of_voltageSquareSum_eq_zero G w o e hconn hw hC
    have hv' : v ∉ A G w o e p.edges.length := fun h =>
      hv (A_mono_succ G w o e p.edges.length h)
    have hbp := U_subset_A_succ_of_voltageSquareSum_eq_zero
      G w o e hconn hw hov hv' hC hdel hp
    rcases hb with ho | hvb
    · have ho' : o = b := ho
      exact not_mem_A G w o e hconn hw _
        (Eq.mpr (congrArg (fun x => x ∈ A G w o e (p.edges.length + 1)) ho') hbp)
    · have hv' : v = b := hvb
      exact hv (Eq.mpr (congrArg (fun x => x ∈ A G w o e (p.edges.length + 1)) hv') hbp)
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hprev (j : ℕ) (hj : j < m) : C j = 0 :=
    le_antisymm (le_of_not_gt fun h =>
      (Nat.find_min hex hj) ⟨hj.le.trans hm.1, h⟩)
      (voltageSquareSum_nonneg G w e hw o v j)
  refine ⟨m, hm.1, hm.2, hprev, ?_⟩
  cases hm' : m with
  | zero => simp [A_zero]
  | succ k =>
      exact not_mem_A_succ_of_voltageSquareSum_eq_zero G w o e hconn hw
        (hprev k (by omega))

/-- Sharpen the walk bound to the attained endpoint-set distance in the
statement of Theorem 1.2. -/
theorem first_positive_of_endpointDist
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    {d : ℕ} (hd : EndpointDist G e f d) :
    let o := G.src f
    let v := G.dst f
    ∃ m ≤ d, 0 < voltageSquareSum G w o e v m ∧
      (∀ j < m, voltageSquareSum G w o e v j = 0) ∧ v ∉ A G w o e m := by
  obtain ⟨S, a, b, ha, hb, hab, hs⟩ := hd.1
  obtain ⟨p⟩ := (Circuit.conn_iff_exists_labelledPath G).mp hab
  have hsub : p.labelFinset ⊆ S := fun i hi => p.labels_subset i (List.mem_toFinset.mp hi)
  have hle : p.walk.edges.length ≤ d := by
    rw [← p.card_labelFinset, ← hs]
    exact Finset.card_le_card hsub
  obtain ⟨m, hm, hc, hz, hv⟩ := first_positive_of_walk G w e f hconn hw hdel ha hb p.walk
  exact ⟨m, hm.trans hle, hc, hz, hv⟩

/-- On a vertex-deletion-connected network, the singleton response formula
implies the decay assertion with exponent bounded by endpoint distance. -/
theorem decay_within_distance_of_response [Nonempty V]
    (hconn : ∀ x y, Conn G Finset.univ x y) (hw : ∀ i, 0 < w i)
    (hdel : ∀ y a b : V, a ≠ y → b ≠ y → Reach G w {y} a b)
    (hef : e ≠ f) {d : ℕ} (hd : EndpointDist G e f d)
    (hresponse : ∀ r, G.dst f ∉ A G w (G.src f) e r →
      Polynomial.X ^ (r + 1) ∣ ForestReflection.rayleighNumerator G w e f -
        Polynomial.C ((ForestGrade.normalizedForestPolynomial G w).coeff 0 ^ 2 *
          voltageSquareSum G w (G.src f) e (G.dst f) r) * Polynomial.X ^ r) :
    ∃ m ≤ d, Decay G w e f m := by
  obtain ⟨m, hm, hC, _, hv⟩ := first_positive_of_endpointDist G w e f hconn hw hdel hd
  have hT := ForestGrade.coeff_zero_normalizedForestPolynomial_pos G w hw hconn
  have hdiv := Polynomial.X_pow_dvd_iff.mp (hresponse m hv)
  have hgrade : ∀ j < m, (ForestReflection.rayleighNumerator G w e f).coeff j = 0 := by
    intro j hj
    have h := hdiv j (Nat.lt_succ_of_lt hj)
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at h
    simpa [Nat.ne_of_lt hj, (Nat.ne_of_lt hj).symm] using h
  have hlead := hdiv m (Nat.lt_succ_self m)
  have hpos : 0 < (ForestReflection.rayleighNumerator G w e f).coeff m := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hlead
    simp only [ite_true, mul_one, sub_eq_zero] at hlead
    rw [hlead]
    exact mul_pos (sq_pos_of_pos hT) hC
  exact ⟨m, hm, CovarianceBridge.decay_of_first_grade G w hw hef hgrade hpos hT⟩

end LargeFugacity.FirstVoltage
