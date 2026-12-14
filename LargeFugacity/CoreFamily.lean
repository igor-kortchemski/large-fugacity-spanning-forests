module

public import LargeFugacity.CoreApproximation
import Mathlib.Tactic.Choose

public section

set_option autoImplicit false

noncomputable section

namespace LargeFugacity.CoreFamily

open ForestCorrelations Filter PathIterate RatioSectors EffectivePath CoreApproximation
open scoped Classical Topology

section MainTheorem

/-- Manuscript Lemma 6.1 (`lem:core`). A connected positively weighted network
with two distinct nonparallel marks and an unmarked label admits a single
family of constant-weight approximations indexed by real fugacity. Its
sector ratios converge, and both its circuit lengths and its counts of
degree-two vertices eventually exceed every fixed lower bound. -/
theorem exists_core_family {V E : Type} [Fintype V] [Fintype E]
    (G : Network V E) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    (hconn : ∀ x y, Conn G Finset.univ x y) {e f : E}
    (hef : e ≠ f) (hnp : NonParallel G e f) (hunmarked : ∃ a, a ≠ e ∧ a ≠ f) :
    ∃ (H : ℝ → MarkedNetwork) (hV : ∀ t, Fintype (H t).Vertex),
      (∀ t, (H t).left ≠ (H t).right) ∧
      (∀ t i, (H t).weights i = t) ∧
      Tendsto (fun t => sectorRatio (H t).network (fun _ => t) (H t).left (H t).right)
        atTop (nhds (sectorRatio G w e f)) ∧
      (∀ᶠ t in atTop,
        letI := hV t
        let K := H t
        SimpleBipartiteGirth K.network 3 ∧
        (∀ x y, Conn K.network Finset.univ x y) ∧
        (∀ x, degree K.network x ≤ 3) ∧
        NonParallel K.network K.left K.right ∧
        ∀ S, Circuit K.network S →
          3 ≤ (Finset.univ.filter fun x =>
            degree K.network x = 2 ∧ ∃ i ∈ S, Incident K.network i x).card) ∧
      (∀ N : ℕ, ∀ᶠ t in atTop,
        letI := hV t
        let K := H t
        (∀ S, Circuit K.network S → N ≤ S.card) ∧
        N ≤ (Finset.univ.filter fun x => degree K.network x = 2).card) := by
  obtain ⟨a, hae, haf⟩ := hunmarked
  obtain ⟨c, hc⟩ := port_short_colored G hef hnp
  let r (i : E) : ℕ :=
    if c (PortNetwork.sourcePort G i) = c (PortNetwork.targetPort G i) then 0 else 1
  let l (t : ℝ) (i : E) := internalLength w r i t
  let C (t : ℝ) := effectivePorts G e f (l t) t
  let U := (Finset.univ.erase e).erase f
  let gs := U.toList.map (PortNetwork.originalLabel G)
  have ha : a ∈ U := by simp [U, hae, haf]
  have hgs : gs ≠ [] := by
    have hm : PortNetwork.originalLabel G a ∈ gs :=
      List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩
    exact fun h => List.not_mem_nil (h ▸ hm)
  have hlength (N : ℕ) : ∀ᶠ t in atTop, ∀ i, N ≤ l t i :=
    eventually_all.mpr fun i => (tendsto_atTop.1 (tendsto_internalLength w r i (hw i))) N
  have hparity : ∀ᶠ t in atTop, ∀ i, (l t i + 1) % 2 = r i :=
    eventually_all.mpr fun i => (eventually_internalLength_spec w r i (hw i)).mono
      (fun _ h => h.2.1.trans (by dsimp only [r]; split <;> decide))
  have hexists (t : ℝ) : ∃ (K : MarkedNetwork) (vK : Fintype K.Vertex),
      letI := vK
      K.left ≠ K.right ∧ (∀ i, K.weights i = t) ∧
      (0 < t →
        sectorRatio K.network (fun _ => t) K.left K.right =
          sectorRatio (C t).network (C t).weights (C t).left (C t).right ∧
        ((∀ i, 4 ≤ l t i) → (∀ i, (l t i + 1) % 2 = r i) → Core K.network 3) ∧
        ∀ N : ℕ, (∀ i, N ≤ l t i) →
          (∀ S, Circuit K.network S → N ≤ S.card) ∧
          N ≤ (Finset.univ.filter fun x => degree K.network x = 2).card) := by
    by_cases ht : 0 < t
    · obtain ⟨D, s, ch, vD, m, n, _, _, hmn, hl, _, hA, hB, hC, hD⟩ :=
        subdivision_sectors G hef (l t) ht
      let K : MarkedNetwork :=
        { Vertex := D.Vertex
          Label := {i : D.Label // D.weights i ≠ 0}
          network := activeNetwork D
          weights := fun _ => t
          left := m
          right := n
          fintypeLabels := inferInstance }
      refine ⟨K, vD, hmn, fun _ => rfl, fun _ => ⟨?_, ?_, ?_⟩⟩
      · let z := ∏ i ∈ U, properPathWeight (l t i + 1) t
        have properPathWeight_pos (k : ℕ) : 0 < properPathWeight (k + 1) t := by
          apply sub_pos.mpr
          exact pow_lt_pow_left₀ (lt_add_of_pos_left t zero_lt_one) ht.le (by omega)
        have hz : 0 < z := Finset.prod_pos fun i _ => properPathWeight_pos (l t i)
        change sectorRatio (activeNetwork D) (fun _ => t) m n =
          sectorRatio (C t).network (C t).weights (C t).left (C t).right
        unfold sectorRatio
        rw [hA, hB, hC, hD, ratio_rescale _ _ _ _ _ hz.ne']
      · intro hlen hpar
        exact subdivision_core G hef hnp hae haf hconn (l t) ht le_rfl
          (fun i _ => hlen i) c hc (fun i _ => hpar i) ch hl
      · intro N hlen
        refine ⟨subdivision_girth G hef hnp (l t) N
          (fun i _ => (hlen i).trans (Nat.le_succ _)) ch hl, ?_⟩
        apply subdivision_degree_two_count ht.ne' ch hl hgs N
        intro i hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        exact hlen j
    · exact ⟨{ Vertex := V, Label := E, network := G, weights := fun _ => t, left := e,
               right := f, fintypeLabels := inferInstance },
        inferInstance, hef, fun _ => rfl, fun h => (ht h).elim⟩
  choose H hV hmarks hweights hgood using hexists
  refine ⟨H, hV, hmarks, hweights, ?_, ?_, ?_⟩
  · apply (tendsto_effectivePorts_ratio G hef hnp w hw r).congr'
    exact (eventually_gt_atTop (0 : ℝ)).mono fun t ht => (hgood t ht).1.symm
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hlength 4, hparity] with t ht hlen hpar
    have hcore := (hgood t ht).2.1 hlen hpar
    exact ⟨hcore.1, hcore.2.1, hcore.2.2.1,
      fun hp => hmarks t (hcore.1.1 _ _ hp), hcore.2.2.2.2⟩
  · intro N
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlength N] with t ht hlen
    exact (hgood t ht).2.2 N hlen

end MainTheorem

end LargeFugacity.CoreFamily
