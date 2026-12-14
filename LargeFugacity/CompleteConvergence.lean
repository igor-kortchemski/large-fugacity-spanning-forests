module

public import LargeFugacity.CompletionAssembly
import LargeFugacity.AuxIteration
import LargeFugacity.LeafCompletion
import Mathlib.Tactic.Choose

set_option autoImplicit false

public section

namespace LargeFugacity.CompleteConvergence

open ForestCorrelations SimpleGraph Filter
open CompletionAssembly CompletionMass CompletionEstimate RatioSectors
open scoped Classical Topology

section MainTheorem

/-- Lemma `lem:complete`. At any fixed positive common weight, the marked sector ratio
of a core can be approximated arbitrarily closely by cubic completions containing the
original core and carrying its two marks. -/
theorem complete {W F : Type} [Fintype W] [Fintype F] (H : Network W F) (g : ℕ)
    (hg : 3 ≤ g) (hH : Core H g) (t : ℝ) (ht : 0 < t) (e f : F) (hef : e ≠ f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Network V E)
      (j : CompletionAssembly.UndirectedEmbedding H G),
      Cubic G g ∧
        |sectorRatio G (fun _ => t) (j.label e) (j.label f) -
          sectorRatio H (fun _ => t) e f| < ε := by
  obtain ⟨U, _, K, c, b, P, j, hb, hEven, hconn, hdeg, hdef, hgK,
      k, hk, hAeq, hBeq, hCeq, hDeq⟩ :=
    LeafCompletion.leafBalanceHyp H g t hH ht e f hef
  let L := SimpleNetwork.toNetwork K
  let e₀ := j.label e
  let f₀ := j.label f
  have hratio : sectorRatio L (fun _ => t) e₀ f₀ = sectorRatio H (fun _ => t) e f := by
    change sectorRatio (SimpleNetwork.toNetwork K) (fun _ => t) (j.label e) (j.label f) = _
    unfold sectorRatio
    rw [hAeq, hBeq, hCeq, hDeq, ratio_rescale_pos _ _ _ _ _ hk]
  have hne : e₀ ≠ f₀ := j.label.injective.ne hef
  have hnp : NonParallel L e₀ f₀ := fun hlink =>
    hne (SimpleNetwork.label_injective_of_link K (Or.inl ⟨rfl, rfl⟩) hlink)
  let A₀ := sectorA L (fun _ => t) e₀ f₀
  let B₀ := sectorB L (fun _ => t) e₀ f₀
  let C₀ := sectorC L (fun _ => t) e₀ f₀
  let D₀ := sectorD L (fun _ => t) e₀ f₀
  have hA₀ : 0 < A₀ := sectorA_pos L (fun _ => ht) e₀ f₀
  have hD₀ : 0 < D₀ := sectorD_pos L (fun _ => ht) hne hnp
  let error (n : ℕ) := completionEpsilon t b (n + 1)
  let Bounds (n : ℕ) (X x : ℝ) := (1 - error n) * X ≤ x ∧ x ≤ X
  -- The exterior normalizer can depend on depth. Choose the normalized masses.
  have hcompletion (n : ℕ) :
      ∃ a b' c' d : ℝ, Bounds n A₀ a ∧ Bounds n B₀ b' ∧ Bounds n C₀ c' ∧ Bounds n D₀ d ∧
        ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Network V E)
          (i : UndirectedEmbedding L G),
          Cubic G g ∧ sectorRatio G (fun _ => t) (i.label e₀) (i.label f₀) = ratio a b' c' d := by
    have normalizedSectors {X Y M N : Type} [Fintype M] [Fintype N]
        {K₁ : Network X M} {K₂ : Network Y N} (ι : UndirectedEmbedding K₁ K₂)
        (C : Finset Y) (hC : ∀ v, ι.vertex v ∈ C) (u v : M)
        (R : Finset N) (hR : R = (Finset.univ.map ι.label)ᶜ)
        (hgood : (1 - error n) * exteriorMass K₂ (fun _ => t) R ≤
          goodExteriorMass K₂ (fun _ => t) C R) :
        ∃ a b' c' d : ℝ,
          Bounds n (sectorA K₁ (fun _ => t) u v) a ∧
          Bounds n (sectorB K₁ (fun _ => t) u v) b' ∧
          Bounds n (sectorC K₁ (fun _ => t) u v) c' ∧
          Bounds n (sectorD K₁ (fun _ => t) u v) d ∧
          sectorRatio K₂ (fun _ => t) (ι.label u) (ι.label v) = ratio a b' c' d := by
      subst R
      obtain ⟨ha, hb', hc', hd⟩ :=
        marked_bounds_of_good_lower ι C hC t ht u v (error n) hgood
      let z := exteriorMass K₂ (fun _ => t) (Finset.univ.map ι.label)ᶜ
      have hz : 0 < z := ForestFactor.massOn_true_pos K₂ _ (fun _ => ht.le) _
      have normalize {U x : ℝ} (h : (1 - error n) * U * z ≤ x ∧ x ≤ U * z) :
          Bounds n U (x / z) :=
        ⟨(le_div_iff₀ hz).mpr h.1, (div_le_iff₀ hz).mpr h.2⟩
      refine ⟨_, _, _, _, normalize ha, normalize hb', normalize hc', normalize hd, ?_⟩
      simp only [div_eq_inv_mul]
      exact (sectorRatio_rescale_pos K₂ (fun _ => t) (ι.label u) (ι.label v) z⁻¹
        (inv_pos.mpr hz)).symm
    obtain ⟨Z, _, S, cS, o, x, shores, hS, hcutS, hgS, hsize, hdisj⟩ :=
      AuxIteration.auxIterationHyp g hg (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    let m := ringMatching P hdeg hb hS x
    let G := SimpleNetwork.toNetwork (completed m)
    let i := graphEmbedding (coreInclusion m)
    have hC (v : U) : i.vertex v ∈ coreVertices b o :=
      Finset.mem_map_of_mem ⟨oldVertex o, oldVertex_injective⟩ (Finset.mem_univ _)
    have hgood : (1 - error n) * exteriorMass G (fun _ => t) (exteriorLabels m) ≤
        goodExteriorMass G (fun _ => t) (coreVertices b o) (exteriorLabels m) :=
      completedRing_good_mass (P := P) hdeg hb hS x (n + 1) shores hsize hdisj t ht.le
    obtain ⟨a, b', c', d, ha, hb', hc', hd, hq⟩ :=
      normalizedSectors i (coreVertices b o) hC e₀ f₀ (exteriorLabels m) (by
        ext a
        simp only [Finset.mem_compl]
        rfl) hgood
    exact ⟨a, b', c', d, ha, hb', hc', hd, _, _, inferInstance, inferInstance, G, i,
      completedRing_cubic P hconn hdeg hdef hb hEven cS hS hcutS hgK hgS m, hq⟩
  choose a b' c' d ha hb' hc' hd hgraphs using hcompletion
  have herr : Tendsto error atTop (𝓝 0) :=
    (tendsto_completionEpsilon t b ht).comp (tendsto_add_atTop_nat 1)
  have htend : Tendsto (fun n => ratio (a n) (b' n) (c' n) (d n)) atTop
      (𝓝 (sectorRatio L (fun _ => t) e₀ f₀)) := by
    apply tendsto_ratio_of_completion_bounds (Z := 1) zero_lt_one
    · simpa only [mul_one] using ha
    · simpa only [mul_one] using hb'
    · simpa only [mul_one] using hc'
    · simpa only [mul_one] using hd
    · exact herr
    · exact hA₀
    · exact hD₀
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp htend ε hε).exists
  obtain ⟨V, E, _, _, G, i, hG, hi⟩ := hgraphs n
  let ji : UndirectedEmbedding H G :=
    { vertex := j.vertex.trans i.vertex
      label := j.label.trans i.label
      links := fun a => by
        change Link G (i.label (j.label a)) (i.vertex (j.vertex (H.src a)))
          (i.vertex (j.vertex (H.dst a)))
        rcases j.links a with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [← hs, ← hd]
          exact i.links (j.label a)
        · rw [← hd, ← hs]
          exact (i.links (j.label a)).symm }
  refine ⟨V, E, inferInstance, inferInstance, G, ji, hG, ?_⟩
  change |sectorRatio G (fun _ => t) (i.label e₀) (i.label f₀) -
    sectorRatio H (fun _ => t) e f| < ε
  rw [hi, ← hratio]
  simpa only [Real.dist_eq] using hn

end MainTheorem

end LargeFugacity.CompleteConvergence
