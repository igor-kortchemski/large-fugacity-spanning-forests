module

public import LargeFugacity.PortNetwork
public import LargeFugacity.PathIterate
import LargeFugacity.Circuit
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.CoreApproximation

open ForestCorrelations PortNetwork EffectivePath

variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)

/-- Lift a set of original labels and include every port-path label. -/
def portLift (F : Finset E) : Finset (Label G) :=
  F.map (originalLabel G) ∪ portEdges G

theorem conn_portLift (F : Finset E) (p q : Port G) :
    Conn (network G) (portLift G F) p q ↔ Conn G F p.1 q.1 := by
  constructor
  · intro h
    induction h with
    | rel p q h =>
        obtain ⟨a, ha, hl⟩ := h
        rcases a with a | a
        · have ha' : a ∈ F := by
            rcases Finset.mem_union.mp ha with hm | hm
            · exact (Finset.mem_map' (originalLabel G)).mp hm
            · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
              cases hj
          apply Relation.EqvGen.rel
          refine ⟨a, ha', ?_⟩
          rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · exact Or.inl ⟨congrArg Sigma.fst hs, congrArg Sigma.fst hd⟩
          · exact Or.inr ⟨congrArg Sigma.fst hs, congrArg Sigma.fst hd⟩
        · have hpq : p.1 = q.1 := by
            rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
            · have hp : a.1 = p.1 := congrArg Sigma.fst hs
              have hq : a.1 = q.1 := congrArg Sigma.fst hd
              exact hp.symm.trans hq
            · have hp : a.1 = p.1 := congrArg Sigma.fst hd
              have hq : a.1 = q.1 := congrArg Sigma.fst hs
              exact hp.symm.trans hq
          rw [hpq]
          exact conn_refl _ _ _
    | refl => exact conn_refl _ _ _
    | symm _ _ _ ih => exact conn_symm _ ih
    | trans _ _ _ _ _ h₁ h₂ => exact conn_trans _ h₁ h₂
  · intro h
    have same (a b : Port G) (hab : a.1 = b.1) :
        Conn (network G) (portLift G F) a b := by
      apply conn_mono _ Finset.subset_union_right
      exact (contractPort_eq_iff_conn_portEdges G a b).mp (Quotient.sound hab)
    suffices h' : ∀ {x y : V}, Conn G F x y →
        ∀ {a b : Port G}, a.1 = x → b.1 = y → Conn (network G) (portLift G F) a b from
      h' h rfl rfl
    intro x y hxy
    induction hxy with
    | rel x y h =>
        obtain ⟨i, hi, hl⟩ := h
        have hstep : Conn (network G) (portLift G F) (sourcePort G i) (targetPort G i) :=
          .rel _ _ ⟨originalLabel G i, Finset.mem_union_left _
            (Finset.mem_map.mpr ⟨i, hi, rfl⟩), Or.inl ⟨rfl, rfl⟩⟩
        intro a b ha hb
        rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact conn_trans _ (same a _ (ha.trans hs.symm))
            (conn_trans _ hstep (same _ b (hd.trans hb.symm)))
        · exact conn_trans _ (same a _ (ha.trans hd.symm))
            (conn_trans _ (conn_symm _ hstep) (same _ b (hs.trans hb.symm)))
    | refl x => exact fun ha hb => same _ _ (ha.trans hb.symm)
    | symm _ _ _ ih => exact fun ha hb => conn_symm _ (ih hb ha)
    | trans x y z _ _ h₁ h₂ =>
        intro a b ha hb
        exact conn_trans _ (h₁ (b := unusedPort G y) ha rfl) (h₂ rfl hb)

theorem isForest_portEdges : IsForest (network G) (portEdges G) := by
  let index := fun p : Port G => (portIndex G p).val
  intro a ha
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp ha
  let side := fun p : Port G => p.1 = q.1 ∧ index p ≤ q.2.val
  have invariant {p r : Port G} (h : Conn (network G) ((portEdges G).erase (.inr q)) p r) :
      side p ↔ side r := by
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    | rel p r h =>
        obtain ⟨i, hi, hl⟩ := h
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hi)
        have hne : j ≠ q := fun h => Finset.ne_of_mem_erase hi (congrArg Sum.inr h)
        have step : side (pathSource G j) ↔ side (pathTarget G j) := by
          change (j.1 = q.1 ∧ index (pathSource G j) ≤ _) ↔
            (j.1 = q.1 ∧ index (pathTarget G j) ≤ _)
          apply and_congr_right
          intro h
          rcases j with ⟨x, i⟩
          rcases q with ⟨y, k⟩
          change x = y at h
          subst y
          have hik : i.val ≠ k.val := fun h => hne (by cases Fin.ext h; rfl)
          simp only [index, pathSource, pathTarget, portIndex_portOfIndex,
            Fin.val_castSucc, Fin.val_succ]
          omega
        rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact hs ▸ hd ▸ step
        · exact hs ▸ hd ▸ step.symm
  intro h
  have hh := invariant h
  change side (pathSource G q) ↔ side (pathTarget G q) at hh
  have hs : side (pathSource G q) := ⟨rfl, by simp [index, pathSource]⟩
  have hd := hh.mp hs
  have hle := hd.2
  simp [index, pathTarget] at hle

theorem isForest_portLift (F : Finset E) :
    IsForest (network G) (portLift G F) ↔ IsForest G F := by
  induction F using Finset.induction_on with
  | empty => simpa [portLift, isForest_empty] using isForest_portEdges G
  | @insert a F ha ih =>
      have hset : portLift G (insert a F) = insert (originalLabel G a) (portLift G F) := by
        simp [portLift, Finset.insert_union]
      have hnot : originalLabel G a ∉ portLift G F := by
        intro h
        rcases Finset.mem_union.mp h with hm | hm
        · exact ha ((Finset.mem_map' (originalLabel G)).mp hm)
        · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
          cases hj
      rw [hset, isForest_insert_iff _ hnot, isForest_insert_iff _ ha, ih,
        conn_portLift]
      rfl

theorem ports_connected (hG : ∀ x y, Conn G Finset.univ x y) (p q : Port G) :
    Conn (network G) Finset.univ p q :=
  conn_mono _ (Finset.subset_univ _) ((conn_portLift G Finset.univ p q).mpr (hG _ _))

/-- Original labels selected by a set of port-network labels. -/
def portPart (F : Finset (Label G)) : Finset E :=
  Finset.univ.filter fun a => originalLabel G a ∈ F

omit [Fintype V] in
@[simp] theorem mem_portPart (F : Finset (Label G)) (a : E) :
    a ∈ portPart G F ↔ originalLabel G a ∈ F := by
  simp [portPart]

private theorem original_notMem_portEdges (a : E) :
    originalLabel G a ∉ portEdges G := by
  intro h
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
  cases hq

private theorem path_mem_portEdges (q : PathLabel G) :
    (Sum.inr q : Label G) ∈ portEdges G := by
  let inj : PathLabel G → Label G := Sum.inr
  change inj q ∈ portEdges G
  unfold portEdges
  exact (@Finset.mem_image (PathLabel G) (Label G) (Classical.decEq _)
    inj Finset.univ (inj q)).mpr ⟨q, Finset.mem_univ _, rfl⟩

@[simp] theorem portPart_portLift (F : Finset E) : portPart G (portLift G F) = F := by
  ext a
  rw [mem_portPart, portLift, Finset.mem_union, Finset.mem_map']
  simp only [original_notMem_portEdges G a, or_false]

theorem portLift_portPart {F : Finset (Label G)} (hF : portEdges G ⊆ F) :
    portLift G (portPart G F) = F := by
  ext a
  rcases a with a | q
  · change originalLabel G a ∈ portLift G (portPart G F) ↔ _
    rw [← mem_portPart, portPart_portLift, mem_portPart]
    rfl
  · have hm : Sum.inr q ∈ portEdges G := path_mem_portEdges G q
    exact iff_of_true (Finset.mem_union_right _ hm) (hF hm)

/-- In the normalized port-graph mass, terms lacking a port edge vanish.
The remaining terms are indexed by exactly the forests of the original
network. -/
theorem tendsto_port_mass (w : E → ℝ → ℝ) (u : E → ℝ)
    (hw : ∀ a, Filter.Tendsto (w a) Filter.atTop (nhds (u a))) (P : Finset E → Prop) :
    Filter.Tendsto
      (fun t => mass (network G) (Sum.elim (fun a => w a t) (fun _ => t))
        (fun F => P (portPart G F)) / t ^ (portEdges G).card)
      Filter.atTop (nhds (mass G u P)) := by
  let L := (Finset.univ : Finset (Label G)).powerset
  let A (F : Finset (Label G)) := IsForest (network G) F ∧ P (portPart G F)
  let k (F : Finset (Label G)) := (portEdges G).card - (F ∩ portEdges G).card
  let term (F : Finset (Label G)) (t : ℝ) :=
    if A F then (∏ a ∈ portPart G F, w a t) * (t⁻¹) ^ k F else 0
  let lim (F : Finset (Label G)) :=
    if A F ∧ portEdges G ⊆ F then ∏ a ∈ portPart G F, u a else 0
  have hterm (F : Finset (Label G)) : Filter.Tendsto (term F) Filter.atTop (nhds (lim F)) := by
    have hprod : Filter.Tendsto (fun t => ∏ a ∈ portPart G F, w a t) Filter.atTop
        (nhds (∏ a ∈ portPart G F, u a)) := tendsto_finsetProd _ fun a _ => hw a
    by_cases hA : A F
    · by_cases hF : portEdges G ⊆ F
      · have hk : k F = 0 := by simp [k, Finset.inter_eq_right.mpr hF]
        simpa [term, lim, hA, hF, hk] using hprod
      · have hk : k F ≠ 0 := by
          have hs : F ∩ portEdges G ⊂ portEdges G := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩
            exact fun h => hF (Finset.inter_eq_right.mp h)
          have := Finset.card_lt_card hs
          exact Nat.sub_ne_zero_of_lt this
        have hpow : Filter.Tendsto (fun t : ℝ => (t⁻¹) ^ k F) Filter.atTop (nhds 0) := by
          simpa [zero_pow hk] using
            (tendsto_inv_atTop_zero : Filter.Tendsto (fun t : ℝ => t⁻¹) Filter.atTop (nhds 0)).pow (k F)
        simpa [term, lim, hA, hF] using hprod.mul hpow
    · simp [term, lim, hA]
  have hlim : ∑ F ∈ L, lim F = mass G u P := by
    dsimp only [lim]
    rw [← Finset.sum_filter]
    unfold mass
    symm
    apply Finset.sum_bij' (fun F _ => portLift G F) (fun F _ => portPart G F)
    · intro F hF
      have hh := (Finset.mem_filter.mp hF).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        ⟨(isForest_portLift G F).mpr hh.1, by simpa using hh.2⟩, Finset.subset_union_right⟩
    · intro F hF
      have hh := (Finset.mem_filter.mp hF).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, hh.1.2⟩
      exact (isForest_portLift G _).mp ((portLift_portPart G hh.2).symm ▸ hh.1.1)
    · intro F _
      exact portPart_portLift G F
    · intro F hF
      exact portLift_portPart G (Finset.mem_filter.mp hF).2.2
    · intro F _
      rw [portPart_portLift]
  rw [← hlim]
  apply (tendsto_finsetSum L fun F _ => hterm F).congr'
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  unfold mass
  rw [Finset.sum_filter, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro F _
  by_cases hA : A F
  · have hsplit : (portPart G F).map (originalLabel G) ∪ (F ∩ portEdges G) = F := by
      ext a
      rcases a with a | q
      · change originalLabel G a ∈ _ ↔ _
        rw [Finset.mem_union, Finset.mem_map', mem_portPart]
        simp only [Finset.mem_inter, original_notMem_portEdges G a, and_false, or_false]
        rfl
      · let a : Label G := Sum.inr q
        change a ∈ _ ↔ a ∈ F
        rw [Finset.mem_union, Finset.mem_inter, and_iff_left (show a ∈ portEdges G from path_mem_portEdges G q)]
        have hn : (Sum.inr q : Label G) ∉ (portPart G F).map (originalLabel G) := by
          intro h
          obtain ⟨a, _, ha⟩ := Finset.mem_map.mp h
          cases ha
        exact or_iff_right hn
    have hdis : Disjoint ((portPart G F).map (originalLabel G)) (F ∩ portEdges G) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
      exact original_notMem_portEdges G b (Finset.mem_inter.mp hb).2
    have hprod : (∏ a ∈ F, Sum.elim (fun a => w a t) (fun _ => t) a) =
        (∏ a ∈ portPart G F, w a t) * t ^ (F ∩ portEdges G).card := by
      conv_lhs => rw [← hsplit]
      let W : Label G → ℝ := Sum.elim (fun a => w a t) (fun _ => t)
      change (∏ a ∈ (portPart G F).map (originalLabel G) ∪ (F ∩ portEdges G), W a) = _
      rw [Finset.prod_union hdis, Finset.prod_map]
      congr 1
      calc
        _ = ∏ _ ∈ F ∩ portEdges G, t := by
          apply Finset.prod_congr rfl
          intro a ha
          obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp ha).2
          rfl
        _ = _ := Finset.prod_const _
    have hcard := Finset.card_le_card (Finset.inter_subset_right (s₁ := F) (s₂ := portEdges G))
    change (if A F then _ else _) = (if A F then _ else _) / _
    simp only [hA, ↓reduceIte]
    rw [hprod, mul_div_assoc, inv_pow]
    congr 1
    dsimp only [k]
    rw [div_eq_mul_inv, pow_sub₀ t ht.ne' hcard, mul_inv_rev, inv_inv]
  · change (if A F then _ else _) = (if A F then _ else _) / _
    simp [hA]

end LargeFugacity.CoreApproximation
