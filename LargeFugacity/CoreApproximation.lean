module

public import LargeFugacity.CoreApproximationPorts
public import LargeFugacity.PathIterate
public import LargeFugacity.BlockSubnetwork
import Mathlib.Tactic

/-!
# The sign consequence of the subcubic approximation

For the manuscript's `lem:core`, the path chain gives an exact common
factor for the four sectors. Removing its zero-weight labels gives the
actual subdivided network. A fixed coloring of the short edges determines
the parity of every replacement, and the least admissible lengths give
both the geometric requirements and the limiting sector ratio.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.CoreApproximation

open ForestCorrelations Filter
open PathIterate RatioSectors EffectivePath
open scoped Topology

variable {V E : Type} [Fintype V] [Fintype E]

/-- The fixed incidence-port network with the long paths replaced by their
effective weights. The two marks and the port edges have weight (t). -/
abbrev effectivePorts (G : Network V E) (e f : E) (l : E → ℕ) (t : ℝ) :
    MarkedNetwork where
  Vertex := PortNetwork.Port G
  Label := PortNetwork.Label G
  network := PortNetwork.network G
  weights
    | .inl a => if a = e ∨ a = f then t else effectiveWeight (l a + 1) t
    | .inr _ => t
  left := .inl e
  right := .inl f
  fintypeLabels := inferInstance

private theorem proper_pos (l : ℕ) {t : ℝ} (ht : 0 < t) :
    0 < properPathWeight (l + 1) t := by
  apply sub_pos.mpr
  exact pow_lt_pow_left₀ (by linarith) ht.le (by omega)

/-- The internal vertex count used at each step of the labelled path chain. -/
def ChainLengths {C D : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {s : SectorScaling C D} (l : C.Label → ℕ) : PathChain C t gs D s → Prop
  | .nil => True
  | .snoc (l := n) prev a _ _ _ _ _ => ChainLengths l prev ∧ n = l a

private theorem chain_exists (C : MarkedNetwork) (l : C.Label → ℕ) {t : ℝ}
    (ht : 0 < t) (gs : List C.Label) (hn : gs.Nodup)
    (he : ∀ a ∈ gs, C.left ≠ a) (hf : ∀ a ∈ gs, C.right ≠ a)
    (hw : ∀ a ∈ gs, C.weights a = effectiveWeight (l a + 1) t) :
    ∃ (D : MarkedNetwork) (s : SectorScaling C D) (ch : PathChain C t gs D s),
      ChainLengths l ch ∧
      ch.normalizer = (gs.map fun a => properPathWeight (l a + 1) t).prod ∧
      (∀ a, D.weights (s.label a) = if a ∈ gs then 0 else C.weights a) ∧
      (∀ b, (∀ a, s.label a ≠ b) → D.weights b = t) ∧
      (Fintype C.Vertex → Nonempty (Fintype D.Vertex)) := by
  induction gs with
  | nil =>
      exact ⟨C, .refl C, .nil, trivial, rfl, by simp [SectorScaling.refl],
        fun b hb => (hb b rfl).elim, fun h => ⟨h⟩⟩
  | cons g gs ih =>
      obtain ⟨hg, hn'⟩ := List.nodup_cons.mp hn
      obtain ⟨D, s, ch, hl, hp, ho, hnew, hv⟩ := ih hn'
        (fun a ha => he a (List.mem_cons_of_mem _ ha))
        (fun a ha => hf a (List.mem_cons_of_mem _ ha))
        (fun a ha => hw a (List.mem_cons_of_mem _ ha))
      have hproper := (proper_pos (l g) ht).ne'
      have hweight : D.weights (s.label g) = effectiveWeight (l g + 1) t := by
        rw [ho, hw g (List.mem_cons_self ..)]
        simp [hg]
      have heg := he g (List.mem_cons_self ..)
      have hfg := hf g (List.mem_cons_self ..)
      refine ⟨replacementMarked D (s.label g) (l g) t,
        s.extend g heg hfg t hproper hweight,
        .snoc ch g hg heg hfg hproper hweight, ⟨hl, rfl⟩, ?_, ?_, ?_, ?_⟩
      · change properPathWeight (l g + 1) t * ch.normalizer = _
        rw [hp]
        rfl
      · intro a
        simp only [SectorScaling.extend_label, replacementMarked,
          PathNetwork.replacementWeights, List.mem_cons]
        by_cases ha : a = g
        · subst a
          simp
        · simp [Function.update_of_ne (s.label_injective.ne ha), ha, ho]
      · intro b hb
        rcases b with b | i
        · have hb' (a : C.Label) : s.label a ≠ b := fun h =>
            hb a (congrArg Sum.inl h)
          exact (Function.update_of_ne (hb' g).symm _ _).trans (hnew b hb')
        · rfl
      · intro h
        obtain ⟨_⟩ := hv h
        exact ⟨inferInstanceAs (Fintype (D.Vertex ⊕ Fin (l g)))⟩

/-- All unmarked original labels can be replaced at once, with the exact
common sector factor given by the product of the proper-path masses. The
injected copies of the replaced labels have zero weight. -/
theorem effectivePorts_pathChain (G : Network V E) (e f : E) (l : E → ℕ) {t : ℝ}
    (ht : 0 < t) :
    let C := effectivePorts G e f l t
    let U := (Finset.univ.erase e).erase f
    let gs := U.toList.map (PortNetwork.originalLabel G)
    ∃ (D : MarkedNetwork) (s : SectorScaling C D) (ch : PathChain C t gs D s),
      ChainLengths (Sum.elim l (fun _ => 0)) ch ∧
      ch.normalizer = ∏ a ∈ U, properPathWeight (l a + 1) t ∧
      (∀ b, D.weights b =
        if ∃ a ∈ U, s.label (PortNetwork.originalLabel G a) = b then 0 else t) ∧
      Nonempty (Fintype D.Vertex) := by
  dsimp only
  let C := effectivePorts G e f l t
  let U := (Finset.univ.erase e).erase f
  let gs := U.toList.map (PortNetwork.originalLabel G)
  let len : C.Label → ℕ := Sum.elim l (fun _ => 0)
  have hmem (b : PortNetwork.Label G) :
      b ∈ gs ↔ ∃ a ∈ U, PortNetwork.originalLabel G a = b := by
    simp only [gs, List.mem_map, Finset.mem_toList]
  have hne {a : E} (ha : a ∈ U) : a ≠ e ∧ a ≠ f :=
    ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha), Finset.ne_of_mem_erase ha⟩
  obtain ⟨D, s, ch, hl, hp, ho, hnew, hv⟩ := chain_exists C len ht gs
    (List.Nodup.map (PortNetwork.originalLabel_injective G) (Finset.nodup_toList _))
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := (hmem b).mp hb
      exact fun h => (hne ha).1 (Sum.inl.inj h).symm)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := (hmem b).mp hb
      exact fun h => (hne ha).2 (Sum.inl.inj h).symm)
    (by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := (hmem b).mp hb
      change (if a = e ∨ a = f then t else effectiveWeight (l a + 1) t) = _
      simp only [(hne ha).1, (hne ha).2, or_self, ↓reduceIte]
      rfl)
  have hCV : Fintype C.Vertex := inferInstanceAs (Fintype (PortNetwork.Port G))
  refine ⟨D, s, ch, hl, ?_, ?_, hv hCV⟩
  · rw [hp]
    dsimp only [gs]
    rw [List.map_map]
    exact Finset.prod_map_toList U (fun a => properPathWeight (l a + 1) t)
  · intro b
    by_cases h : ∃ a : C.Label, s.label a = b
    · obtain ⟨a, rfl⟩ := h
      rw [ho]
      have hiff : (∃ i ∈ U, s.label (PortNetwork.originalLabel G i) = s.label a) ↔
          a ∈ gs := by
        rw [hmem]
        exact exists_congr fun i => and_congr_right fun _ => s.label_injective.eq_iff
      change (if a ∈ gs then 0 else C.weights a) =
        if ∃ i ∈ U, s.label (PortNetwork.originalLabel G i) = s.label a then 0 else t
      split
      · rename_i ha
        split
        · rfl
        · rename_i hn
          exact (hn (hiff.mpr ha)).elim
      · rename_i ha
        split
        · rename_i h
          exact (ha (hiff.mp h)).elim
        · rcases a with a | q
          · have ham : a = e ∨ a = f := by
              by_contra hn
              exact ha ((hmem _).mpr ⟨a, by simp [U, not_or.mp hn], rfl⟩)
            change (if a = e ∨ a = f then t else _) = t
            simp [ham]
          · rfl
    · have hn : ¬ ∃ a ∈ U, s.label (PortNetwork.originalLabel G a) = b := by
        rintro ⟨a, _, ha⟩
        exact h ⟨PortNetwork.originalLabel G a, ha⟩
      rw [hnew b (fun a ha => h ⟨a, ha⟩)]
      split
      · contradiction
      · rfl

/-- Keep exactly the labels with nonzero weight. -/
def activeNetwork (C : MarkedNetwork) :
    Network C.Vertex {a : C.Label // C.weights a ≠ 0} where
  src a := C.network.src a
  dst a := C.network.dst a
  loopless a := C.network.loopless a

private def activeEmbedding (C : MarkedNetwork) :
    NetworkEmbedding (activeNetwork C) C.network where
  vertex := Function.Embedding.refl _
  label := Function.Embedding.subtype _
  source _ := rfl
  target _ := rfl

private theorem mass_active (C : MarkedNetwork) (w : C.Label → ℝ)
    (hz : ∀ a, C.weights a = 0 → w a = 0) (P : Finset C.Label → Prop) :
    mass (activeNetwork C) (fun a => w a) (fun F => P (F.map (activeEmbedding C).label)) =
      mass C.network w P := by
  let L : Finset C.Label := Finset.univ.filter fun a => C.weights a ≠ 0
  let ι := activeEmbedding C
  have hL : (Finset.univ.map ι.label) = L := by
    ext a
    constructor
    · intro ha
      obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
  rw [← massOn_eq_mass_of_zero_outside _ _ L P
    (fun a ha => hz a (by simpa [L] using ha)), ← hL]
  let j : Finset {a : C.Label // C.weights a ≠ 0} ↪ Finset C.Label :=
    ⟨Finset.map ι.label, Finset.map_injective ι.label⟩
  have heq : (Finset.univ.map ι.label).powerset = Finset.univ.powerset.map j := by
    simp only [Finset.map_eq_image, Finset.powerset_image]
    congr 1
    exact (funext fun F => Finset.map_eq_image ι.label F).symm
  unfold mass massOn
  rw [heq]
  rw [Finset.sum_filter, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro F _
  change _ = if IsForest C.network (F.map ι.label) ∧ P (F.map ι.label) then
    ∏ a ∈ F.map ι.label, w a else 0
  rw [ι.isForest_map_iff, Finset.prod_map]
  rfl

private theorem stripped_active (C : MarkedNetwork)
    (e f : {a : C.Label // C.weights a ≠ 0}) :
    (fun a : {a : C.Label // C.weights a ≠ 0} =>
      strippedWeights C.weights e.val f.val a.val) =
      strippedWeights (fun a : {a : C.Label // C.weights a ≠ 0} => C.weights a.val) e f := by
  funext a
  simp only [strippedWeights, Function.update_apply, Subtype.ext_iff]

private theorem stripped_zero (C : MarkedNetwork)
    (e f : {a : C.Label // C.weights a ≠ 0}) (a : C.Label) (ha : C.weights a = 0) :
    strippedWeights C.weights e.val f.val a = 0 := by
  have he : a ≠ e.val := fun h => e.2 (h ▸ ha)
  have hf : a ≠ f.val := fun h => f.2 (h ▸ ha)
  simp [strippedWeights, Function.update_of_ne he, Function.update_of_ne hf, ha]

/-- Passing to the graph on the active labels preserves every stripped
sector of the two active marks. -/
theorem active_sectors (C : MarkedNetwork)
    (e f : {a : C.Label // C.weights a ≠ 0}) :
    let H := activeNetwork C
    let w : {a : C.Label // C.weights a ≠ 0} → ℝ := fun a => C.weights a.val
    sectorA H w e f = sectorA C.network C.weights e.val f.val ∧
    sectorB H w e f = sectorB C.network C.weights e.val f.val ∧
    sectorC H w e f = sectorC C.network C.weights e.val f.val ∧
    sectorD H w e f = sectorD C.network C.weights e.val f.val := by
  have hm (F : Finset {a : C.Label // C.weights a ≠ 0})
      (a : {a : C.Label // C.weights a ≠ 0}) :
      a.val ∈ F.map (activeEmbedding C).label ↔ a ∈ F := by
    exact Finset.mem_map' (activeEmbedding C).label
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [sectorA, sectorB, sectorC, sectorD] <;> rw [← stripped_active C e f]
  all_goals
    rw [← mass_active C _ (stripped_zero C e f)]
    simp only [hm]

/-- Exact sector identity for the incidence-port construction with all its
unmarked original labels replaced by paths. The actual subdivided graph
has constant weight `t` and the same sector normalizer in all four sectors. -/
theorem subdivision_sectors (G : Network V E) {e f : E} (hef : e ≠ f)
    (l : E → ℕ) {t : ℝ} (ht : 0 < t) :
    let C := effectivePorts G e f l t
    let U := (Finset.univ.erase e).erase f
    let gs := U.toList.map (PortNetwork.originalLabel G)
    let z := ∏ a ∈ U, properPathWeight (l a + 1) t
    ∃ (D : MarkedNetwork) (s : SectorScaling C D) (ch : PathChain C t gs D s)
      (_ : Fintype D.Vertex) (m n : {a : D.Label // D.weights a ≠ 0}),
      m.val = D.left ∧ n.val = D.right ∧ m ≠ n ∧
      ChainLengths (Sum.elim l (fun _ => 0)) ch ∧ ch.normalizer = z ∧
      sectorA (activeNetwork D) (fun _ => t) m n =
        z * sectorA C.network C.weights C.left C.right ∧
      sectorB (activeNetwork D) (fun _ => t) m n =
        z * sectorB C.network C.weights C.left C.right ∧
      sectorC (activeNetwork D) (fun _ => t) m n =
        z * sectorC C.network C.weights C.left C.right ∧
      sectorD (activeNetwork D) (fun _ => t) m n =
        z * sectorD C.network C.weights C.left C.right := by
  dsimp only
  obtain ⟨D, s, ch, hl, hz, hw, ⟨hV⟩⟩ := effectivePorts_pathChain G e f l ht
  have hleft : D.weights D.left = t := by
    rw [hw, ← s.map_left]
    have hn : ¬ ∃ a ∈ (Finset.univ.erase e).erase f,
        s.label (PortNetwork.originalLabel G a) = s.label (effectivePorts G e f l t).left := by
      rintro ⟨a, ha, he⟩
      have hh : a = e := PortNetwork.originalLabel_injective G (s.label_injective he)
      exact (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) hh
    split
    · contradiction
    · rfl
  have hright : D.weights D.right = t := by
    rw [hw, ← s.map_right]
    have hn : ¬ ∃ a ∈ (Finset.univ.erase e).erase f,
        s.label (PortNetwork.originalLabel G a) = s.label (effectivePorts G e f l t).right := by
      rintro ⟨a, ha, he⟩
      have hh : a = f := PortNetwork.originalLabel_injective G (s.label_injective he)
      exact Finset.ne_of_mem_erase ha hh
    split
    · contradiction
    · rfl
  let m : {a : D.Label // D.weights a ≠ 0} := ⟨D.left, hleft.trans_ne ht.ne'⟩
  let n : {a : D.Label // D.weights a ≠ 0} := ⟨D.right, hright.trans_ne ht.ne'⟩
  have hmn : m ≠ n := by
    intro h
    have hh : D.left = D.right := congrArg Subtype.val h
    rw [← s.map_left, ← s.map_right] at hh
    exact hef (PortNetwork.originalLabel_injective G (s.label_injective hh))
  have hconst : (fun a : {a : D.Label // D.weights a ≠ 0} => D.weights a.val) =
      fun _ => t := by
    funext a
    rw [hw]
    split
    · rename_i h
      exact (a.2 ((hw a.val).trans (by simp only [h, ↓reduceIte]))).elim
    · rfl
  obtain ⟨ha, hb, hc, hd⟩ := active_sectors D m n
  rw [hconst] at ha hb hc hd
  refine ⟨D, s, ch, hV, m, n, rfl, rfl, hmn, hl, hz, ?_, ?_, ?_, ?_⟩
  · rw [ha, ch.sectorA_scaled, hz]
  · rw [hb, ch.sectorB_scaled, hz]
  · rw [hc, ch.sectorC_scaled, hz]
  · rw [hd, ch.sectorD_scaled, hz]

/-- A weighted violation can be witnessed on a connected block with two
distinct nonparallel marks and an unmarked label. -/
theorem connected_violation (h : ¬ Weighted) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : Network V E)
      (w : E → ℝ) (e f a : E),
      (∀ i, 0 < w i) ∧ (∀ x y, Conn G Finset.univ x y) ∧
      e ≠ f ∧ NonParallel G e f ∧ a ≠ e ∧ a ≠ f ∧ 0 < cov G w e f := by
  by_contra hn
  apply h
  intro V E _ _ G w hw e f hef
  by_contra! hpos
  have hp : NonParallel G e f :=
    fun hp => (not_lt_of_ge hpos.le) (parallel_strict G w hw hef hp)
  have hc : CommonCycle G e f := by
    by_contra hc
    exact hpos.ne' (BlockFactorization.cov_eq_zero_of_not_commonCycle G w
      (fun i => (hw i).le) hef hc)
  let H := BlockSubnetwork.blockNetwork G e
  let v := BlockSubnetwork.blockWeight G e w
  have hf := Blocks.sameBlock_of_commonCycle hc
  let m := BlockSubnetwork.liftLabel G (Blocks.sameBlock_refl G e)
  let n := BlockSubnetwork.liftLabel G hf
  have hm : m ≠ n := fun hmn => hef (congrArg Subtype.val hmn)
  have hnp : NonParallel H m n := by
    intro hl
    apply hp
    rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
    · exact Or.inl ⟨congrArg Subtype.val hs, congrArg Subtype.val hd⟩
    · exact Or.inr ⟨congrArg Subtype.val hs, congrArg Subtype.val hd⟩
  have hcov : 0 < cov H v m n := by
    rw [← BlockSubnetwork.cov_eq_block_network G e w (fun i => (hw i).le) hf]
    exact hpos
  obtain ⟨S, hS, heS, hfS⟩ := hc
  have hpair : IsForest G ({e, f} : Finset E) := by
    obtain ⟨F, hF, hmarks, _⟩ := (mass_pos_iff G _
      (fun i => (strippedWeights_pos hw e f i).le) _).mp (sectorD_pos G hw hef hp)
    apply Circuit.isForest_of_subset G _ hF
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hmarks
  have hmore : ∃ a ∈ S, a ≠ e ∧ a ≠ f := by
    by_contra! hsmall
    apply hS.1
    apply Circuit.isForest_of_subset G _ hpair
    intro a ha
    by_cases h : a = e
    · simp [h]
    · have h' := hsmall a ha h
      simp [h']
  obtain ⟨a, haS, hae, haf⟩ := hmore
  let p := BlockSubnetwork.liftLabel G (Blocks.sameBlock_of_commonCycle ⟨S, hS, heS, haS⟩)
  exact hn ⟨_, _, inferInstance, inferInstance, H, v, m, n, p, fun i => hw i.val,
    BlockSubnetwork.connected G e, hm, hnp, fun h => hae (congrArg Subtype.val h),
    fun h => haf (congrArg Subtype.val h), hcov⟩

/-- Number of internal vertices in the least admissible path. -/
def internalLength (w : E → ℝ) (r : E → ℕ) (a : E) (t : ℝ) : ℕ :=
  PathLength.leastLength (PathLength.p t) (PathLength.q (w a)) (r a) - 1

omit [Fintype V] [Fintype E] in
theorem eventually_internalLength_spec (w : E → ℝ) (r : E → ℕ) (a : E) (hw : 0 < w a) :
    ∀ᶠ t : ℝ in atTop, PathLength.Admissible (PathLength.p t) (PathLength.q (w a))
      (r a) (internalLength w r a t + 1) := by
  filter_upwards [PathLength.eventually_leastLength_spec hw (r a)] with t ht
  have hlen : internalLength w r a t + 1 =
      PathLength.leastLength (PathLength.p t) (PathLength.q (w a)) (r a) :=
    Nat.sub_add_cancel ht.1
  rwa [hlen]

omit [Fintype V] [Fintype E] in
theorem tendsto_internalLength (w : E → ℝ) (r : E → ℕ) (a : E) (hw : 0 < w a) :
    Tendsto (internalLength w r a) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  exact ((tendsto_atTop.1 (PathLength.tendsto_leastLength hw (r a))) (n + 1)).mono
    fun t ht => Nat.le_sub_of_add_le ht

omit [Fintype V] [Fintype E] in
theorem tendsto_internalLength_weight (w : E → ℝ) (r : E → ℕ) (a : E) (hw : 0 < w a) :
    Tendsto (fun t => effectiveWeight (internalLength w r a t + 1) t)
      atTop (nhds (w a)) := by
  apply (PathLength.tendsto_effectiveWeight hw (r a)).congr'
  filter_upwards [PathLength.eventually_leastLength_spec hw (r a),
    eventually_gt_atTop (0 : ℝ)] with t hl ht
  have hlen : internalLength w r a t + 1 =
      PathLength.leastLength (PathLength.p t) (PathLength.q (w a)) (r a) :=
    Nat.sub_add_cancel hl.1
  rw [hlen, effectiveWeight_eq_pathLength (by linarith)]

/-- If the untouched short-edge subgraph is a forest, every selected active
label set of size smaller than all replacement paths is a forest. During
the induction only original labels still awaiting replacement are excluded. -/
theorem small_sets_forest {C D : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {s : SectorScaling C D} (ch : PathChain C t gs D s) {l : C.Label → ℕ}
    (hl : ChainLengths l ch) (U : Set C.Label) (b : ℕ)
    (hU : ∀ a ∈ gs, a ∈ U) (hb : ∀ a ∈ gs, b ≤ l a + 1)
    (hbase : ∀ F : Finset C.Label, (∀ a ∈ U, a ∉ F) → IsForest C.network F)
    (F : Finset D.Label) (hF : F.card < b) (hact : ∀ a ∈ F, D.weights a ≠ 0)
    (havoid : ∀ a ∈ U, a ∉ gs → s.label a ∉ F) :
    IsForest D.network F := by
  induction ch with
  | nil =>
      apply hbase F
      intro a ha
      exact havoid a ha (by simp)
  | @snoc gs D s prev a n hnew he hf hp hw ih =>
      change ChainLengths l prev ∧ n = l a at hl
      let g := s.label a
      let A : Finset D.Label := oldPart F
      let Q : Finset (Fin (n + 1)) := pathPart F
      have hinl (i : D.Label) : i ∈ A ↔ Sum.inl i ∈ F := by
        simp only [A, oldPart, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      have hinr (i : Fin (n + 1)) : i ∈ Q ↔ Sum.inr i ∈ F := by
        simp only [Q, pathPart, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      have hnot : g ∉ A := by
        intro h
        have hn := hact (.inl g) ((hinl g).mp h)
        exact hn (by simp [replacementMarked, PathNetwork.replacementWeights, g])
      have hset : A.image (Sum.inl : D.Label → D.Label ⊕ Fin (n + 1)) ∪
          Q.image Sum.inr = F := by
        ext i
        cases i <;> simp [hinl, hinr] <;> rfl
      have hAcard : A.card ≤ F.card := by
        calc
          _ = (A.image (Sum.inl : D.Label → D.Label ⊕ Fin (n + 1))).card :=
            (Finset.card_image_of_injective A Sum.inl_injective).symm
          _ ≤ F.card := Finset.card_le_card (hset ▸ Finset.subset_union_left)
      have hQcard : Q.card ≤ F.card := by
        calc
          _ = (Q.image (Sum.inr : Fin (n + 1) → D.Label ⊕ Fin (n + 1))).card :=
            (Finset.card_image_of_injective Q Sum.inr_injective).symm
          _ ≤ F.card := Finset.card_le_card (hset ▸ Finset.subset_union_right)
      have hQ : Q ≠ Finset.univ := by
        intro h
        rw [h, Finset.card_univ, Fintype.card_fin] at hQcard
        have hlarge := hb a (List.mem_cons_self ..)
        omega
      have hA : IsForest D.network A := by
        apply ih hl.1 (fun i hi => hU i (List.mem_cons_of_mem _ hi))
          (fun i hi => hb i (List.mem_cons_of_mem _ hi)) A (lt_of_le_of_lt hAcard hF)
        · intro i hi
          have ha := hact (.inl i) ((hinl i).mp hi)
          have hig : i ≠ g := fun h => hnot (h ▸ hi)
          exact fun h => ha (by
            change Function.update D.weights g 0 i = 0
            rw [Function.update_of_ne hig, h])
        · intro i hi higs him
          by_cases hia : i = a
          · exact hnot (by simpa only [hia, SectorScaling.extend_label] using him)
          · exact havoid i hi (by simp [hia, higs]) ((hinl _).mp him)
      rw [← hset]
      exact (PathNetwork.isForest_replacement_iff D.network g A hnot Q).mpr
        ⟨hA, fun h => (hQ h).elim⟩

private theorem port_base_forest (G : Network V E) {e f : E} (hef : e ≠ f)
    (hnp : NonParallel G e f) (F : Finset (PortNetwork.Label G))
    (hF : ∀ a ∈ (Finset.univ.erase e).erase f, PortNetwork.originalLabel G a ∉ F) :
    IsForest (PortNetwork.network G) F := by
  have hw : ∀ _ : E, (0 : ℝ) < 1 := fun _ => zero_lt_one
  obtain ⟨S, hS, hm, _⟩ := (mass_pos_iff G _
    (fun i => (strippedWeights_pos hw e f i).le) _).mp (sectorD_pos G hw hef hnp)
  have hpair : IsForest G ({e, f} : Finset E) :=
    Circuit.isForest_of_subset G
      (by simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using hm) hS
  apply Circuit.isForest_of_subset _ _ ((isForest_portLift G _).mpr hpair)
  intro a ha
  rcases a with a | q
  · have hm : a = e ∨ a = f := by
      by_contra hn
      rcases not_or.mp hn with ⟨he, hf⟩
      exact hF a (by simp [he, hf]) ha
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a, by simpa using hm, rfl⟩)
  · apply Finset.mem_union_right
    let j : PortNetwork.PathLabel G → PortNetwork.Label G := Sum.inr
    exact (@Finset.mem_image _ _ (Classical.decEq (PortNetwork.Label G))
      j Finset.univ (j q)).mpr ⟨q, Finset.mem_univ _, rfl⟩

/-- All circuits of the active subdivided graph have at least the minimum
replacement length in edges. -/
theorem subdivision_girth (G : Network V E) {e f : E} (hef : e ≠ f)
    (hnp : NonParallel G e f) (l : E → ℕ) {t : ℝ} (b : ℕ)
    (hb : ∀ a ∈ (Finset.univ.erase e).erase f, b ≤ l a + 1)
    {D : MarkedNetwork} {s : SectorScaling (effectivePorts G e f l t) D}
    (ch : PathChain (effectivePorts G e f l t) t
      (((Finset.univ.erase e).erase f).toList.map (PortNetwork.originalLabel G)) D s)
    (hl : ChainLengths (Sum.elim l (fun _ => 0)) ch)
    (S : Finset {a : D.Label // D.weights a ≠ 0}) (hS : Circuit (activeNetwork D) S) :
    b ≤ S.card := by
  let U := (Finset.univ.erase e).erase f
  let U' : Set (PortNetwork.Label G) := fun i =>
    ∃ a ∈ U, PortNetwork.originalLabel G a = i
  have hmem (i : PortNetwork.Label G) :
      i ∈ U.toList.map (PortNetwork.originalLabel G) ↔ i ∈ U' := by
    change _ ↔ ∃ a ∈ U, PortNetwork.originalLabel G a = i
    simp only [List.mem_map, Finset.mem_toList]
  by_contra! hsmall
  apply hS.1
  apply ((activeEmbedding D).isForest_map_iff S).mp
  apply small_sets_forest ch hl U' b (fun a ha => (hmem a).mp ha)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (hmem a).mp ha
    exact hb i hi
  · intro F hF
    exact port_base_forest G hef hnp F (fun a ha => hF _ ⟨a, ha, rfl⟩)
  · simpa only [Finset.card_map] using hsmall
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    exact i.2
  · intro a ha hn
    exact (hn ((hmem a).mpr ha)).elim

/-- The effective incidence-port ratio converges along the least admissible
length family for any fixed assignment of residues. -/
theorem tendsto_effectivePorts_ratio (G : Network V E) {e f : E}
    (hef : e ≠ f) (hnp : NonParallel G e f) (w : E → ℝ) (hw : ∀ a, 0 < w a)
    (r : E → ℕ) :
    Tendsto (fun t =>
      let C := effectivePorts G e f (fun a => internalLength w r a t) t
      sectorRatio C.network C.weights C.left C.right)
      atTop (nhds (sectorRatio G w e f)) := by
  let C := fun t => effectivePorts G e f (fun a => internalLength w r a t) t
  let W := fun (a : E) t => effectiveWeight (internalLength w r a t + 1) t
  let Z := fun t : ℝ => t ^ (PortNetwork.portEdges G).card
  have heq (t : ℝ) :
      strippedWeights (C t).weights (C t).left (C t).right =
        Sum.elim (strippedWeights (fun a => W a t) e f) (fun _ => t) := by
    funext a
    rcases a with a | p
    · let j := PortNetwork.originalLabel G
      change strippedWeights (C t).weights (j e) (j f) (j a) =
        strippedWeights (fun i => W i t) e f a
      unfold strippedWeights
      by_cases hf' : a = f
      · subst a
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne (j.injective.ne hf'), Function.update_of_ne hf']
        by_cases he' : a = e
        · subst a
          rw [Function.update_self, Function.update_self]
        · rw [Function.update_of_ne (j.injective.ne he'), Function.update_of_ne he']
          change (if a = e ∨ a = f then t else W a t) = W a t
          simp [he', hf']
    · let j := PortNetwork.originalLabel G
      let q : PortNetwork.Label G := Sum.inr p
      change strippedWeights (C t).weights (j e) (j f) q = t
      have hne (a : E) : q ≠ j a := Sum.inr_ne_inl
      rw [strippedWeights, Function.update_of_ne (hne f), Function.update_of_ne (hne e)]
  have hW (a : E) :
      Tendsto (fun t => strippedWeights (fun i => W i t) e f a) atTop
        (nhds (strippedWeights w e f a)) := by
    by_cases hf' : a = f
    · subst a
      simp [strippedWeights]
    · by_cases he' : a = e
      · subst a
        simp [strippedWeights, Function.update_of_ne hf']
      · simpa only [strippedWeights, Function.update_apply, hf', he', ↓reduceIte] using
          tendsto_internalLength_weight w r a (hw a)
  have hevt (P : Finset E → Prop) :
      Tendsto (fun t =>
        mass (C t).network (strippedWeights (C t).weights (C t).left (C t).right)
          (fun F => P (portPart G F)) / Z t) atTop
        (nhds (mass G (strippedWeights w e f) P)) := by
    simp only [heq]
    exact tendsto_port_mass G (fun a t => strippedWeights (fun i => W i t) e f a)
      (strippedWeights w e f) hW P
  obtain ⟨hA, hD⟩ := sectorA_sectorD_pos G hw hef hnp
  apply tendsto_ratio_of_normalized (z := Z) _ _ _ _ hA hD
  · have h := hevt (fun F => e ∉ F ∧ f ∉ F)
    simp only [mem_portPart] at h
    exact h
  · have h := hevt (fun F => e ∈ F ∧ f ∉ F)
    simp only [mem_portPart] at h
    exact h
  · have h := hevt (fun F => e ∉ F ∧ f ∈ F)
    simp only [mem_portPart] at h
    exact h
  · have h := hevt (fun F => e ∈ F ∧ f ∈ F)
    simp only [mem_portPart] at h
    exact h

private def activeLabels (C : MarkedNetwork) : Finset C.Label :=
  Finset.univ.filter fun a => C.weights a ≠ 0

@[simp] private theorem mem_activeLabels (C : MarkedNetwork) (a : C.Label) :
    a ∈ activeLabels C ↔ C.weights a ≠ 0 := by
  simp [activeLabels]

private theorem conn_active (C : MarkedNetwork) (x y : C.Vertex) :
    Conn (activeNetwork C) Finset.univ x y ↔ Conn C.network (activeLabels C) x y := by
  have hh : Finset.univ.map (activeEmbedding C).label = activeLabels C := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
      exact (mem_activeLabels C i.val).mpr i.2
    · intro ha
      exact Finset.mem_map.mpr ⟨⟨a, (mem_activeLabels C a).mp ha⟩, Finset.mem_univ _, rfl⟩
  rw [← hh]
  exact ((activeEmbedding C).conn_map_iff Finset.univ x y).symm

private theorem pathVertex_first (C : MarkedNetwork) (g : C.Label) (n : ℕ) :
    PathNetwork.pathVertex C.network g (0 : Fin (n + 2)) = Sum.inl (C.network.src g) := by
  simp [PathNetwork.pathVertex]

private theorem pathVertex_last (C : MarkedNetwork) (g : C.Label) (n : ℕ) :
    PathNetwork.pathVertex C.network g (Fin.last (n + 1)) = Sum.inl (C.network.dst g) := by
  simp [PathNetwork.pathVertex]

private theorem pathVertex_internal (C : MarkedNetwork) (g : C.Label) {n : ℕ} (i : Fin n) :
    PathNetwork.pathVertex C.network g i.succ.castSucc = Sum.inr i := by
  have h : i.val ≠ n := by omega
  simp [PathNetwork.pathVertex, h]

private theorem conn_fresh_path (C : MarkedNetwork) (g : C.Label) (n : ℕ) {t : ℝ} (ht : t ≠ 0)
    (i j : Fin (n + 2)) :
    Conn (replacementMarked C g n t).network (activeLabels (replacementMarked C g n t))
      (PathNetwork.pathVertex C.network g i) (PathNetwork.pathVertex C.network g j) := by
  let D := replacementMarked C g n t
  let R := Conn D.network (activeLabels D)
  let v : Fin (n + 2) → D.Vertex := PathNetwork.pathVertex C.network g
  let _ : IsTrans D.Vertex R := ⟨fun _ _ _ h₁ h₂ => conn_trans D.network h₁ h₂⟩
  have hs : ∀ a : Fin (n + 1), R (v a.castSucc) (v a.succ) := by
    intro a
    apply Relation.EqvGen.rel
    exact ⟨Sum.inr a, (mem_activeLabels D _).mpr ht, Or.inl ⟨rfl, rfl⟩⟩
  have hlt : ∀ {i j : Fin (n + 2)}, i < j → R (v i) (v j) :=
    fun {i j} hij => (Fin.liftFun_iff_succ R (f := v)).mpr hs hij
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt hij
  · exact conn_refl _ _ _
  · exact conn_symm D.network (hlt hji)

private theorem conn_replacement_old (C : MarkedNetwork) (g : C.Label) (n : ℕ)
    {t : ℝ} (ht : t ≠ 0) {x y : C.Vertex} (h : Conn C.network (activeLabels C) x y) :
    Conn (replacementMarked C g n t).network (activeLabels (replacementMarked C g n t))
      (Sum.inl x) (Sum.inl y) := by
  let D := replacementMarked C g n t
  induction h with
  | refl => exact conn_refl _ _ _
  | symm _ _ _ ih => exact conn_symm D.network ih
  | trans _ _ _ _ _ h₁ h₂ => exact conn_trans D.network h₁ h₂
  | rel x y h =>
      obtain ⟨a, ha, hl⟩ := h
      by_cases hag : a = g
      · subst a
        have hpath := conn_fresh_path C g n ht 0 (Fin.last (n + 1))
        rw [pathVertex_first, pathVertex_last] at hpath
        rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact hs ▸ hd ▸ hpath
        · exact hs ▸ hd ▸ conn_symm D.network hpath
      · have hact : Sum.inl a ∈ activeLabels D := by
          apply (mem_activeLabels D _).mpr
          change Function.update C.weights g 0 a ≠ 0
          rw [Function.update_of_ne hag]
          exact (mem_activeLabels C a).mp ha
        apply Relation.EqvGen.rel
        refine ⟨Sum.inl a, hact, ?_⟩
        rcases hl with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · exact Or.inl ⟨congrArg Sum.inl hs, congrArg Sum.inl hd⟩
        · exact Or.inr ⟨congrArg Sum.inl hs, congrArg Sum.inl hd⟩

/-- Connectivity is preserved through the actual path replacements, with
each discarded zero-weight copy removed. -/
theorem subdivision_connected {C D : MarkedNetwork} {t : ℝ} (ht : t ≠ 0)
    {gs : List C.Label} {s : SectorScaling C D} (ch : PathChain C t gs D s)
    (hC : ∀ x y, Conn (activeNetwork C) Finset.univ x y) :
    ∀ x y, Conn (activeNetwork D) Finset.univ x y := by
  induction ch with
  | nil => exact hC
  | @snoc gs D s prev a n hnew he hf hp hw ih =>
      let g := s.label a
      let K := replacementMarked D g n t
      have reachOld (x : K.Vertex) :
          ∃ y : D.Vertex, Conn K.network (activeLabels K) x (Sum.inl y) := by
        rcases x with x | i
        · exact ⟨x, conn_refl _ _ _⟩
        · refine ⟨D.network.src g, ?_⟩
          have h := conn_fresh_path D g n ht i.succ.castSucc 0
          rwa [pathVertex_internal, pathVertex_first] at h
      intro x y
      obtain ⟨x', hx⟩ := reachOld x
      obtain ⟨y', hy⟩ := reachOld y
      apply (conn_active K x y).mpr
      exact conn_trans _ hx (conn_trans _
        (conn_replacement_old D g n ht ((conn_active D x' y').mp (ih x' y')))
        (conn_symm _ hy))

private theorem color_of_forest {X Y : Type} (G : Network X Y) (F : Finset Y)
    (hF : IsForest G F) :
    ∃ c : X → Bool, ∀ a ∈ F, c (G.src a) ≠ c (G.dst a) := by
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => false, by simp⟩
  | @insert a F ha ih =>
      obtain ⟨hF, hsep⟩ := (isForest_insert_iff G ha).mp hF
      obtain ⟨c, hc⟩ := ih hF
      by_cases h : c (G.src a) = c (G.dst a)
      · let d := fun x => if Conn G F (G.src a) x then !c x else c x
        refine ⟨d, ?_⟩
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · simp only [d, conn_refl G F (G.src i), hsep, ↓reduceIte]
          rw [← h]
          cases c (G.src i) <;> decide
        · have hstep : Conn G F (G.src i) (G.dst i) :=
            .rel _ _ ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
          have hiff : Conn G F (G.src a) (G.src i) ↔ Conn G F (G.src a) (G.dst i) :=
            ⟨fun h => conn_trans G h hstep, fun h => conn_trans G h (conn_symm G hstep)⟩
          by_cases hsrc : Conn G F (G.src a) (G.src i)
          · have hdst := hiff.mp hsrc
            simp [d, hsrc, hdst, hc i hi]
          · have hdst := (not_congr hiff).mp hsrc
            simp [d, hsrc, hdst, hc i hi]
      · exact ⟨c, fun i hi => (Finset.mem_insert.mp hi).elim (fun h' => h' ▸ h) (hc i)⟩

private def altColor (c : Bool) (n : ℕ) : Bool :=
  if n % 2 = 0 then c else !c

private theorem altColor_ne_next (c : Bool) (k : ℕ) : altColor c k ≠ altColor c (k + 1) := by
  by_cases hk : k % 2 = 0
  · have hs : (k + 1) % 2 ≠ 0 := by omega
    cases c <;> simp [altColor, hk, hs]
  · have hs : (k + 1) % 2 = 0 := by omega
    cases c <;> simp [altColor, hk, hs]

private def replacementColor (C : MarkedNetwork) (g : C.Label) (n : ℕ)
    (c : C.Vertex → Bool) : C.Vertex ⊕ Fin n → Bool :=
  Sum.elim c (fun i => altColor (c (C.network.src g)) (i.val + 1))

private theorem replacementColor_pathVertex (C : MarkedNetwork) (g : C.Label) {n : ℕ}
    (c : C.Vertex → Bool)
    (hp : (n + 1) % 2 = if c (C.network.src g) = c (C.network.dst g) then 0 else 1)
    (i : Fin (n + 2)) :
    replacementColor C g n c (PathNetwork.pathVertex C.network g i) =
      altColor (c (C.network.src g)) i.val := by
  by_cases h0 : i.val = 0
  · simp [PathNetwork.pathVertex, h0, replacementColor, altColor]
  · by_cases hlast : i.val = n + 1
    · simp [PathNetwork.pathVertex, hlast, replacementColor, altColor, hp]
      split
      · rename_i h
        exact h.symm
      · rename_i h
        cases hc : c (C.network.src g) <;> cases hd : c (C.network.dst g) <;> simp_all
    · have hsub : i.val - 1 + 1 = i.val := by omega
      simp [PathNetwork.pathVertex, h0, hlast, replacementColor, hsub]

/-- A coloring of the short edges extends over every path whose length has
the specified parity between its attachment vertices. -/
theorem subdivision_colored {C D : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {s : SectorScaling C D} (ch : PathChain C t gs D s)
    {l : C.Label → ℕ} (hl : ChainLengths l ch) (U : Set C.Label)
    (hU : ∀ a ∈ gs, a ∈ U) (c : C.Vertex → Bool)
    (hc : ∀ a ∉ U, c (C.network.src a) ≠ c (C.network.dst a))
    (hpar : ∀ a ∈ gs, (l a + 1) % 2 =
      if c (C.network.src a) = c (C.network.dst a) then 0 else 1) :
    ∃ d : D.Vertex → Bool,
      (∀ a, d (D.network.src (s.label a)) = c (C.network.src a)) ∧
      (∀ a, d (D.network.dst (s.label a)) = c (C.network.dst a)) ∧
      ∀ a, D.weights a ≠ 0 → (∀ i ∈ U, i ∉ gs → s.label i ≠ a) →
        d (D.network.src a) ≠ d (D.network.dst a) := by
  induction ch with
  | nil =>
      refine ⟨c, fun _ => rfl, fun _ => rfl, ?_⟩
      intro a _ ha
      exact hc a (fun h => ha a h (by simp) rfl)
  | @snoc gs D s prev a n hnew he hf hp hw ih =>
      change ChainLengths l prev ∧ n = l a at hl
      obtain ⟨d, hsrc, hdst, hd⟩ := ih hl.1
        (fun i hi => hU i (List.mem_cons_of_mem _ hi))
        (fun i hi => hpar i (List.mem_cons_of_mem _ hi))
      let g := s.label a
      let K := replacementMarked D g n t
      let d' : K.Vertex → Bool := replacementColor D g n d
      have hpar' : (n + 1) % 2 =
          if d (D.network.src g) = d (D.network.dst g) then 0 else 1 := by
        simpa [g, hl.2, hsrc, hdst] using hpar a (List.mem_cons_self ..)
      refine ⟨d', hsrc, hdst, ?_⟩
      intro edge hedge hav
      rcases edge with edge | i
      · have hne : edge ≠ g := by
          intro h
          subst edge
          change Function.update D.weights g 0 g ≠ 0 at hedge
          exact hedge (Function.update_self g 0 D.weights)
        have hwt : D.weights edge ≠ 0 := by
          change Function.update D.weights g 0 edge ≠ 0 at hedge
          rwa [Function.update_of_ne hne] at hedge
        apply hd edge hwt
        intro j hj hjgs hje
        by_cases hja : j = a
        · exact hne (hje.symm.trans (congrArg s.label hja))
        · exact hav j hj (by simp [hja, hjgs]) (congrArg Sum.inl hje)
      · change d' (PathNetwork.pathVertex D.network g i.castSucc) ≠
          d' (PathNetwork.pathVertex D.network g i.succ)
        dsimp only [d']
        rw [replacementColor_pathVertex D g d hpar', replacementColor_pathVertex D g d hpar']
        exact altColor_ne_next _ _

private theorem fresh_incident_old (C : MarkedNetwork) (g : C.Label)
    {n : ℕ} (i : Fin (n + 1)) (x : C.Vertex) :
    Incident (PathNetwork.replacementNetwork C.network g n) (Sum.inr i) (Sum.inl x) ↔
      (i.val = 0 ∧ C.network.src g = x) ∨ (i.val = n ∧ C.network.dst g = x) := by
  have hcast : i.val ≠ n + 1 := i.isLt.ne
  change (PathNetwork.pathVertex C.network g i.castSucc = Sum.inl x ∨
    PathNetwork.pathVertex C.network g i.succ = Sum.inl x) ↔ _
  have hs : PathNetwork.pathVertex C.network g i.castSucc = Sum.inl x ↔
      i.val = 0 ∧ C.network.src g = x := by
    by_cases h : i.val = 0 <;> simp [PathNetwork.pathVertex, h, hcast]
  have hd : PathNetwork.pathVertex C.network g i.succ = Sum.inl x ↔
      i.val = n ∧ C.network.dst g = x := by
    by_cases h : i.val = n <;> simp [PathNetwork.pathVertex, h]
  rw [hs, hd]

private theorem fresh_incident_internal (C : MarkedNetwork) (g : C.Label)
    {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    Incident (PathNetwork.replacementNetwork C.network g n) (Sum.inr i) (Sum.inr j) ↔
      i = j.castSucc ∨ i = j.succ := by
  have hcast : i.val ≠ n + 1 := i.isLt.ne
  change (PathNetwork.pathVertex C.network g i.castSucc = Sum.inr j ∨
    PathNetwork.pathVertex C.network g i.succ = Sum.inr j) ↔ _
  have hs : PathNetwork.pathVertex C.network g i.castSucc = Sum.inr j ↔ i = j.succ := by
    by_cases h : i.val = 0
    · have hp : PathNetwork.pathVertex C.network g i.castSucc = Sum.inl (C.network.src g) := by
        simp [PathNetwork.pathVertex, h]
      rw [hp]
      constructor
      · intro hh
        cases hh
      · intro hh
        have hv : i.val = j.val + 1 := congrArg Fin.val hh
        omega
    · have hp : PathNetwork.pathVertex C.network g i.castSucc =
          Sum.inr (⟨i.val - 1, by omega⟩ : Fin n) := by
        simp only [PathNetwork.pathVertex, Fin.val_castSucc, h, hcast, ↓reduceDIte]
      rw [hp, Sum.inr.injEq, Fin.ext_iff, Fin.ext_iff]
      change i.val - 1 = j.val ↔ i.val = j.val + 1
      omega
  have hd : PathNetwork.pathVertex C.network g i.succ = Sum.inr j ↔ i = j.castSucc := by
    by_cases h : i.val = n
    · have hp : PathNetwork.pathVertex C.network g i.succ = Sum.inl (C.network.dst g) := by
        simp [PathNetwork.pathVertex, h]
      rw [hp]
      constructor
      · intro hh
        cases hh
      · intro hh
        have hv : i.val = j.val := congrArg Fin.val hh
        omega
    · have hp : PathNetwork.pathVertex C.network g i.succ =
          Sum.inr (⟨i.val, by omega⟩ : Fin n) := by
        simp [PathNetwork.pathVertex, h]
      rw [hp, Sum.inr.injEq, Fin.ext_iff, Fin.ext_iff]
      rfl
  rw [hs, hd, or_comm]

private abbrev ActiveIncident (C : MarkedNetwork) (x : C.Vertex) :=
  {a : {a : C.Label // C.weights a ≠ 0} // Incident (activeNetwork C) a x}

private theorem degree_eq_card (C : MarkedNetwork) (x : C.Vertex) :
    degree (activeNetwork C) x = Fintype.card (ActiveIncident C x) := by
  rw [degree, Fintype.card_subtype]

private theorem replacement_degree_old (C : MarkedNetwork) (g : C.Label) (n : ℕ)
    {t : ℝ} (ht : t ≠ 0) (hg : C.weights g ≠ 0) (x : C.Vertex) :
    degree (activeNetwork (replacementMarked C g n t)) (Sum.inl x) =
      degree (activeNetwork C) x := by
  let D := replacementMarked C g n t
  let A := ActiveIncident D (Sum.inl x)
  let B := ActiveIncident C x
  let project : A → C.Label := fun a => Sum.elim id (fun _ => g) a.val.val
  have oldActive {i : C.Label} (hi : D.weights (Sum.inl i) ≠ 0) :
      i ≠ g ∧ C.weights i ≠ 0 := by
    change Function.update C.weights g 0 i ≠ 0 at hi
    by_cases h : i = g
    · subst i
      exact False.elim (hi (Function.update_self g 0 C.weights))
    · exact ⟨h, by simpa only [Function.update_of_ne h] using hi⟩
  have oldInc {i : C.Label} :
      Incident D.network (.inl i) (Sum.inl x) ↔ Incident C.network i x := by
    change (Sum.inl (C.network.src i) = (Sum.inl x : C.Vertex ⊕ Fin n) ∨
      Sum.inl (C.network.dst i) = Sum.inl x) ↔ _
    simp [Incident]
  have freshInc {i : Fin (n + 1)} (hi : Incident D.network (.inr i) (Sum.inl x)) :
      Incident C.network g x :=
    ((fresh_incident_old C g i x).mp hi).elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  let pr : A → B := fun a =>
    match a with
    | ⟨⟨.inl i, hi⟩, h⟩ => ⟨⟨i, (oldActive hi).2⟩, oldInc.mp h⟩
    | ⟨⟨.inr i, _⟩, h⟩ => ⟨⟨g, hg⟩, freshInc h⟩
  have hpr (a : A) : (pr a).val.val = project a := by
    rcases a with ⟨⟨i | i, hi⟩, h⟩ <;> rfl
  have hinj : Function.Injective pr := by
    intro a b hab
    have hab' : project a = project b := (hpr a).symm.trans
      ((congrArg (fun i : B => i.val.val) hab).trans (hpr b))
    apply Subtype.ext
    apply Subtype.ext
    rcases a with ⟨⟨i | i, hi⟩, hai⟩ <;> rcases b with ⟨⟨j | j, hj⟩, hbj⟩
    · exact congrArg Sum.inl hab'
    · exact ((oldActive hi).1 hab').elim
    · exact ((oldActive hj).1 hab'.symm).elim
    · apply congrArg Sum.inr
      apply Fin.ext
      rcases (fresh_incident_old C g i x).mp hai with ⟨hi0, hs⟩ | ⟨hiN, hd⟩ <;>
        rcases (fresh_incident_old C g j x).mp hbj with ⟨hj0, hs'⟩ | ⟨hjN, hd'⟩
      · exact hi0.trans hj0.symm
      · exact (C.network.loopless g (hs.trans hd'.symm)).elim
      · exact (C.network.loopless g (hs'.trans hd.symm)).elim
      · exact hiN.trans hjN.symm
  have hsurj : Function.Surjective pr := by
    rintro ⟨⟨i, hi⟩, hx⟩
    by_cases h : i = g
    · subst i
      change Incident C.network g x at hx
      rcases hx with hs | hd
      · have hinc : Incident D.network (.inr (0 : Fin (n + 1))) (Sum.inl x) :=
          (fresh_incident_old C g 0 x).mpr (Or.inl ⟨rfl, hs⟩)
        exact ⟨⟨⟨.inr 0, ht⟩, hinc⟩, rfl⟩
      · have hinc : Incident D.network (.inr (Fin.last n)) (Sum.inl x) :=
          (fresh_incident_old C g (Fin.last n) x).mpr (Or.inr ⟨rfl, hd⟩)
        exact ⟨⟨⟨.inr (Fin.last n), ht⟩, hinc⟩, rfl⟩
    · have hactive : D.weights (.inl i) ≠ 0 := by
        change Function.update C.weights g 0 i ≠ 0
        rwa [Function.update_of_ne h]
      exact ⟨⟨⟨.inl i, hactive⟩, oldInc.mpr hx⟩, rfl⟩
  exact (degree_eq_card D (Sum.inl x)).trans
    ((Fintype.card_of_bijective ⟨hinj, hsurj⟩).trans (degree_eq_card C x).symm)

private theorem replacement_degree_internal (C : MarkedNetwork) (g : C.Label) {n : ℕ}
    {t : ℝ} (ht : t ≠ 0) (j : Fin n) :
    degree (activeNetwork (replacementMarked C g n t)) (Sum.inr j) = 2 := by
  let D := replacementMarked C g n t
  let A := ActiveIncident D (Sum.inr j)
  let rank : A → Bool := fun a => a.val.val = Sum.inr j.succ
  have two (a : A) : a.val.val = Sum.inr j.castSucc ∨ a.val.val = Sum.inr j.succ := by
    rcases a with ⟨⟨i | i, hi⟩, h⟩
    · change (Sum.inl (C.network.src i) = (Sum.inr j : C.Vertex ⊕ Fin n) ∨
        Sum.inl (C.network.dst i) = Sum.inr j) at h
      simp at h
    · exact ((fresh_incident_internal C g i j).mp h).imp (congrArg Sum.inr) (congrArg Sum.inr)
  have hc : Incident D.network (.inr j.castSucc) (Sum.inr j) :=
    (fresh_incident_internal C g j.castSucc j).mpr (Or.inl rfl)
  have hs : Incident D.network (.inr j.succ) (Sum.inr j) :=
    (fresh_incident_internal C g j.succ j).mpr (Or.inr rfl)
  let a : A := ⟨⟨.inr j.castSucc, ht⟩, hc⟩
  let b : A := ⟨⟨.inr j.succ, ht⟩, hs⟩
  have hra : rank a = false := decide_eq_false (fun h => Fin.castSucc_lt_succ.ne (Sum.inr.inj h))
  have hrb : rank b = true := decide_eq_true rfl
  have hcases (i : A) : i = a ∨ i = b :=
    (two i).imp (fun h => Subtype.ext (Subtype.ext h)) (fun h => Subtype.ext (Subtype.ext h))
  have hbij : Function.Bijective rank := by
    constructor
    · intro i k h
      rcases hcases i with rfl | rfl <;> rcases hcases k with rfl | rfl <;>
        simp_all
    · intro i
      cases i
      · exact ⟨a, hra⟩
      · exact ⟨b, hrb⟩
  exact (degree_eq_card D (Sum.inr j)).trans ((Fintype.card_of_bijective hbij).trans rfl)

private theorem replaced_weight_pos {C D : MarkedNetwork} {s : SectorScaling C D}
    {a : C.Label} {n : ℕ} {t : ℝ} (ht : 0 < t)
    (hw : D.weights (s.label a) = effectiveWeight (n + 1) t) :
    0 < D.weights (s.label a) := by
  rw [hw]
  exact div_pos (pow_pos ht _) (proper_pos n ht)

/-- Subdivision preserves the degree bound at old vertices and adds only
vertices of degree two. -/
theorem subdivision_subcubic {C D : MarkedNetwork} {t : ℝ} (ht : 0 < t)
    {gs : List C.Label} {s : SectorScaling C D} (ch : PathChain C t gs D s)
    (hC : ∀ x, degree (activeNetwork C) x ≤ 3) :
    ∀ x, degree (activeNetwork D) x ≤ 3 := by
  induction ch with
  | nil => exact hC
  | @snoc gs D s prev a n hnew he hf hp hw ih =>
      have hg := (replaced_weight_pos ht hw).ne'
      rintro (x | i)
      · exact (replacement_degree_old D (s.label a) n ht.ne' hg x).trans_le (ih x)
      · exact (replacement_degree_internal D (s.label a) ht.ne' i).trans_le (by decide)

private theorem count_fin {X : Type} {n : ℕ} (emb : Fin n ↪ X) (W : Finset X)
    (hW : ∀ j, emb j ∈ W) : n ≤ W.card := by
  calc
    n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
    _ ≤ _ := Finset.card_le_card_of_injOn emb (fun j _ => hW j) emb.injective.injOn

/-- The last replacement alone contributes as many degree-two vertices as
it has internal vertices. -/
theorem subdivision_degree_two_count {C D : MarkedNetwork} [Fintype D.Vertex]
    {t : ℝ} (ht : t ≠ 0) {gs : List C.Label} {s : SectorScaling C D}
    (ch : PathChain C t gs D s) {l : C.Label → ℕ} (hl : ChainLengths l ch)
    (hn : gs ≠ []) (b : ℕ) (hb : ∀ a ∈ gs, b ≤ l a) :
    b ≤ (Finset.univ.filter fun x => degree (activeNetwork D) x = 2).card := by
  cases ch with
  | nil => exact (hn rfl).elim
  | @snoc gs D s prev a n hnew he hf hp hw =>
      change ChainLengths l prev ∧ n = l a at hl
      have hlen := hb a (List.mem_cons_self ..)
      apply (show b ≤ n by omega).trans
      let emb : Fin n ↪ (replacementMarked D (s.label a) n t).Vertex :=
        ⟨Sum.inr, Sum.inr_injective⟩
      apply count_fin emb
      intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        replacement_degree_internal D (s.label a) ht j⟩

private theorem circuit_map_iff {X Y X' Y' : Type} {G : Network X Y} {H : Network X' Y'}
    (ι : NetworkEmbedding G H) (S : Finset Y) :
    Circuit H (S.map ι.label) ↔ Circuit G S := by
  constructor
  · intro h
    refine ⟨fun hS => h.1 ((ι.isForest_map_iff S).mpr hS), ?_⟩
    intro T hT
    exact (ι.isForest_map_iff T).mp (h.2 _ (Finset.map_ssubset_map.mpr hT))
  · intro h
    refine ⟨fun hS => h.1 ((ι.isForest_map_iff S).mp hS), ?_⟩
    intro T hT
    obtain ⟨R, _, rfl⟩ := Finset.subset_map_iff.mp hT.le
    exact (ι.isForest_map_iff R).mpr (h.2 R (Finset.map_ssubset_map.mp hT))

private def replacementOldEmbedding (C : MarkedNetwork) (g : C.Label) (n : ℕ) (t : ℝ) :
    NetworkEmbedding C.network (replacementMarked C g n t).network where
  vertex := ⟨Sum.inl, Sum.inl_injective⟩
  label := ⟨Sum.inl, Sum.inl_injective⟩
  source _ := rfl
  target _ := rfl

/-- A circuit in a single replacement is either an old circuit avoiding the
replaced label or contains the entire fresh path. -/
private theorem circuit_replacement (C : MarkedNetwork) (g : C.Label) {n : ℕ} {t : ℝ}
    (F : Finset (replacementMarked C g n t).Label)
    (ha : ∀ a ∈ F, (replacementMarked C g n t).weights a ≠ 0)
    (hF : Circuit (replacementMarked C g n t).network F) :
    (Circuit C.network (oldPart F) ∧ pathPart F = ∅) ∨ pathPart F = Finset.univ := by
  let D := replacementMarked C g n t
  let A := oldPart F
  let Q := pathPart F
  let ι := replacementOldEmbedding C g n t
  have hold (i : C.Label) : i ∈ A ↔ Sum.inl i ∈ F := by
    simp only [A, oldPart, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hfresh (i : Fin (n + 1)) : i ∈ Q ↔ Sum.inr i ∈ F := by
    simp only [Q, pathPart, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  have hnot : g ∉ A := by
    intro hg
    apply ha (Sum.inl g) ((hold g).mp hg)
    exact Function.update_self g 0 C.weights
  have hdecomp : (A.image (Sum.inl : C.Label → D.Label)) ∪ Q.image Sum.inr = F := by
    ext a
    rcases a with a | i <;> simp [hold, hfresh] <;> rfl
  by_cases hQ : Q = ∅
  · left
    refine ⟨?_, hQ⟩
    have hh : A.map ι.label = F := by
      apply Finset.ext
      intro b
      constructor
      · intro hb
        obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hb
        exact (hold a).mp ha'
      · intro hb
        rcases b with b | j
        · exact Finset.mem_map.mpr ⟨b, (hold b).mpr hb, rfl⟩
        · exact (Finset.notMem_empty j (hQ ▸ (hfresh j).mpr hb)).elim
    exact (circuit_map_iff ι A).mp (hh ▸ hF)
  · right
    by_contra hn
    have hsub : A.map ι.label ⊂ F := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
      · intro a ha'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha'
        exact (hold i).mp hi
      · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
        intro h
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (h.symm ▸ (hfresh i).mp hi)
        cases hj
    have hA := (ι.isForest_map_iff A).mp (hF.2 _ hsub)
    apply hF.1
    rw [← hdecomp]
    exact (PathNetwork.isForest_replacement_iff C.network g A hnot Q).mpr
      ⟨hA, fun h => (hn h).elim⟩

private def cycleDegreeTwo (C : MarkedNetwork) (W : Finset C.Vertex) (F : Finset C.Label) :
    Finset C.Vertex :=
  W.filter fun x => degree (activeNetwork C) x = 2 ∧ ∃ i ∈ F, Incident C.network i x

private theorem chain_cycle_degree_two {C D : MarkedNetwork} {t : ℝ} (ht : 0 < t)
    {gs : List C.Label} {s : SectorScaling C D} (ch : PathChain C t gs D s)
    {l : C.Label → ℕ} (hl : ChainLengths l ch) (U : Set C.Label)
    (hbase : ∀ F : Finset C.Label, (∀ a ∈ U, a ∉ F) → IsForest C.network F)
    (b : ℕ) (hb : ∀ a ∈ gs, b ≤ l a)
    (W : Finset D.Vertex) (hW : ∀ x, x ∈ W) (F : Finset D.Label) (hF : Circuit D.network F)
    (hact : ∀ a ∈ F, D.weights a ≠ 0)
    (havoid : ∀ a ∈ U, a ∉ gs → s.label a ∉ F) :
    b ≤ (cycleDegreeTwo D W F).card := by
  induction ch with
  | nil =>
      exact (hF.1 (hbase F (fun a ha => havoid a ha (by simp)))).elim
  | @snoc gs D s prev a n hnew he hf hp hw ih =>
      change ChainLengths l prev ∧ n = l a at hl
      let g := s.label a
      let K := replacementMarked D g n t
      let A : Finset D.Label := oldPart F
      have hold (i : D.Label) : i ∈ A ↔ Sum.inl i ∈ F := by
        simp only [A, oldPart, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      have hfresh (i : Fin (n + 1)) : i ∈ pathPart F ↔ Sum.inr i ∈ F := by
        simp only [pathPart, Finset.mem_filter, Finset.mem_univ, true_and]
        rfl
      have hnot : g ∉ A :=
        fun h => hact (.inl g) ((hold g).mp h) (Function.update_self g 0 D.weights)
      rcases circuit_replacement D g F hact hF with ⟨hA, _⟩ | hQ
      · let emb : D.Vertex ↪ K.Vertex := ⟨Sum.inl, Sum.inl_injective⟩
        let W' := W.preimage emb emb.injective.injOn
        have hW' (x : D.Vertex) : x ∈ W' := Finset.mem_preimage.mpr (hW (emb x))
        have hactA (i : D.Label) (hi : i ∈ A) : D.weights i ≠ 0 := by
          have hi' := hact (.inl i) ((hold i).mp hi)
          have hig : i ≠ g := fun h => hnot (h ▸ hi)
          change Function.update D.weights g 0 i ≠ 0 at hi'
          rwa [Function.update_of_ne hig] at hi'
        have havA (i : C.Label) (hi : i ∈ U) (his : i ∉ gs) : s.label i ∉ A := by
          intro h
          by_cases hia : i = a
          · exact hnot (by simpa only [hia] using h)
          · exact havoid i hi (by simp [hia, his]) ((hold _).mp h)
        have hbound := ih hl.1 (fun i hi => hb i (List.mem_cons_of_mem _ hi))
          W' hW' A hA hactA havA
        apply hbound.trans
        apply Finset.card_le_card_of_injOn emb _ emb.injective.injOn
        intro x hx
        obtain ⟨hxdeg, i, hi, hxi⟩ := (Finset.mem_filter.mp hx).2
        apply Finset.mem_filter.mpr
        exact ⟨hW (emb x), (replacement_degree_old D g n ht.ne'
          (replaced_weight_pos ht hw).ne' x).trans hxdeg, Sum.inl i, (hold i).mp hi,
          hxi.elim (fun h => Or.inl (congrArg Sum.inl h)) (fun h => Or.inr (congrArg Sum.inl h))⟩
      · have hlen := hb a (List.mem_cons_self ..)
        apply (show b ≤ n by omega).trans
        let emb : Fin n ↪ K.Vertex := ⟨Sum.inr, Sum.inr_injective⟩
        apply count_fin emb
        intro j
        exact Finset.mem_filter.mpr ⟨hW (emb j), replacement_degree_internal D g ht.ne' j,
          Sum.inr j.castSucc, (hfresh _).mp (hQ.symm ▸ Finset.mem_univ _),
          (fresh_incident_internal D g j.castSucc j).mpr (Or.inl rfl)⟩

/-- Each circuit has at least the minimum internal path length in vertices
of degree two incident to its edges. -/
theorem subdivision_cycle_degree_two (G : Network V E) {e f : E} (hef : e ≠ f)
    (hnp : NonParallel G e f) (l : E → ℕ) {t : ℝ} (ht : 0 < t) (b : ℕ)
    (hb : ∀ a ∈ (Finset.univ.erase e).erase f, b ≤ l a)
    {D : MarkedNetwork} [Fintype D.Vertex] {s : SectorScaling (effectivePorts G e f l t) D}
    (ch : PathChain (effectivePorts G e f l t) t
      (((Finset.univ.erase e).erase f).toList.map (PortNetwork.originalLabel G)) D s)
    (hl : ChainLengths (Sum.elim l (fun _ => 0)) ch)
    (S : Finset {a : D.Label // D.weights a ≠ 0}) (hS : Circuit (activeNetwork D) S) :
    b ≤ (Finset.univ.filter fun x => degree (activeNetwork D) x = 2 ∧
        ∃ i ∈ S, Incident (activeNetwork D) i x).card := by
  let U := (Finset.univ.erase e).erase f
  let U' : Set (PortNetwork.Label G) := fun i =>
    ∃ a ∈ U, PortNetwork.originalLabel G a = i
  have hmem (i : PortNetwork.Label G) :
      i ∈ U.toList.map (PortNetwork.originalLabel G) ↔ i ∈ U' := by
    change _ ↔ ∃ a ∈ U, PortNetwork.originalLabel G a = i
    simp only [List.mem_map, Finset.mem_toList]
  let F := S.map (activeEmbedding D).label
  have hF := (circuit_map_iff (activeEmbedding D) S).mpr hS
  have hact (i : D.Label) (hi : i ∈ F) : D.weights i ≠ 0 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.2
  have hcount := chain_cycle_degree_two ht ch hl U'
    (fun F hF => port_base_forest G hef hnp F (fun a ha => hF _ ⟨a, ha, rfl⟩))
    b (fun a ha => by
      obtain ⟨i, hi, rfl⟩ := (hmem a).mp ha
      exact hb i hi)
    Finset.univ (fun _ => Finset.mem_univ _) F hF hact (fun a ha hn => (hn ((hmem a).mpr ha)).elim)
  convert hcount using 2
  ext x
  simp only [cycleDegreeTwo, Finset.mem_filter, true_and, Finset.mem_univ, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨a, ha, hx⟩
    exact ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩, hx⟩
  · rintro ⟨a, ha, hx⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨i, hi, hx⟩

/-- The fixed collection of port edges and the two marks admits a Boolean
coloring. -/
theorem port_short_colored (G : Network V E) {e f : E} (hef : e ≠ f)
    (hnp : NonParallel G e f) :
    ∃ c : PortNetwork.Port G → Bool, ∀ i : PortNetwork.Label G,
      (¬ ∃ a ∈ (Finset.univ.erase e).erase f, PortNetwork.originalLabel G a = i) →
      c ((PortNetwork.network G).src i) ≠ c ((PortNetwork.network G).dst i) := by
  let P (i : PortNetwork.Label G) : Prop :=
    ¬ ∃ a ∈ (Finset.univ.erase e).erase f, PortNetwork.originalLabel G a = i
  let F : Finset (PortNetwork.Label G) := Finset.univ.filter P
  have hmem (i : PortNetwork.Label G) : i ∈ F ↔ P i := by
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
  have hF := port_base_forest G hef hnp F (fun a ha h => (hmem _).mp h ⟨a, ha, rfl⟩)
  obtain ⟨c, hc⟩ := color_of_forest (PortNetwork.network G) F hF
  exact ⟨c, fun i hi => hc i ((hmem i).mpr hi)⟩

private theorem effectivePorts_pos (G : Network V E) (e f : E) (l : E → ℕ)
    {t : ℝ} (ht : 0 < t) (i : PortNetwork.Label G) : 0 < (effectivePorts G e f l t).weights i := by
  rcases i with a | p
  · change 0 < (if a = e ∨ a = f then t else effectiveWeight (l a + 1) t)
    split
    · exact ht
    · exact div_pos (pow_pos ht _) (proper_pos _ ht)
  · exact ht

/-- Long paths of the parity prescribed by a short-edge coloring give an
actual `Core g` network. All the graph conditions refer to the same active
network used in `subdivision_sectors`. -/
theorem subdivision_core (G : Network V E) {e f a : E} (hef : e ≠ f)
    (hnp : NonParallel G e f) (hae : a ≠ e) (haf : a ≠ f)
    (hG : ∀ x y, Conn G Finset.univ x y) (l : E → ℕ) {t : ℝ} (ht : 0 < t)
    {g : ℕ} (hg : 3 ≤ g)
    (hlen : ∀ i ∈ (Finset.univ.erase e).erase f, max 4 g ≤ l i)
    (c : PortNetwork.Port G → Bool)
    (hc : ∀ i : PortNetwork.Label G,
      (¬ ∃ a ∈ (Finset.univ.erase e).erase f, PortNetwork.originalLabel G a = i) →
      c ((PortNetwork.network G).src i) ≠ c ((PortNetwork.network G).dst i))
    (hpar : ∀ i ∈ (Finset.univ.erase e).erase f, (l i + 1) % 2 =
      if c (PortNetwork.sourcePort G i) = c (PortNetwork.targetPort G i) then 0 else 1)
    {D : MarkedNetwork} [Fintype D.Vertex] {s : SectorScaling (effectivePorts G e f l t) D}
    (ch : PathChain (effectivePorts G e f l t) t
      (((Finset.univ.erase e).erase f).toList.map (PortNetwork.originalLabel G)) D s)
    (hl : ChainLengths (Sum.elim l (fun _ => 0)) ch) :
    Core (activeNetwork D) g := by
  let C := effectivePorts G e f l t
  let U := (Finset.univ.erase e).erase f
  let U' : Set C.Label := fun i => ∃ a ∈ U, PortNetwork.originalLabel G a = i
  let gs := U.toList.map (PortNetwork.originalLabel G)
  have hmem (i : C.Label) : i ∈ gs ↔ i ∈ U' := by
    change _ ↔ ∃ a ∈ U, PortNetwork.originalLabel G a = i
    simp only [gs, List.mem_map, Finset.mem_toList]
  have hne : gs ≠ [] := by
    have hm : PortNetwork.originalLabel G a ∈ gs :=
      (hmem _).mpr ⟨a, by simp [U, hae, haf], rfl⟩
    exact fun h => List.not_mem_nil (h ▸ hm)
  have hgirth : ∀ S, Circuit (activeNetwork D) S → g ≤ S.card :=
    subdivision_girth G hef hnp l g (fun i hi => by
      have hh := (le_max_right 4 g).trans (hlen i hi)
      omega) ch hl
  have hsimple (i j : {i : D.Label // D.weights i ≠ 0})
      (hh : Link (activeNetwork D) j ((activeNetwork D).src i) ((activeNetwork D).dst i)) :
      i = j := by
    by_contra hn
    have hcard := hgirth _ (Circuit.circuit_pair_of_parallel (activeNetwork D) hn hh)
    rw [@Finset.card_pair _ i j (Classical.decEq _) hn] at hcard
    omega
  obtain ⟨d, _, _, hd⟩ := subdivision_colored ch hl U' (fun i hi => (hmem i).mp hi) c hc
    (by
      intro i hi
      obtain ⟨a, ha, rfl⟩ := (hmem i).mp hi
      exact hpar a ha)
  have hconn : ∀ x y, Conn (activeNetwork C) Finset.univ x y := by
    intro x y
    apply (conn_active C x y).mpr
    apply conn_mono C.network (F := Finset.univ) _
      (ports_connected G hG x y)
    intro i _
    exact (mem_activeLabels C i).mpr (effectivePorts_pos G e f l ht i).ne'
  have hdeg (x : C.Vertex) : degree (activeNetwork C) x ≤ 3 := by
    let B := {i : PortNetwork.Label G // Incident (PortNetwork.network G) i x}
    let emb : ActiveIncident C x → B := fun i => ⟨i.val.val, i.2⟩
    have hle := Fintype.card_le_of_injective emb (fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun a : B => a.val) h)))
    rw [degree_eq_card]
    apply hle.trans
    have hdeg' := PortNetwork.degree_le_three G x
    rwa [degree, ← Fintype.card_subtype] at hdeg'
  refine ⟨⟨hsimple, ⟨d, ?_⟩, hgirth⟩, subdivision_connected ht.ne' ch hconn,
    subdivision_subcubic ht ch hdeg, ?_, ?_⟩
  · intro i
    exact hd i.val i.2 (fun a ha hn => (hn ((hmem a).mpr ha)).elim)
  · apply subdivision_degree_two_count ht.ne' ch hl hne
    intro i hi
    obtain ⟨a, ha, rfl⟩ := (hmem i).mp hi
    exact (le_max_left 4 g).trans (hlen a ha)
  · exact subdivision_cycle_degree_two G hef hnp l ht 3
      (fun i hi => (show 3 ≤ max 4 g from (by decide : 3 ≤ 4).trans (le_max_left _ _)).trans
        (hlen i hi)) ch hl

/-- The sign consequence of `lem:core` required by `cubic_of_reductions`. -/
theorem approx : ∀ g, 3 ≤ g → ¬ Weighted → ∀ᶠ t in Filter.atTop, ¬ TestAt Core g t := by
  intro g hg h
  obtain ⟨V, E, _, _, G, w, e, f, a, hw, hconn, hef, hnp, hae, haf, hcov⟩ :=
    connected_violation h
  obtain ⟨c, hc⟩ := port_short_colored G hef hnp
  let r (i : E) : ℕ :=
    if c (PortNetwork.sourcePort G i) = c (PortNetwork.targetPort G i) then 0 else 1
  let l (t : ℝ) (i : E) := internalLength w r i t
  let C (t : ℝ) := effectivePorts G e f (l t) t
  have hlim : Tendsto (fun t => sectorRatio (C t).network (C t).weights (C t).left (C t).right)
      atTop (nhds (sectorRatio G w e f)) := tendsto_effectivePorts_ratio G hef hnp w hw r
  have hlt : sectorRatio G w e f < 1 := by
    apply lt_of_not_ge
    intro hQ
    exact hcov.not_ge ((cov_nonpos_iff_one_le_sectorRatio G hw hef hnp).mpr hQ)
  have hevent := hlim.eventually (Iio_mem_nhds hlt)
  have hlength : ∀ᶠ t in atTop, ∀ i, max 4 g ≤ l t i :=
    eventually_all.mpr fun i => (tendsto_atTop.1 (tendsto_internalLength w r i (hw i))) _
  have hparity : ∀ᶠ t in atTop, ∀ i, (l t i + 1) % 2 = r i :=
    eventually_all.mpr fun i => (eventually_internalLength_spec w r i (hw i)).mono
      (fun _ h => h.2.1.trans (by dsimp only [r]; split <;> decide))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hevent, hlength, hparity]
    with t ht htQ htlen htpar
  obtain ⟨D, s, ch, vD, m, n, _, _, hmn, hl, _, hA, hB, hC, hD⟩ :=
    subdivision_sectors G hef (l t) ht
  have hcore := subdivision_core G hef hnp hae haf hconn (l t) ht hg
    (fun i _ => htlen i) c hc (fun i _ => htpar i) ch hl
  let z := ∏ i ∈ (Finset.univ.erase e).erase f, properPathWeight (l t i + 1) t
  have hz : 0 < z := Finset.prod_pos fun i _ => proper_pos (l t i) ht
  have hQ : sectorRatio (activeNetwork D) (fun _ => t) m n =
      sectorRatio (C t).network (C t).weights (C t).left (C t).right := by
    unfold sectorRatio
    rw [hA, hB, hC, hD, ratio_rescale _ _ _ _ _ hz.ne']
  have hnp' : NonParallel (activeNetwork D) m n := fun hp => hmn (hcore.1.1 m n hp)
  have hpositive : 0 < cov (activeNetwork D) (fun _ => t) m n := by
    apply lt_of_not_ge
    intro hnonpos
    have h1 := (cov_nonpos_iff_one_le_sectorRatio (activeNetwork D)
      (fun _ => ht) hmn hnp').mp hnonpos
    rw [hQ] at h1
    exact (not_lt_of_ge h1) htQ
  exact fun hTest => hpositive.not_ge (hTest (activeNetwork D) hcore m n hmn)

end LargeFugacity.CoreApproximation
