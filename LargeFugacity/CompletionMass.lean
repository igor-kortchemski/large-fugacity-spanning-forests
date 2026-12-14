module

public import LargeFugacity.ExteriorMass
public import LargeFugacity.Circuit
public import LargeFugacity.ForestFactor
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Sector masses after adjoining an exterior forest

This is the graph-independent part of the completion estimate in Lemma 6.3.
The core and exterior use the same original labelled network.  Incidence in
the core is an explicit hypothesis on the set `C` of core vertices.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace LargeFugacity.CompletionMass

open ForestCorrelations

universe u v
variable {V : Type u} {E : Type v}

/-- Every connected component of `F` contains at most one vertex of `C`. -/
def ComponentsMeetCoreOnce (G : Network V E) (C : Finset V) (F : Finset E) : Prop :=
  ∀ {x y : V}, Conn G F x y → x ∈ C → y ∈ C → x = y

/-- Connectivity between core vertices in a core/exterior union already
holds using only the core labels. -/
theorem conn_core_of_conn_union (G : Network V E) {C : Finset V}
    {K F : Finset E} (hF : ComponentsMeetCoreOnce G C F)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hconn : Conn G (K ∪ F) x y) :
    Conn G K x y := by
  have aux : ∀ {a b : V}, Conn G (K ∪ F) a b →
      Conn G F a b ∨ ∃ u v : V, u ∈ C ∧ v ∈ C ∧
        Conn G F a u ∧ Conn G F b v ∧ Conn G K u v := by
    intro a b h
    induction h with
    | rel a b h =>
        obtain ⟨e, he, hlink⟩ := h
        rcases Finset.mem_union.mp he with heK | heF
        · right
          have hi := hincidence e heK
          rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
          · exact ⟨G.src e, G.dst e, hi.1, hi.2,
              hs ▸ conn_refl G F _, hd ▸ conn_refl G F _,
              Relation.EqvGen.rel _ _ ⟨e, heK, Or.inl ⟨rfl, rfl⟩⟩⟩
          · exact ⟨G.dst e, G.src e, hi.2, hi.1,
              hd ▸ conn_refl G F _, hs ▸ conn_refl G F _,
              Relation.EqvGen.rel _ _ ⟨e, heK, Or.inr ⟨rfl, rfl⟩⟩⟩
        · exact Or.inl (Relation.EqvGen.rel _ _ ⟨e, heF, hlink⟩)
    | refl a => exact Or.inl (conn_refl G F a)
    | symm _ _ _ ih =>
        rcases ih with h | ⟨u, v, hu, hv, hau, hbv, huv⟩
        · exact Or.inl (conn_symm G h)
        · exact Or.inr ⟨v, u, hv, hu, hbv, hau, conn_symm G huv⟩
    | trans a b c _ _ ih₁ ih₂ =>
        rcases ih₁ with hab | ⟨u, v, hu, hv, hau, hbv, huv⟩ <;>
          rcases ih₂ with hbc | ⟨w, z, hw, hz, hcw, hbz, hwz⟩
        · exact Or.inl (conn_trans G hab hbc)
        · exact Or.inr ⟨w, z, hw, hz, conn_trans G hab hcw, hbz, hwz⟩
        · exact Or.inr ⟨u, v, hu, hv, hau,
            conn_trans G (conn_symm G hbc) hbv, huv⟩
        · have hvw : v = w := hF (conn_trans G (conn_symm G hbv) hcw) hv hw
          subst w
          exact Or.inr ⟨u, z, hu, hz, hau, hbz, conn_trans G huv hwz⟩
  rcases aux hconn with h | ⟨u, v, hu, hv, hxu, hyv, huv⟩
  · have hxy : x = y := hF h hx hy
    subst y
    exact conn_refl G K x
  · have hxu' : x = u := hF hxu hx hu
    have hyv' : y = v := hF hyv hy hv
    simpa [hxu', hyv'] using huv

/-- Adjoining a core forest and an exterior forest gives a forest when their
labels are disjoint and each exterior component meets the core at most once. -/
theorem isForest_union (G : Network V E) {C : Finset V} {K F : Finset E}
    (hdisj : Disjoint K F)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    (hgood : ComponentsMeetCoreOnce G C F)
    (hK : IsForest G K) (hF : IsForest G F) : IsForest G (K ∪ F) := by
  induction K using Finset.induction_on with
  | empty => simpa using hF
  | @insert e K he ih =>
      have heF : e ∉ F := fun heF => Finset.disjoint_left.mp hdisj
        (Finset.mem_insert_self e K) heF
      have hKe : IsForest G K := Circuit.isForest_of_subset G
        (Finset.subset_insert e K) hK
      have hsubdisj : Disjoint K F := Finset.disjoint_of_subset_left
        (Finset.subset_insert e K) hdisj
      have hincidenceK : ∀ g ∈ K, G.src g ∈ C ∧ G.dst g ∈ C := by
        intro g hg
        exact hincidence g (Finset.mem_insert_of_mem hg)
      rw [Finset.insert_union]
      apply (isForest_insert_iff G (by simpa [Finset.mem_union] using ⟨he, heF⟩)).mpr
      refine ⟨ih hsubdisj hincidenceK hKe, ?_⟩
      intro hconn
      have heCore : IsForest G (insert e K) := hK
      apply heCore e (Finset.mem_insert_self e K)
      simpa only [Finset.erase_insert he] using
        conn_core_of_conn_union G hgood hincidenceK
          (hincidence e (by simp)).1 (hincidence e (by simp)).2 hconn

/-- Forests containing neither marked label. -/
def SectorNone (e f : E) (F : Finset E) : Prop := e ∉ F ∧ f ∉ F

/-- Forests containing the first but not the second marked label. -/
def SectorLeft (e f : E) (F : Finset E) : Prop := e ∈ F ∧ f ∉ F

/-- Forests containing the second but not the first marked label. -/
def SectorRight (e f : E) (F : Finset E) : Prop := e ∉ F ∧ f ∈ F

/-- Forests containing both marked labels. -/
def SectorBoth (e f : E) (F : Finset E) : Prop := e ∈ F ∧ f ∈ F

/-- The neither-mark sector depends only on the core labels. -/
theorem sectorNone_union_iff {K F : Finset E} {e f : E}
    (hdisj : Disjoint K F) (he : e ∈ K) (hf : f ∈ K) :
    SectorNone e f (K ∪ F) ↔ SectorNone e f K := by
  have heF : e ∉ F := fun h => Finset.disjoint_left.mp hdisj he h
  have hfF : f ∉ F := fun h => Finset.disjoint_left.mp hdisj hf h
  simp [SectorNone, he, hf, heF, hfF]

/-- The first-mark sector depends only on the core labels. -/
theorem sectorLeft_union_iff {K F : Finset E} {e f : E}
    (hdisj : Disjoint K F) (he : e ∈ K) (hf : f ∈ K) :
    SectorLeft e f (K ∪ F) ↔ SectorLeft e f K := by
  have hfF : f ∉ F := fun h => Finset.disjoint_left.mp hdisj hf h
  simp [SectorLeft, he, hf, hfF]

/-- The second-mark sector depends only on the core labels. -/
theorem sectorRight_union_iff {K F : Finset E} {e f : E}
    (hdisj : Disjoint K F) (he : e ∈ K) (hf : f ∈ K) :
    SectorRight e f (K ∪ F) ↔ SectorRight e f K := by
  have heF : e ∉ F := fun h => Finset.disjoint_left.mp hdisj he h
  simp [SectorRight, he, hf, heF]

/-- The both-marks sector depends only on the core labels. -/
theorem sectorBoth_union_iff {K F : Finset E} {e f : E}
    (_hdisj : Disjoint K F) (_he : e ∈ K) (_hf : f ∈ K) :
    SectorBoth e f (K ∪ F) ↔ SectorBoth e f K := by
  simp [SectorBoth, _he, _hf]

/-- A core-sector weighted sum. -/
def coreSectorMass (G : Network V E) (w : E → ℝ) (K : Finset E)
    (A : Finset E → Prop) : ℝ := massOn G w K A

/-- The full weighted sum of exterior forests. -/
def exteriorMass (G : Network V E) (w : E → ℝ) (R : Finset E) : ℝ :=
  massOn G w R (fun _ => True)

/-- The weighted sum of exterior forests whose components meet the core at
most once. -/
def goodExteriorMass (G : Network V E) (w : E → ℝ) (C : Finset V)
    (R : Finset E) : ℝ := massOn G w R (ComponentsMeetCoreOnce G C)

/-- A completed core-sector weighted sum. -/
def completedSectorMass (G : Network V E) (w : E → ℝ) (K R : Finset E)
    (A : Finset E → Prop) : ℝ := massOn G w (K ∪ R) A

private theorem inter_union_eq_left {K R X Y : Finset E} (hdisj : Disjoint K R)
    (hX : X ⊆ K) (hY : Y ⊆ R) : (X ∪ Y) ∩ K = X := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heX | heY, heK⟩
    · exact heX
    · exact (Finset.disjoint_left.mp hdisj heK (hY heY)).elim
  · exact fun he => ⟨Or.inl he, hX he⟩

private theorem inter_union_eq_right {K R X Y : Finset E} (hdisj : Disjoint K R)
    (hX : X ⊆ K) (hY : Y ⊆ R) : (X ∪ Y) ∩ R = Y := by
  ext e
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨heX | heY, heR⟩
    · exact (Finset.disjoint_left.mp hdisj (hX heX) heR).elim
    · exact heY
  · exact fun he => ⟨Or.inr he, hY he⟩

private theorem inter_union_inter {K R F : Finset E} (hF : F ⊆ K ∪ R) :
    F ∩ K ∪ F ∩ R = F := by
  ext e
  simp only [Finset.mem_union, Finset.mem_inter]
  constructor
  · rintro (⟨heF, _⟩ | ⟨heF, _⟩) <;> exact heF
  · intro heF
    exact (Finset.mem_union.mp (hF heF)).imp (fun heK => ⟨heF, heK⟩)
      (fun heR => ⟨heF, heR⟩)

/-- On the good exterior event, completed masses factor exactly. -/
theorem massOn_union_good (G : Network V E) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    (w : E → ℝ) (A : Finset E → Prop) :
    massOn G w (K ∪ R) (fun F =>
        A (F ∩ K) ∧ ComponentsMeetCoreOnce G C (F ∩ R)) =
      coreSectorMass G w K A * goodExteriorMass G w C R := by
  have hforest {F : Finset E} (hF : F ⊆ K ∪ R) :
      IsForest G F ∧ ComponentsMeetCoreOnce G C (F ∩ R) ↔
        IsForest G (F ∩ K) ∧ IsForest G (F ∩ R) ∧
          ComponentsMeetCoreOnce G C (F ∩ R) := by
    constructor
    · rintro ⟨hFunion, hgood⟩
      exact ⟨Circuit.isForest_of_subset G Finset.inter_subset_left hFunion,
        Circuit.isForest_of_subset G Finset.inter_subset_left hFunion, hgood⟩
    · rintro ⟨hK, hR, hgood⟩
      refine ⟨?_, hgood⟩
      rw [← inter_union_inter hF]
      exact isForest_union G
        (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right)
        (fun e he => hincidence e (Finset.inter_subset_right he)) hgood hK hR
  unfold coreSectorMass goodExteriorMass
  unfold massOn
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  apply Finset.sum_bij' (fun F _ => (F ∩ K, F ∩ R)) (fun P _ => P.1 ∪ P.2)
  · intro F _
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro P hP
    rw [Finset.mem_product] at hP
    exact Finset.mem_powerset.mpr (Finset.union_subset
      ((Finset.mem_powerset.mp hP.1).trans Finset.subset_union_left)
      ((Finset.mem_powerset.mp hP.2).trans Finset.subset_union_right))
  · intro F hF
    exact inter_union_inter (Finset.mem_powerset.mp hF)
  · intro P hP
    rw [Finset.mem_product] at hP
    exact Prod.ext
      (inter_union_eq_left hdisj (Finset.mem_powerset.mp hP.1)
        (Finset.mem_powerset.mp hP.2))
      (inter_union_eq_right hdisj (Finset.mem_powerset.mp hP.1)
        (Finset.mem_powerset.mp hP.2))
  · intro F hF
    have hFsub := Finset.mem_powerset.mp hF
    have hd : Disjoint (F ∩ K) (F ∩ R) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hunion : F ∩ K ∪ F ∩ R = F := inter_union_inter hFsub
    by_cases hK : IsForest G (F ∩ K) ∧ A (F ∩ K)
    · by_cases hR : IsForest G (F ∩ R) ∧ ComponentsMeetCoreOnce G C (F ∩ R)
      · have hcond : IsForest G F ∧ A (F ∩ K) ∧
            ComponentsMeetCoreOnce G C (F ∩ R) :=
          ⟨((hforest hFsub).mpr ⟨hK.1, hR.1, hR.2⟩).1, hK.2, hR.2⟩
        rw [ite_eq_left hcond, ite_eq_left hK, ite_eq_left hR, ← Finset.prod_union hd, hunion]
      · have hFcond : ¬ (IsForest G F ∧ A (F ∩ K) ∧
            ComponentsMeetCoreOnce G C (F ∩ R)) := by
          rintro ⟨hf, _, hgood⟩
          exact hR ⟨Circuit.isForest_of_subset G Finset.inter_subset_left hf, hgood⟩
        rw [ite_eq_right hFcond, ite_eq_left hK, ite_eq_right hR, mul_zero]
    · have hFcond : ¬ (IsForest G F ∧ A (F ∩ K) ∧
          ComponentsMeetCoreOnce G C (F ∩ R)) := by
        rintro ⟨hf, hA, _⟩
        exact hK ⟨Circuit.isForest_of_subset G Finset.inter_subset_left hf, hA⟩
      rw [ite_eq_right hFcond, ite_eq_right hK, zero_mul]

private theorem massOn_mono (G : Network V E) (w : E → ℝ) (L : Finset E)
    (hw : ∀ e, 0 ≤ w e) {A B : Finset E → Prop}
    (h : ∀ F, IsForest G F → A F → B F) : massOn G w L A ≤ massOn G w L B := by
  unfold massOn
  apply Finset.sum_le_sum
  intro F _
  by_cases hF : IsForest G F
  · by_cases hA : A F
    · simp only [hF, hA, h F hF hA, and_self, ↓reduceIte]
      exact le_rfl
    · by_cases hB : B F
      · simp only [hF, hA, hB, and_self, ↓reduceIte]
        exact Finset.prod_nonneg fun e _ => hw e
      · simp [hF, hA, hB]
  · simp [hF]

/-- Every completed sector is bounded by the product of its core sector and
the full exterior forest sum. -/
theorem completedSectorMass_le (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {K R : Finset E} (hdisj : Disjoint K R)
    (A : Finset E → Prop)
    (hA : ∀ F, F ⊆ K ∪ R → (A F ↔ A (F ∩ K))) :
    completedSectorMass G w K R A ≤ coreSectorMass G w K A * exteriorMass G w R := by
  let r : Finset E → Finset E × Finset E := fun F => (F ∩ K, F ∩ R)
  let Q : Finset E × Finset E → ℝ := fun P =>
    (if IsForest G P.1 ∧ A P.1 then ∏ e ∈ P.1, w e else 0) *
      if IsForest G P.2 then ∏ e ∈ P.2, w e else 0
  have hQ_nonneg (P : Finset E × Finset E) : 0 ≤ Q P := by
    dsimp [Q]
    apply mul_nonneg <;>
      split_ifs <;> first |
        exact Finset.prod_nonneg fun e _ => hw e | exact le_rfl
  have hr_inj : Set.InjOn r (K ∪ R).powerset := by
    intro X hX Y hY hxy
    have h := congrArg (fun P : Finset E × Finset E => P.1 ∪ P.2) hxy
    exact (inter_union_inter (Finset.mem_powerset.mp hX)).symm.trans
      (h.trans (inter_union_inter (Finset.mem_powerset.mp hY)))
  unfold completedSectorMass coreSectorMass exteriorMass
  unfold massOn
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  simp only [and_true]
  change (∑ F ∈ (K ∪ R).powerset,
      if IsForest G F ∧ A F then ∏ e ∈ F, w e else 0) ≤
    ∑ P ∈ K.powerset ×ˢ R.powerset, Q P
  calc
    (∑ F ∈ (K ∪ R).powerset,
        if IsForest G F ∧ A F then ∏ e ∈ F, w e else 0) ≤
        ∑ F ∈ (K ∪ R).powerset, Q (r F) := by
      apply Finset.sum_le_sum
      intro F hF
      have hFsub := Finset.mem_powerset.mp hF
      by_cases hcond : IsForest G F ∧ A F
      · have hK : IsForest G (F ∩ K) :=
          Circuit.isForest_of_subset G Finset.inter_subset_left hcond.1
        have hR : IsForest G (F ∩ R) :=
          Circuit.isForest_of_subset G Finset.inter_subset_left hcond.1
        have hAK : A (F ∩ K) := (hA F hFsub).mp hcond.2
        have hd : Disjoint (F ∩ K) (F ∩ R) :=
          hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        dsimp [Q, r]
        rw [ite_eq_left hcond, ite_eq_left ⟨hK, hAK⟩, ite_eq_left hR,
          ← Finset.prod_union hd, inter_union_inter hFsub]
      · rw [ite_eq_right hcond]
        exact hQ_nonneg (r F)
    _ = ∑ P ∈ (K ∪ R).powerset.image r, Q P := by
      rw [Finset.sum_image hr_inj]
    _ ≤ ∑ P ∈ K.powerset ×ˢ R.powerset, Q P := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro P hP
        obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hP
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
            Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · intro P _ _
        exact hQ_nonneg P

/-- The good exterior sum gives the complementary lower bound. -/
theorem core_mul_good_le_completedSectorMass (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    (A : Finset E → Prop)
    (hA : ∀ F, F ⊆ K ∪ R → (A F ↔ A (F ∩ K))) :
    coreSectorMass G w K A * goodExteriorMass G w C R ≤
      completedSectorMass G w K R A := by
  have hfactor := massOn_union_good G hdisj hincidence w A
  have hgood : massOn G w (K ∪ R) (fun F =>
      A F ∧ ComponentsMeetCoreOnce G C (F ∩ R)) =
      coreSectorMass G w K A * goodExteriorMass G w C R := by
    rw [← hfactor]
    unfold massOn
    apply Finset.sum_congr rfl
    intro F hF
    dsimp only
    simp only [hA F (Finset.mem_powerset.mp hF)]
    split_ifs <;> simp_all only
  unfold completedSectorMass
  rw [← hgood]
  exact massOn_mono G w (K ∪ R) hw (fun _ _ h => h.1)

/-- The completed sector lies between the good and full exterior multiples
of the original core sector. -/
theorem completedSectorMass_bounds (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    (A : Finset E → Prop)
    (hA : ∀ F, F ⊆ K ∪ R → (A F ↔ A (F ∩ K))) :
    coreSectorMass G w K A * goodExteriorMass G w C R ≤
        completedSectorMass G w K R A ∧
      completedSectorMass G w K R A ≤ coreSectorMass G w K A * exteriorMass G w R :=
  ⟨core_mul_good_le_completedSectorMass G w hw hdisj hincidence A hA,
    completedSectorMass_le G w hw hdisj A hA⟩

private theorem sectorNone_inter_iff {K R F : Finset E} {e f : E}
    (hdisj : Disjoint K R) (he : e ∈ K) (hf : f ∈ K) (hF : F ⊆ K ∪ R) :
    SectorNone e f F ↔ SectorNone e f (F ∩ K) := by
  have heR : e ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj he (Finset.mem_inter.mp h).2
  have hfR : f ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj hf (Finset.mem_inter.mp h).2
  conv_lhs => rw [← inter_union_inter hF]
  simp [SectorNone, heR, hfR]

private theorem sectorLeft_inter_iff {K R F : Finset E} {e f : E}
    (hdisj : Disjoint K R) (he : e ∈ K) (hf : f ∈ K) (hF : F ⊆ K ∪ R) :
    SectorLeft e f F ↔ SectorLeft e f (F ∩ K) := by
  have heR : e ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj he (Finset.mem_inter.mp h).2
  have hfR : f ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj hf (Finset.mem_inter.mp h).2
  conv_lhs => rw [← inter_union_inter hF]
  simp [SectorLeft, heR, hfR]

private theorem sectorRight_inter_iff {K R F : Finset E} {e f : E}
    (hdisj : Disjoint K R) (he : e ∈ K) (hf : f ∈ K) (hF : F ⊆ K ∪ R) :
    SectorRight e f F ↔ SectorRight e f (F ∩ K) := by
  have heR : e ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj he (Finset.mem_inter.mp h).2
  have hfR : f ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj hf (Finset.mem_inter.mp h).2
  conv_lhs => rw [← inter_union_inter hF]
  simp [SectorRight, heR, hfR]

private theorem sectorBoth_inter_iff {K R F : Finset E} {e f : E}
    (hdisj : Disjoint K R) (he : e ∈ K) (hf : f ∈ K) (hF : F ⊆ K ∪ R) :
    SectorBoth e f F ↔ SectorBoth e f (F ∩ K) := by
  have heR : e ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj he (Finset.mem_inter.mp h).2
  have hfR : f ∉ F ∩ R := fun h => Finset.disjoint_left.mp hdisj hf (Finset.mem_inter.mp h).2
  conv_lhs => rw [← inter_union_inter hF]
  simp [SectorBoth, heR, hfR]

/-- Neither-mark completed-sector bounds. -/
theorem sectorNone_bounds (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K) :
    coreSectorMass G w K (SectorNone e f) * goodExteriorMass G w C R ≤
        completedSectorMass G w K R (SectorNone e f) ∧
      completedSectorMass G w K R (SectorNone e f) ≤
        coreSectorMass G w K (SectorNone e f) * exteriorMass G w R :=
  completedSectorMass_bounds G w hw hdisj hincidence _
    (fun _ hF => sectorNone_inter_iff hdisj he hf hF)

/-- First-mark completed-sector bounds. -/
theorem sectorLeft_bounds (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K) :
    coreSectorMass G w K (SectorLeft e f) * goodExteriorMass G w C R ≤
        completedSectorMass G w K R (SectorLeft e f) ∧
      completedSectorMass G w K R (SectorLeft e f) ≤
        coreSectorMass G w K (SectorLeft e f) * exteriorMass G w R :=
  completedSectorMass_bounds G w hw hdisj hincidence _
    (fun _ hF => sectorLeft_inter_iff hdisj he hf hF)

/-- Second-mark completed-sector bounds. -/
theorem sectorRight_bounds (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K) :
    coreSectorMass G w K (SectorRight e f) * goodExteriorMass G w C R ≤
        completedSectorMass G w K R (SectorRight e f) ∧
      completedSectorMass G w K R (SectorRight e f) ≤
        coreSectorMass G w K (SectorRight e f) * exteriorMass G w R :=
  completedSectorMass_bounds G w hw hdisj hincidence _
    (fun _ hF => sectorRight_inter_iff hdisj he hf hF)

/-- Both-marks completed-sector bounds. -/
theorem sectorBoth_bounds (G : Network V E) (w : E → ℝ)
    (hw : ∀ e, 0 ≤ w e) {C : Finset V} {K R : Finset E}
    (hdisj : Disjoint K R)
    (hincidence : ∀ e ∈ K, G.src e ∈ C ∧ G.dst e ∈ C)
    {e f : E} (he : e ∈ K) (hf : f ∈ K) :
    coreSectorMass G w K (SectorBoth e f) * goodExteriorMass G w C R ≤
        completedSectorMass G w K R (SectorBoth e f) ∧
      completedSectorMass G w K R (SectorBoth e f) ≤
        coreSectorMass G w K (SectorBoth e f) * exteriorMass G w R :=
  completedSectorMass_bounds G w hw hdisj hincidence _
    (fun _ hF => sectorBoth_inter_iff hdisj he hf hF)

end LargeFugacity.CompletionMass

end
