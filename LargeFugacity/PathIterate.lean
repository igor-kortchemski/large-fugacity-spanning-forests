module

public import LargeFugacity.PathNetwork
public import LargeFugacity.RatioSectors
public import LargeFugacity.PathLength
import Mathlib.Tactic

/-!
# Iterated path replacement

The one-edge path replacement is expressed below as an exact common scaling of
an arbitrary forest event.  Specializing to the four marked sectors and
composing the resulting scaling steps preserves an embedding of all earlier
labels, including the two marks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.PathIterate

open ForestCorrelations
open LargeFugacity.EffectivePath
open LargeFugacity.PathNetwork
open LargeFugacity.RatioSectors

universe u v

private theorem massOn_update_zero_erase {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) (P : Finset E → Prop) :
    massOn G (Function.update w g 0) (Finset.univ.erase g) P =
      massOn G w (Finset.univ.erase g) P := by
  unfold massOn
  apply Finset.sum_congr rfl
  intro F hF
  by_cases h : IsForest G F ∧ P F
  · simp only [h]
    apply Finset.prod_congr rfl
    intro e he
    exact Function.update_of_ne (Finset.ne_of_mem_erase
      ((Finset.mem_powerset.mp hF) he)) _ _
  · simp [h]

/-- Replacing `g` by a path with its old injected copy weighted zero scales an
event mass by the proper-path mass, provided the full path weight is the
proper-path mass times the original weight of `g` and the event ignores `g`. -/
theorem mass_replacement_scale {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) {l : ℕ} (t : ℝ)
    (P : Finset E → Prop) (hP : ∀ A, P (insert g A) ↔ P A)
    (hfull : t ^ (l + 1) = properPathWeight (l + 1) t * w g) :
    mass (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
        (fun F => P (oldPart F)) =
      properPathWeight (l + 1) t * mass G w P := by
  let z := Function.update w g 0
  let L := (Finset.univ : Finset E).erase g
  have hzero : ∀ x ∉ oldLabels g ∪ freshPathLabels (l + 1),
      replacementWeights z t x = 0 := by
    intro x hx
    rcases x with e | i
    · by_cases he : e = g
      · subst e
        simp [z, replacementWeights]
      · exact (hx (by simp [oldLabels, freshPathLabels, he])).elim
    · exact (hx (by simp [freshPathLabels])).elim
  have hrestricted (Q : Finset E → Prop) : massOn G z L Q = massOn G w L Q := by
    exact massOn_update_zero_erase G w g Q
  have hinsert : insert g L = Finset.univ := Finset.insert_erase (Finset.mem_univ g)
  have hmass := massOn_insert G w L g (Finset.notMem_erase g Finset.univ) P
  rw [hinsert, massOn_univ] at hmass
  have hmass' : mass G w P = massOn G w L P + w g *
      massOn G w L (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
    simpa only [hP, and_comm] using hmass
  calc
    mass (replacementNetwork G g l) (replacementWeights z t) (fun F => P (oldPart F)) =
        massOn (replacementNetwork G g l) (replacementWeights z t)
          (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => P (oldPart F)) :=
      (massOn_eq_mass_of_zero_outside _ _ _ _ hzero).symm
    _ = properPathWeight (l + 1) t * massOn G z L P +
        t ^ (l + 1) * massOn G z L
          (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g)) :=
      massOn_replacement G z g t P
    _ = properPathWeight (l + 1) t * massOn G w L P +
        t ^ (l + 1) * massOn G w L
          (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
      rw [hrestricted, hrestricted]
    _ = properPathWeight (l + 1) t * (massOn G w L P + w g *
        massOn G w L (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g))) := by
      rw [hfull]
      ring
    _ = properPathWeight (l + 1) t * mass G w P := by rw [← hmass']

/-- The full path weight is the proper-path mass times the selected effective
path weight. -/
theorem mass_replacement_effectiveWeight {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) (g : E) {l : ℕ} (t : ℝ)
    (P : Finset E → Prop) (hP : ∀ A, P (insert g A) ↔ P A)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    mass (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
        (fun F => P (oldPart F)) =
      properPathWeight (l + 1) t * mass G w P := by
  apply mass_replacement_scale G w g t P hP
  rw [hw, properPathWeight_mul_effectiveWeight hproper]

private theorem strippedWeights_unmarked {E : Type} (w : E → ℝ)
    {e f g : E} (he : e ≠ g) (hf : f ≠ g) :
    strippedWeights w e f g = w g := by
  rw [strippedWeights, Function.update_of_ne hf.symm, Function.update_of_ne he.symm]

private theorem strippedWeights_left {E : Type} (w : E → ℝ) (e f : E) :
    strippedWeights w e f e = 1 := by
  by_cases h : e = f
  · subst f
    simp [strippedWeights]
  · simp [strippedWeights, Function.update_of_ne h]

private theorem strippedWeights_right {E : Type} (w : E → ℝ) (e f : E) :
    strippedWeights w e f f = 1 := by
  simp [strippedWeights]

private theorem update_zero_strippedWeights {E : Type} (w : E → ℝ)
    {e f g : E} (he : e ≠ g) (hf : f ≠ g) :
    Function.update (strippedWeights w e f) g 0 =
      strippedWeights (Function.update w g 0) e f := by
  funext x
  by_cases hxg : x = g
  · subst x
    rw [Function.update_self, strippedWeights_unmarked _ he hf, Function.update_self]
  · by_cases hxe : x = e
    · subst x
      rw [Function.update_of_ne hxg]
      simp only [strippedWeights_left]
    · by_cases hxf : x = f
      · subst x
        rw [Function.update_of_ne hxg]
        simp only [strippedWeights_right]
      · simp only [strippedWeights, Function.update_of_ne hxf,
          Function.update_of_ne hxe, Function.update_of_ne hxg]

private theorem strippedWeights_replacementWeights {E : Type} [Fintype E]
    (w : E → ℝ) (e f : E) {l : ℕ} (t : ℝ) :
    strippedWeights (replacementWeights (l := l) w t) (Sum.inl e) (Sum.inl f) =
      replacementWeights (strippedWeights w e f) t := by
  funext x
  rcases x with g | i
  · by_cases hge : g = e
    · subst g
      simp only [strippedWeights_left, replacementWeights]
    · by_cases hgf : g = f
      · subst g
        simp only [strippedWeights_right, replacementWeights]
      · simp [strippedWeights, replacementWeights, hge, hgf]
  · simp [strippedWeights, replacementWeights]

private theorem sector_mass_replacement {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f g : E} (he : e ≠ g) (hf : f ≠ g)
    {l : ℕ} (t : ℝ) (P : Finset E → Prop) (Q : Finset (E ⊕ Fin (l + 1)) → Prop)
    (hQ : ∀ F, Q F ↔ P (oldPart F)) (hP : ∀ A, P (insert g A) ↔ P A)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    mass (replacementNetwork G g l)
        (strippedWeights (replacementWeights (l := l + 1) (Function.update w g 0) t)
          (Sum.inl e) (Sum.inl f)) Q =
      properPathWeight (l + 1) t * mass G (strippedWeights w e f) P := by
  have hweights : strippedWeights (replacementWeights (l := l + 1) (Function.update w g 0) t)
      (Sum.inl e) (Sum.inl f) =
      replacementWeights (l := l + 1) (Function.update (strippedWeights w e f) g 0) t := by
    rw [strippedWeights_replacementWeights, update_zero_strippedWeights _ he hf]
  rw [hweights]
  have hmass := mass_replacement_effectiveWeight G (strippedWeights w e f) g t P hP
    hproper (by rw [strippedWeights_unmarked _ he hf]; exact hw)
  calc
    mass (replacementNetwork G g l)
        (replacementWeights (l := l + 1) (Function.update (strippedWeights w e f) g 0) t) Q =
      mass (replacementNetwork G g l)
        (replacementWeights (l := l + 1) (Function.update (strippedWeights w e f) g 0) t)
        (fun F => P (oldPart F)) := by
          unfold mass
          congr 1
          ext F
          simp only [hQ]
    _ = _ := hmass

/-- Exact common scaling of sector `A` by one effective path replacement. -/
theorem sectorA_replacement {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f g : E} (he : e ≠ g) (hf : f ≠ g)
    {l : ℕ} (t : ℝ) (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    sectorA (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
      (Sum.inl e) (Sum.inl f) = properPathWeight (l + 1) t * sectorA G w e f := by
  apply sector_mass_replacement G w he hf t (fun A => e ∉ A ∧ f ∉ A)
    (fun F => Sum.inl e ∉ F ∧ Sum.inl f ∉ F) _ _ hproper hw
  · intro F
    simp [oldPart]
  · intro A
    simp [he, hf]

/-- Exact common scaling of sector `B` by one effective path replacement. -/
theorem sectorB_replacement {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f g : E} (he : e ≠ g) (hf : f ≠ g)
    {l : ℕ} (t : ℝ) (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    sectorB (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
      (Sum.inl e) (Sum.inl f) = properPathWeight (l + 1) t * sectorB G w e f := by
  apply sector_mass_replacement G w he hf t (fun A => e ∈ A ∧ f ∉ A)
    (fun F => Sum.inl e ∈ F ∧ Sum.inl f ∉ F) _ _ hproper hw
  · intro F
    simp [oldPart]
  · intro A
    simp [he, hf]

/-- Exact common scaling of sector `C` by one effective path replacement. -/
theorem sectorC_replacement {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f g : E} (he : e ≠ g) (hf : f ≠ g)
    {l : ℕ} (t : ℝ) (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    sectorC (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
      (Sum.inl e) (Sum.inl f) = properPathWeight (l + 1) t * sectorC G w e f := by
  apply sector_mass_replacement G w he hf t (fun A => e ∉ A ∧ f ∈ A)
    (fun F => Sum.inl e ∉ F ∧ Sum.inl f ∈ F) _ _ hproper hw
  · intro F
    simp [oldPart]
  · intro A
    simp [he, hf]

/-- Exact common scaling of sector `D` by one effective path replacement. -/
theorem sectorD_replacement {V : Type} {E : Type} [Fintype E]
    (G : Network V E) (w : E → ℝ) {e f g : E} (he : e ≠ g) (hf : f ≠ g)
    {l : ℕ} (t : ℝ) (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : w g = effectiveWeight (l + 1) t) :
    sectorD (replacementNetwork G g l) (replacementWeights (l := l + 1) (Function.update w g 0) t)
      (Sum.inl e) (Sum.inl f) = properPathWeight (l + 1) t * sectorD G w e f := by
  apply sector_mass_replacement G w he hf t (fun A => e ∈ A ∧ f ∈ A)
    (fun F => Sum.inl e ∈ F ∧ Sum.inl f ∈ F) _ _ hproper hw
  · intro F
    simp [oldPart]
  · intro A
    simp [he, hf]


/-- A finite weighted graph with two distinguished labels. -/
structure MarkedNetwork where
  Vertex : Type
  Label : Type
  network : Network Vertex Label
  weights : Label → ℝ
  left : Label
  right : Label
  [fintypeLabels : Fintype Label]

attribute [instance] MarkedNetwork.fintypeLabels

/-- An exact common scaling of all four sector masses, together with a label
injection which preserves the two marks. -/
structure SectorScaling (C D : MarkedNetwork) where
  label : C.Label → D.Label
  label_injective : Function.Injective label
  map_left : label C.left = D.left
  map_right : label C.right = D.right
  factor : ℝ
  sectorA_eq : sectorA D.network D.weights D.left D.right =
    factor * sectorA C.network C.weights C.left C.right
  sectorB_eq : sectorB D.network D.weights D.left D.right =
    factor * sectorB C.network C.weights C.left C.right
  sectorC_eq : sectorC D.network D.weights D.left D.right =
    factor * sectorC C.network C.weights C.left C.right
  sectorD_eq : sectorD D.network D.weights D.left D.right =
    factor * sectorD C.network C.weights C.left C.right

theorem factor_trans {a b c r s : ℝ} (hr : a = r * b) (hs : b = s * c) :
    a = (r * s) * c := by
  calc
    a = r * b := hr
    _ = r * (s * c) := congrArg (r * ·) hs
    _ = (r * s) * c := by ring

namespace SectorScaling

/-- The trivial scaling step. -/
def refl (C : MarkedNetwork) : SectorScaling C C where
  label := id
  label_injective := Function.injective_id
  map_left := rfl
  map_right := rfl
  factor := 1
  sectorA_eq := by simp
  sectorB_eq := by simp
  sectorC_eq := by simp
  sectorD_eq := by simp

/-- Compose common scalings.  The factors multiply and the label witnesses
compose, so distinct old labels remain distinct at every later stage. -/
def trans {C D K : MarkedNetwork} (s : SectorScaling C D)
    (r : SectorScaling D K) : SectorScaling C K where
  label := r.label ∘ s.label
  label_injective := r.label_injective.comp s.label_injective
  map_left := by
    dsimp
    rw [s.map_left, r.map_left]
  map_right := by
    dsimp
    rw [s.map_right, r.map_right]
  factor := r.factor * s.factor
  sectorA_eq := factor_trans r.sectorA_eq s.sectorA_eq
  sectorB_eq := factor_trans r.sectorB_eq s.sectorB_eq
  sectorC_eq := factor_trans r.sectorC_eq s.sectorC_eq
  sectorD_eq := factor_trans r.sectorD_eq s.sectorD_eq

end SectorScaling

/-- The marked configuration resulting from one path replacement. -/
def replacementMarked (C : MarkedNetwork) (g : C.Label) (l : ℕ) (t : ℝ) :
    MarkedNetwork where
  Vertex := C.Vertex ⊕ Fin l
  Label := C.Label ⊕ Fin (l + 1)
  network := replacementNetwork C.network g l
  weights := replacementWeights (l := l + 1) (Function.update C.weights g 0) t
  left := Sum.inl C.left
  right := Sum.inl C.right
  fintypeLabels := inferInstance

/-- One exact effective-path replacement, packaged with the injected marks and
all old labels. -/
def pathReplacement (C : MarkedNetwork) {g : C.Label}
    (he : C.left ≠ g) (hf : C.right ≠ g) {l : ℕ} (t : ℝ)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : C.weights g = effectiveWeight (l + 1) t) :
    SectorScaling C (replacementMarked C g l t) where
  label := Sum.inl
  label_injective := Sum.inl_injective
  map_left := rfl
  map_right := rfl
  factor := properPathWeight (l + 1) t
  sectorA_eq := sectorA_replacement C.network C.weights he hf t hproper hw
  sectorB_eq := sectorB_replacement C.network C.weights he hf t hproper hw
  sectorC_eq := sectorC_replacement C.network C.weights he hf t hproper hw
  sectorD_eq := sectorD_replacement C.network C.weights he hf t hproper hw

namespace SectorScaling

/-- Induction step: after an arbitrary finite scaling `s`, replace the image
of an original unmarked label `g`.  The new label witness is
`a ↦ Sum.inl (s.label a)` and the new factor is the old factor times the
proper-path mass. -/
def extend {C D : MarkedNetwork} (s : SectorScaling C D) (g : C.Label)
    (he : C.left ≠ g) (hf : C.right ≠ g) {l : ℕ} (t : ℝ)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : D.weights (s.label g) = effectiveWeight (l + 1) t) :
    SectorScaling C (replacementMarked D (s.label g) l t) := by
  have he' : D.left ≠ s.label g := by
    rw [← s.map_left]
    exact s.label_injective.ne he
  have hf' : D.right ≠ s.label g := by
    rw [← s.map_right]
    exact s.label_injective.ne hf
  exact s.trans (pathReplacement D he' hf' t hproper hw)

@[simp] theorem extend_factor {C D : MarkedNetwork} (s : SectorScaling C D)
    (g : C.Label) (he : C.left ≠ g) (hf : C.right ≠ g) {l : ℕ} (t : ℝ)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : D.weights (s.label g) = effectiveWeight (l + 1) t) :
    (s.extend g he hf t hproper hw).factor = properPathWeight (l + 1) t * s.factor := rfl

@[simp] theorem extend_label {C D : MarkedNetwork} (s : SectorScaling C D)
    (g : C.Label) (he : C.left ≠ g) (hf : C.right ≠ g) {l : ℕ} (t : ℝ)
    (hproper : properPathWeight (l + 1) t ≠ 0)
    (hw : D.weights (s.label g) = effectiveWeight (l + 1) t) (a : C.Label) :
    (s.extend g he hf t hproper hw).label a = Sum.inl (s.label a) := rfl

end SectorScaling

/-- A finite sequence of effective-path replacements of pairwise distinct,
unmarked labels from the original configuration.  The labels are listed in
reverse order of replacement.  The `SectorScaling` index records the composite
injection of every original label, including untouched labels, and the common
sector factor. -/
inductive PathChain (C : MarkedNetwork) (t : ℝ) :
    List C.Label → (D : MarkedNetwork) → SectorScaling C D → Type 2 where
  | nil : PathChain C t [] C (SectorScaling.refl C)
  | snoc {gs : List C.Label} {D : MarkedNetwork} {scaling : SectorScaling C D}
      (previous : PathChain C t gs D scaling) (g : C.Label) {l : ℕ}
      (hg : g ∉ gs) (he : C.left ≠ g) (hf : C.right ≠ g)
      (hproper : properPathWeight (l + 1) t ≠ 0)
      (hweight : D.weights (scaling.label g) = effectiveWeight (l + 1) t) :
      PathChain C t (g :: gs) (replacementMarked D (scaling.label g) l t)
        (scaling.extend g he hf t hproper hweight)

namespace PathChain

/-- The accumulated label injection, common factor, and four sector formulas. -/
def toScaling {C : MarkedNetwork} {t : ℝ} {gs : List C.Label} {D : MarkedNetwork}
    {scaling : SectorScaling C D} (_chain : PathChain C t gs D scaling) :
    SectorScaling C D := scaling

/-- The product of all proper-path masses in a chain. -/
def normalizer {C : MarkedNetwork} {t : ℝ} {gs : List C.Label} {D : MarkedNetwork}
    {scaling : SectorScaling C D} : PathChain C t gs D scaling → ℝ
  | .nil => 1
  | .snoc (l := l) previous _ _ _ _ _ _ =>
      properPathWeight (l + 1) t * normalizer previous

@[simp] theorem toScaling_factor {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) : chain.toScaling.factor = chain.normalizer := by
  induction chain with
  | nil => rfl
  | snoc previous g hg he hf hproper hweight ih =>
      exact congrArg (properPathWeight _ t * ·) ih

/-- The composite map witnesses every original label, including all labels
left unreplaced. -/
theorem label_injective {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (_chain : PathChain C t gs D scaling) : Function.Injective scaling.label :=
  scaling.label_injective

/-- The composite label map sends the original first mark to the final first mark. -/
theorem map_left {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (_chain : PathChain C t gs D scaling) : scaling.label C.left = D.left :=
  scaling.map_left

/-- The composite label map sends the original second mark to the final second mark. -/
theorem map_right {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (_chain : PathChain C t gs D scaling) : scaling.label C.right = D.right :=
  scaling.map_right

/-- The selected original labels are pairwise distinct by construction. -/
theorem nodup {C : MarkedNetwork} {t : ℝ} {gs : List C.Label} {D : MarkedNetwork}
    {scaling : SectorScaling C D} (chain : PathChain C t gs D scaling) :
    List.Nodup gs := by
  induction chain with
  | nil => exact List.nodup_nil
  | snoc previous g hg _ _ _ _ ih => exact List.nodup_cons.mpr ⟨hg, ih⟩

/-- No selected original label is the first mark. -/
theorem left_ne_of_mem {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) {g : C.Label} (hg : g ∈ gs) :
    C.left ≠ g := by
  induction chain with
  | nil => simp at hg
  | snoc previous a ha he hf hproper hweight ih =>
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact he
      · exact ih hg

/-- No selected original label is the second mark. -/
theorem right_ne_of_mem {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) {g : C.Label} (hg : g ∈ gs) :
    C.right ≠ g := by
  induction chain with
  | nil => simp at hg
  | snoc previous a ha he hf hproper hweight ih =>
      rw [List.mem_cons] at hg
      rcases hg with rfl | hg
      · exact hf
      · exact ih hg

/-- Simultaneous finite replacement: sector `A` is scaled by the product of
all proper-path masses. -/
theorem sectorA_scaled {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) :
    sectorA D.network D.weights D.left D.right =
      chain.normalizer * sectorA C.network C.weights C.left C.right := by
  rw [← toScaling_factor]
  exact chain.toScaling.sectorA_eq

/-- Simultaneous finite replacement: sector `B` is scaled by the same product. -/
theorem sectorB_scaled {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) :
    sectorB D.network D.weights D.left D.right =
      chain.normalizer * sectorB C.network C.weights C.left C.right := by
  rw [← toScaling_factor]
  exact chain.toScaling.sectorB_eq

/-- Simultaneous finite replacement: sector `C` is scaled by the same product. -/
theorem sectorC_scaled {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) :
    sectorC D.network D.weights D.left D.right =
      chain.normalizer * sectorC C.network C.weights C.left C.right := by
  rw [← toScaling_factor]
  exact chain.toScaling.sectorC_eq

/-- Simultaneous finite replacement: sector `D` is scaled by the same product. -/
theorem sectorD_scaled {C : MarkedNetwork} {t : ℝ} {gs : List C.Label}
    {D : MarkedNetwork} {scaling : SectorScaling C D}
    (chain : PathChain C t gs D scaling) :
    sectorD D.network D.weights D.left D.right =
      chain.normalizer * sectorD C.network C.weights C.left C.right := by
  rw [← toScaling_factor]
  exact chain.toScaling.sectorD_eq

end PathChain

/-- The selected effective path weight agrees with the one used by
`PathLength.tendsto_effectiveWeight`. -/
theorem effectiveWeight_eq_pathLength {l : ℕ} {t : ℝ} (ht : 1 + t ≠ 0) :
    effectiveWeight l t = PathLength.effectiveWeight (PathLength.p t ^ l) := by
  rw [effectiveWeight_eq_p_ratio ht]
  rfl

end LargeFugacity.PathIterate

end
