module

public import LargeFugacity.LayerTransfer
public import LargeFugacity.LayerLocalCounts
public import LargeFugacity.CovarianceBridge
public import LargeFugacity.ThresholdSectors
public import LargeFugacity.SharpGeometry
public import ForestCorrelations.Forest.MassInsertion
public import ForestCorrelations.Terminal.GlueForest
import Mathlib.Tactic

/-!
# Iteration of the two-state recurrence in `ex:layers`

The four entries are the graph sums from `LayerTransfer`.  A state records
connectivity of the current boundary pair.  The two marked labels are kept
out of the ordinary iteration and restored by the final bilinear formula.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LargeFugacity.LayerTransferIteration

open ForestCorrelations
open LargeFugacity.LayerTransfer
open scoped Classical BigOperators

/-- The transfer matrix before replacing its entries by polynomials. -/
def transitionMatrix (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![separatedToSeparated t, separatedToConnected t;
      connectedToSeparated t, connectedToConnected t]

/-- The initial row vector. -/
def initialVector (x : ℝ) : Fin 2 → ℝ := ![1, x]

/-- The final column vector. -/
def finalVector (y : ℝ) : Fin 2 → ℝ := ![1 + y, 1]

/-- Labels of the old layers, embedded in a stack with one further layer.
The old last marker need not be an endpoint-preserving embedding: it is
removed before this map is used. -/
def oldLabel (k : ℕ) : LayerEdge k → LayerEdge (k + 1)
  | Sum.inl (i, e) => Sum.inl (i.castSucc, e)
  | Sum.inr j => Sum.inr j

/-- The four labels belonging to the newly added layer. -/
def newLabel (k : ℕ) (e : Fin 4) : LayerEdge (k + 1) :=
  Sum.inl (Fin.last k, e)

/-- Vertices of the old stack, embedded in the enlarged stack. -/
def oldVertex (k : ℕ) (x : LayerVertex k) : LayerVertex (k + 1) :=
  (x.1.castSucc, x.2)

/-- The four attachment vertices of the separated local layer. -/
def localVertex (k : ℕ) : Fin 4 → LayerVertex (k + 1) :=
  ![oldVertex k (Fin.last k, 0), oldVertex k (Fin.last k, 1),
    (Fin.last (k + 1), 0), (Fin.last (k + 1), 1)]

/-- The new boundary vertices. -/
def newVertex (k : ℕ) (j : Fin 2) : LayerVertex (k + 1) :=
  (Fin.last (k + 1), j)

/-- The labels of the old stack apart from its final marked label. -/
def oldCoreLabels (k : ℕ) : Finset (LayerEdge k) :=
  Finset.univ.erase (lastMark k)

/-- The old part of a forest in the enlarged graph. -/
def oldPart (k : ℕ) (F : Finset (LayerEdge (k + 1))) : Finset (LayerEdge k) :=
  (oldCoreLabels k).filter (fun e => oldLabel k e ∈ F)

/-- The part of a forest in the newly added layer. -/
def newPart (k : ℕ) (F : Finset (LayerEdge (k + 1))) : Finset (Fin 4) :=
  Finset.univ.filter (fun e => newLabel k e ∈ F)

lemma oldLabel_injective (k : ℕ) : Function.Injective (oldLabel k) := by
  rintro (⟨i, e⟩ | j) (⟨i', e'⟩ | j') h <;>
    simp_all [oldLabel, Prod.ext_iff]

lemma newLabel_injective (k : ℕ) : Function.Injective (newLabel k) := by
  intro e f h
  exact (Prod.mk.inj (Sum.inl.inj h)).2

lemma oldVertex_injective (k : ℕ) : Function.Injective (oldVertex k) := by
  intro x y h
  simp only [oldVertex, Prod.mk.injEq] at h
  exact Prod.ext (Fin.castSucc_injective _ h.1) h.2

lemma localVertex_injective (k : ℕ) : Function.Injective (localVertex k) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [localVertex, oldVertex, Fin.ext_iff]

lemma oldLabel_mem_image_iff {k : ℕ} {A : Finset (LayerEdge k)} {e : LayerEdge k} :
    oldLabel k e ∈ A.image (oldLabel k) ↔ e ∈ A := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => (oldLabel_injective k h) ▸ ha, fun h => ⟨e, h, rfl⟩⟩

lemma newLabel_mem_image_iff {k : ℕ} {Q : Finset (Fin 4)} {e : Fin 4} :
    newLabel k e ∈ Q.image (newLabel k) ↔ e ∈ Q := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨a, ha, h⟩ => (newLabel_injective k h) ▸ ha, fun h => ⟨e, h, rfl⟩⟩

lemma oldLabel_src {k : ℕ} {e : LayerEdge k} (he : e ≠ lastMark k) :
    (layeredNetwork (k + 1)).src (oldLabel k e) = oldVertex k ((layeredNetwork k).src e) := by
  rcases e with ⟨i, e⟩ | j
  · rfl
  · fin_cases j <;> simp_all [oldLabel, oldVertex, layeredNetwork, lastMark]

lemma oldLabel_dst {k : ℕ} {e : LayerEdge k} (he : e ≠ lastMark k) :
    (layeredNetwork (k + 1)).dst (oldLabel k e) = oldVertex k ((layeredNetwork k).dst e) := by
  rcases e with ⟨i, e⟩ | j
  · rfl
  · fin_cases j <;> simp_all [oldLabel, oldVertex, layeredNetwork, lastMark]

lemma newLabel_src (k : ℕ) (e : Fin 4) :
    (layeredNetwork (k + 1)).src (newLabel k e) = localVertex k (separatedLayer.src e) := by
  fin_cases e <;> rfl

lemma newLabel_dst (k : ℕ) (e : Fin 4) :
    (layeredNetwork (k + 1)).dst (newLabel k e) = localVertex k (separatedLayer.dst e) := by
  fin_cases e <;> rfl

/-- Connectivity transports along a label embedding when all its selected
links have the prescribed endpoints. -/
lemma conn_image_iff {V W E F : Type*} [DecidableEq E] [DecidableEq F]
    {G : Network V E} {H : Network W F}
    {f : E → F} {g : V → W} (hg : Function.Injective g)
    (A : Finset E) (hends : ∀ e ∈ A, H.src (f e) = g (G.src e) ∧ H.dst (f e) = g (G.dst e))
    (x y : V) : Conn H (A.image f) (g x) (g y) ↔ Conn G A x y := by
  constructor
  · intro h
    rw [Conn, ← Relation.EqvGen.reflTransGen_symmGen] at h
    have aux : ∀ {a b : W}, Relation.ReflTransGen
        (Relation.SymmGen (fun x y => ∃ e ∈ A.image f, Link H e x y)) a b →
        ∀ u : V, g u = a → ∃ v : V, g v = b ∧ Conn G A u v := by
      intro a b h
      induction h with
      | refl =>
          intro u hu
          exact ⟨u, hu, conn_refl G A u⟩
      | tail hxy hyz ih =>
          intro u hu
          obtain ⟨v, hv, huv⟩ := ih u hu
          have one : ∀ {a b : W} {e : E}, e ∈ A → Link H (f e) a b →
              ∀ {u : V}, g u = a → ∃ v : V, g v = b ∧ Conn G A u v := by
            intro a b e he hlink u hu
            obtain ⟨hs, hd⟩ := hends e he
            rcases hlink with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
            · have hu' : u = G.src e := hg (hu.trans (h₁.symm.trans hs))
              exact ⟨G.dst e, hd.symm.trans h₂, hu' ▸ Relation.EqvGen.rel _ _
                ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩⟩
            · have hu' : u = G.dst e := hg (hu.trans (h₂.symm.trans hd))
              exact ⟨G.src e, hs.symm.trans h₁, hu' ▸ Relation.EqvGen.rel _ _
                ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
          rcases hyz with hlink | hlink
          · obtain ⟨e', he', hlink⟩ := hlink
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
            obtain ⟨w, hw, hvw⟩ := one he hlink hv
            exact ⟨w, hw, conn_trans G huv hvw⟩
          · obtain ⟨e', he', hlink⟩ := hlink
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
            have hlink' : Link H (f e) _ _ := hlink.elim Or.inr Or.inl
            obtain ⟨w, hw, hvw⟩ := one he hlink' hv
            exact ⟨w, hw, conn_trans G huv hvw⟩
    obtain ⟨v, hv, hc⟩ := aux h x rfl
    have : v = y := hg (hv.trans rfl)
    rwa [this] at hc
  · intro h
    induction h with
    | rel a b h =>
        obtain ⟨e, he, hlink⟩ := h
        obtain ⟨hs, hd⟩ := hends e he
        apply Relation.EqvGen.rel
        refine ⟨f e, Finset.mem_image_of_mem f he, ?_⟩
        rcases hlink with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact Or.inl ⟨by rw [hs, h₁], by rw [hd, h₂]⟩
        · exact Or.inr ⟨by rw [hs, h₁], by rw [hd, h₂]⟩
    | refl a => exact conn_refl H _ _
    | symm _ _ _ ih => exact conn_symm H ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans H ih₁ ih₂

/-- Forests transport along an embedding with the endpoint hypotheses of
`conn_image_iff`. -/
lemma isForest_image_iff {V W E F : Type*} [DecidableEq E] [DecidableEq F]
    {G : Network V E} {H : Network W F}
    {f : E → F} (hf : Function.Injective f) {g : V → W} (hg : Function.Injective g)
    (A : Finset E) (hends : ∀ e ∈ A, H.src (f e) = g (G.src e) ∧ H.dst (f e) = g (G.dst e)) :
    IsForest H (A.image f) ↔ IsForest G A := by
  have hE : (fun a b : E => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq E) := Subsingleton.elim _ _
  have hF : (fun a b : F => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq F) := Subsingleton.elim _ _
  cases hE
  cases hF
  constructor
  · intro h e he hc
    apply h (f e) (Finset.mem_image_of_mem f he)
    have hends' : ∀ f' ∈ A.erase e, H.src (f f') = g (G.src f') ∧
        H.dst (f f') = g (G.dst f') := fun f' hf' =>
      hends f' (Finset.mem_of_mem_erase hf')
    have hc' := (conn_image_iff hg (A.erase e) hends' (G.src e) (G.dst e)).2 hc
    rw [Finset.image_erase hf, ← (hends e he).1, ← (hends e he).2] at hc'
    exact hc'
  · intro h e he hc
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    apply h e' he'
    have hends' : ∀ f' ∈ A.erase e', H.src (f f') = g (G.src f') ∧
        H.dst (f f') = g (G.dst f') := fun f' hf' =>
      hends f' (Finset.mem_of_mem_erase hf')
    apply (conn_image_iff hg (A.erase e') hends' (G.src e') (G.dst e')).1
    rw [Finset.image_erase hf, ← (hends e' he').1, ← (hends e' he').2]
    exact hc

lemma conn_old_image_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) (x y : LayerVertex k) :
    Conn (layeredNetwork (k + 1)) (A.image (oldLabel k))
      (oldVertex k x) (oldVertex k y) ↔ Conn (layeredNetwork k) A x y := by
  apply conn_image_iff (f := oldLabel k) (oldVertex_injective k)
  intro e he
  have hne : e ≠ lastMark k := by
    intro h
    have := hA he
    simp [oldCoreLabels, h] at this
  exact ⟨oldLabel_src hne, oldLabel_dst hne⟩

lemma isForest_old_image_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) :
    IsForest (layeredNetwork (k + 1)) (A.image (oldLabel k)) ↔
      IsForest (layeredNetwork k) A := by
  apply isForest_image_iff (f := oldLabel k) (oldLabel_injective k) (oldVertex_injective k)
  intro e he
  have hne : e ≠ lastMark k := by
    intro h
    have := hA he
    simp [oldCoreLabels, h] at this
  exact ⟨oldLabel_src hne, oldLabel_dst hne⟩

lemma conn_new_image_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (Q : Finset (Fin 4)) (x y : Fin 4) :
    Conn (layeredNetwork (k + 1)) (Q.image (newLabel k))
      (localVertex k x) (localVertex k y) ↔ Conn separatedLayer Q x y := by
  apply conn_image_iff (f := newLabel k) (localVertex_injective k)
  intro e _
  exact ⟨newLabel_src k e, newLabel_dst k e⟩

lemma isForest_new_image_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (Q : Finset (Fin 4)) :
    IsForest (layeredNetwork (k + 1)) (Q.image (newLabel k)) ↔
      IsForest separatedLayer Q := by
  apply isForest_image_iff (f := newLabel k) (newLabel_injective k) (localVertex_injective k)
  intro e _
  exact ⟨newLabel_src k e, newLabel_dst k e⟩

/-- The two old attachment vertices in the enlarged network. -/
def oldBoundary (k : ℕ) (j : Fin 2) : LayerVertex (k + 1) :=
  oldVertex k (Fin.last k, j)

lemma oldBoundary_ne (k : ℕ) : oldBoundary k 0 ≠ oldBoundary k 1 := by
  simp [oldBoundary, oldVertex]

lemma localVertex_zero (k : ℕ) : localVertex k 0 = oldBoundary k 0 := rfl
lemma localVertex_one (k : ℕ) : localVertex k 1 = oldBoundary k 1 := rfl
lemma localVertex_two (k : ℕ) : localVertex k 2 = newVertex k 0 := rfl
lemma localVertex_three (k : ℕ) : localVertex k 3 = newVertex k 1 := rfl

lemma classical_decidableEq_layerEdge (k : ℕ) :
    (fun a b : LayerEdge k => instDecidableEqSum a b) =
      (fun a b : LayerEdge k => Classical.propDecidable (a = b)) :=
  Subsingleton.elim _ _

lemma disjoint_old_new_images (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (A : Finset (LayerEdge k)) (Q : Finset (Fin 4)) :
    Disjoint (A.image (oldLabel k)) (Q.image (newLabel k)) := by
  rw [Finset.disjoint_left]
  intro e heO heN
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp heO
  obtain ⟨q, _, h⟩ := Finset.mem_image.mp heN
  rcases a with a | a
  · have hp : (Fin.last k, q) = (a.1.castSucc, a.2) := Sum.inl.inj h
    have hv := congrArg (fun z => z.1.val) hp
    simp at hv
    have := a.1.isLt
    omega
  · simp [oldLabel, newLabel] at h

lemma sharedEndpoints_old_new (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4)) :
    Glue.SharedEndpointsIn (layeredNetwork (k + 1))
      {oldBoundary k 0, oldBoundary k 1} (A.image (oldLabel k)) (Q.image (newLabel k)) := by
  intro e he f hf x hex hfx
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hf
  have hne : e' ≠ lastMark k := by
    intro h
    have hmem := hA he'
    simp [oldCoreLabels, h] at hmem
  rw [Glue.Endpoint, oldLabel_src hne, oldLabel_dst hne] at hex
  rw [Glue.Endpoint, newLabel_src, newLabel_dst] at hfx
  fin_cases q <;> norm_num [separatedLayer, localVertex] at hfx
  all_goals rcases hex with hex | hex <;> rcases hfx with hfx | hfx
  all_goals try { rw [← hfx]; simp [oldBoundary] }
  all_goals rw [← hfx] at hex
  all_goals have hv := congrArg (fun z : LayerVertex (k + 1) => z.1.val) hex
  all_goals norm_num [oldVertex, localVertex] at hv
  all_goals have hle := Fin.is_le ((layeredNetwork k).src e').1
  all_goals try have hle := Fin.is_le ((layeredNetwork k).dst e').1
  all_goals omega

lemma old_disconnectedTrace (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (A : Finset (LayerEdge k)) (hA : A ⊆ oldCoreLabels k)
    (hsep : ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)) :
    Glue.DisconnectedTrace (layeredNetwork (k + 1))
      {oldBoundary k 0, oldBoundary k 1} (A.image (oldLabel k)) := by
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩
  · change Conn _ _ (oldVertex k (Fin.last k, 0)) (oldVertex k (Fin.last k, 1)) ↔ _
    rw [conn_old_image_iff k A hA]
    exact ⟨fun h => (hsep h).elim, fun h => (oldBoundary_ne k h).elim⟩
  · change Conn _ _ (oldVertex k (Fin.last k, 1)) (oldVertex k (Fin.last k, 0)) ↔ _
    rw [conn_old_image_iff k A hA]
    exact ⟨fun h => (hsep (conn_symm _ h)).elim,
      fun h => (oldBoundary_ne k h.symm).elim⟩
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩

lemma new_disconnectedTrace (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))] (Q : Finset (Fin 4))
    (hsep : ¬ Conn separatedLayer Q 0 1) :
    Glue.DisconnectedTrace (layeredNetwork (k + 1))
      {oldBoundary k 0, oldBoundary k 1} (Q.image (newLabel k)) := by
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩
  · change Conn _ _ (localVertex k 0) (localVertex k 1) ↔ _
    rw [conn_new_image_iff]
    exact ⟨fun h => (hsep h).elim, fun h => (oldBoundary_ne k h).elim⟩
  · change Conn _ _ (localVertex k 1) (localVertex k 0) ↔ _
    rw [conn_new_image_iff]
    exact ⟨fun h => (hsep (conn_symm _ h)).elim,
      fun h => (oldBoundary_ne k h.symm).elim⟩
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩

lemma isForest_union_old_new_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))]
    (A : Finset (LayerEdge k)) (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4)) :
    IsForest (layeredNetwork (k + 1))
      (A.image (oldLabel k) ∪ Q.image (newLabel k)) ↔
      IsForest (layeredNetwork k) A ∧ IsForest separatedLayer Q ∧
        (Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1) →
          ¬ Conn separatedLayer Q 0 1) := by
  cases Subsingleton.elim d (Classical.decEq (LayerEdge (k + 1)))
  let _ : DecidableEq (LayerEdge (k + 1)) := Classical.decEq _
  have hd := disjoint_old_new_images k A Q
  have hs := sharedEndpoints_old_new k A hA Q
  have holdMap : IsForest (layeredNetwork k) A →
      IsForest (layeredNetwork (k + 1)) (A.image (oldLabel k)) :=
    fun h => (isForest_old_image_iff k A hA).2 h
  have hnewMap : IsForest separatedLayer Q →
      IsForest (layeredNetwork (k + 1)) (Q.image (newLabel k)) :=
    fun h => (isForest_new_image_iff k Q).2 h
  constructor
  · intro h
    have hold : IsForest (layeredNetwork k) A := by
      apply (isForest_old_image_iff k A hA).1
      intro e he hc
      exact h e (Finset.mem_union_left _ he) (conn_mono _ (fun f hf =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1,
          Finset.mem_union_left _ (Finset.mem_erase.mp hf).2⟩) hc)
    have hnew : IsForest separatedLayer Q := by
      apply (isForest_new_image_iff k Q).1
      intro e he hc
      exact h e (Finset.mem_union_right _ he) (conn_mono _ (fun f hf =>
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hf).1,
          Finset.mem_union_right _ (Finset.mem_erase.mp hf).2⟩) hc)
    refine ⟨hold, hnew, fun hc hl => ?_⟩
    have hcOld := (conn_old_image_iff (d := Classical.decEq _) k A hA _ _).2 hc
    have hcNew := (conn_new_image_iff (d := Classical.decEq _) k Q 0 1).2 hl
    have hn := Glue.not_isForest_union_of_conn_of_ne (layeredNetwork (k + 1))
      (disjoint_old_new_images (d := Classical.decEq _) k A Q)
      (oldBoundary_ne k) hcOld hcNew
    apply hn
    convert h using 2
  · rintro ⟨hold, hnew, hc⟩
    by_cases hOld : Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
    · have h := Glue.isForest_union_of_disconnectedTrace_right _
        (sharedEndpoints_old_new (d := Classical.decEq _) k A hA Q)
        (disjoint_old_new_images (d := Classical.decEq _) k A Q)
        (holdMap hold) (hnewMap hnew)
        (new_disconnectedTrace (d := Classical.decEq _) k Q (hc hOld))
      convert h using 2
    · by_cases hLoc : Conn separatedLayer Q 0 1
      · have hs' := sharedEndpoints_old_new (d := Classical.decEq _) k A hA Q
        have hs'' : Glue.SharedEndpointsIn (layeredNetwork (k + 1))
            {oldBoundary k 0, oldBoundary k 1} (Q.image (newLabel k))
            (A.image (oldLabel k)) := fun f hf e he x hx hy => hs' e he f hf x hy hx
        have h := Glue.isForest_union_of_disconnectedTrace_right _ hs''
          (disjoint_old_new_images (d := Classical.decEq _) k A Q).symm
          (hnewMap hnew) (holdMap hold)
          (old_disconnectedTrace (d := Classical.decEq _) k A hA hOld)
        rw [Finset.union_comm] at h
        convert h using 2
      · have h := Glue.isForest_union_of_disconnectedTrace_right _
          (sharedEndpoints_old_new (d := Classical.decEq _) k A hA Q)
          (disjoint_old_new_images (d := Classical.decEq _) k A Q)
          (holdMap hold) (hnewMap hnew)
          (new_disconnectedTrace (d := Classical.decEq _) k Q hLoc)
        convert h using 2

/-- Decidable comparison of local forests before and after identification of
old attachment vertices. -/
lemma local_connected_forest_iff (Q : Finset (Fin 4)) :
    (IsForest connectedLayer Q ↔ IsForest separatedLayer Q ∧
      ¬ Conn separatedLayer Q 0 1) := by
  rw [← finiteForest_iff, ← finiteForest_iff,
    ← reachable_selectedGraph_iff separatedLayer Q 0 1]
  revert Q
  decide

/-- Local connectivity at the new boundary after contracting the old pair. -/
lemma local_new_connected_iff (Q : Finset (Fin 4)) :
    (Conn connectedLayer Q 1 2 ↔ Conn separatedLayer Q 2 3 ∨
      (Conn separatedLayer Q 2 0 ∧ Conn separatedLayer Q 0 3) ∨
      (Conn separatedLayer Q 2 0 ∧ Conn separatedLayer Q 1 3) ∨
      (Conn separatedLayer Q 2 1 ∧ Conn separatedLayer Q 0 3) ∨
      (Conn separatedLayer Q 2 1 ∧ Conn separatedLayer Q 1 3)) := by
  simp only [← reachable_selectedGraph_iff]
  revert Q
  decide

/-- The complete labelled extension criterion for either old connectivity
state.  Cycle checking uses the old pair status, not merely connectivity of
the old graph as a whole. -/
theorem layer_extension_iff (k : ℕ) (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4)) (oldConnected : Prop)
    (hstate : oldConnected ↔ Conn (layeredNetwork k) A
      (Fin.last k, 0) (Fin.last k, 1)) :
    IsForest (layeredNetwork (k + 1))
      (A.image (oldLabel k) ∪ Q.image (newLabel k)) ↔
      IsForest (layeredNetwork k) A ∧
        (if oldConnected then IsForest connectedLayer Q else IsForest separatedLayer Q) := by
  rw [isForest_union_old_new_iff k A hA Q]
  by_cases hc : oldConnected
  · have hconn := hstate.mp hc
    simp only [hc, ite_true, hconn, true_implies]
    exact and_congr_right fun _ => (local_connected_forest_iff Q).symm
  · have hsep : ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1) :=
      fun h => hc (hstate.mpr h)
    simp [hc, hsep]

lemma oldVertex_ne_newVertex (k : ℕ) (x : LayerVertex k) (j : Fin 2) :
    oldVertex k x ≠ newVertex k j := by
  intro h
  have hv := congrArg (fun z : LayerVertex (k + 1) => z.1.val) h
  have hl := Fin.is_le x.1
  norm_num [oldVertex, newVertex] at hv
  omega

lemma conn_old_eq_or_both_old (k : ℕ) [_d : DecidableEq (LayerEdge (k + 1))]
    (A : Finset (LayerEdge k)) (hA : A ⊆ oldCoreLabels k) {x y : LayerVertex (k + 1)}
    (h : Conn (layeredNetwork (k + 1)) (A.image (oldLabel k)) x y) :
    x = y ∨ (∃ u, x = oldVertex k u) ∧ ∃ v, y = oldVertex k v := by
  induction h with
  | rel a b h =>
      obtain ⟨e, he, hab⟩ := h
      obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      have hne : e' ≠ lastMark k := by
        intro hn
        have hm := hA he'
        simp [oldCoreLabels, hn] at hm
      rw [Link, oldLabel_src hne, oldLabel_dst hne] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact Or.inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  | refl a => exact Or.inl rfl
  | symm _ _ _ ih =>
      exact ih.elim (fun h => Or.inl h.symm)
        (fun ⟨hx, hy⟩ => Or.inr ⟨hy, hx⟩)
  | trans _ _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with h₁ | ⟨hx, hy⟩
      · exact h₁ ▸ ih₂
      · rcases ih₂ with h₂ | ⟨hz, hw⟩
        · exact Or.inr ⟨hx, h₂ ▸ hy⟩
        · exact Or.inr ⟨hx, hw⟩


/-- Index of one of the four gluing terminals by a local-layer vertex. -/
def terminalIndex (k : ℕ)
    (x : {x : LayerVertex (k + 1) //
      x ∈ ({oldBoundary k 0, oldBoundary k 1, newVertex k 0, newVertex k 1} : Finset _)}) : Fin 4 :=
  if x.1 = oldBoundary k 0 then 0 else if x.1 = oldBoundary k 1 then 1 else
    if x.1 = newVertex k 0 then 2 else 3

lemma localVertex_terminalIndex (k : ℕ)
    (x : {x : LayerVertex (k + 1) //
      x ∈ ({oldBoundary k 0, oldBoundary k 1, newVertex k 0, newVertex k 1} : Finset _)}) :
    localVertex k (terminalIndex k x) = x.1 := by
  have h0 : newVertex k 0 ≠ oldBoundary k 0 :=
    fun h => oldVertex_ne_newVertex k (Fin.last k, 0) 0 h.symm
  have h1 : newVertex k 0 ≠ oldBoundary k 1 :=
    fun h => oldVertex_ne_newVertex k (Fin.last k, 1) 0 h.symm
  have h2 : newVertex k 1 ≠ oldBoundary k 0 :=
    fun h => oldVertex_ne_newVertex k (Fin.last k, 0) 1 h.symm
  have h3 : newVertex k 1 ≠ oldBoundary k 1 :=
    fun h => oldVertex_ne_newVertex k (Fin.last k, 1) 1 h.symm
  have h4 : newVertex k 1 ≠ newVertex k 0 := by simp [newVertex]
  have h5 : oldBoundary k 1 ≠ oldBoundary k 0 := (oldBoundary_ne k).symm
  rcases x with ⟨x, hx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    simp [terminalIndex, localVertex, h0, h1, h2, h3, h4, h5] <;>
    rfl

/-- Quotient of the four local vertices when the old pair is connected. -/
def connectedIndex : Fin 4 → Fin 3 := ![0, 0, 1, 2]

lemma connected_separated_sub (Q : Finset (Fin 4)) {x y : Fin 4}
    (h : Conn separatedLayer Q x y) : Conn connectedLayer Q (connectedIndex x) (connectedIndex y) := by
  induction h with
  | rel a b h =>
      obtain ⟨e, he, hab⟩ := h
      apply Relation.EqvGen.rel
      refine ⟨e, he, ?_⟩
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        fin_cases e <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

  | refl a => exact conn_refl _ _ _
  | symm _ _ _ ih => exact conn_symm _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact conn_trans _ ih₁ ih₂

lemma old_terminal_mem_pair (k : ℕ) [_d : DecidableEq (LayerEdge (k + 1))]
    {x : LayerVertex (k + 1)}
    (hx : x ∈ ({oldBoundary k 0, oldBoundary k 1, newVertex k 0, newVertex k 1} : Finset _))
    (u : LayerVertex k) (hu : x = oldVertex k u) :
    x = oldBoundary k 0 ∨ x = oldBoundary k 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (oldVertex_ne_newVertex k u 0 (hu.symm.trans h)).elim
  · exact (oldVertex_ne_newVertex k u 1 (hu.symm.trans h)).elim

lemma eqvGen_map {α β : Type*} {r : α → α → Prop} {q : β → β → Prop}
    (f : α → β) (hmap : ∀ x y, r x y → q (f x) (f y)) {x y : α}
    (h : Relation.EqvGen r x y) : Relation.EqvGen q (f x) (f y) := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ (hmap x y h)
  | refl x => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Connectivity of the next boundary pair depends only on the old pair's
state and the corresponding local graph. -/
theorem conn_union_old_new_iff (k : ℕ) [d : DecidableEq (LayerEdge (k + 1))]
    (A : Finset (LayerEdge k)) (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4))
    (oldConnected : Prop) (hstate : oldConnected ↔ Conn (layeredNetwork k) A
      (Fin.last k, 0) (Fin.last k, 1)) :
    Conn (layeredNetwork (k + 1)) (A.image (oldLabel k) ∪ Q.image (newLabel k))
      (newVertex k 0) (newVertex k 1) ↔
      (if oldConnected then Conn connectedLayer Q 1 2 else Conn separatedLayer Q 2 3) := by
  cases Subsingleton.elim d (Classical.decEq (LayerEdge (k + 1)))
  let _ : DecidableEq (LayerEdge (k + 1)) := Classical.decEq _
  let T : Finset (LayerVertex (k + 1)) :=
    {oldBoundary k 0, oldBoundary k 1, newVertex k 0, newVertex k 1}
  let V := {x : LayerVertex (k + 1) // x ∈ T}
  have hT (x : V) : localVertex k (terminalIndex k x) = x.1 :=
    localVertex_terminalIndex k x
  have hLoc (x y : V) (h : Conn (layeredNetwork (k + 1)) (Q.image (newLabel k)) x.1 y.1) :
      Conn separatedLayer Q (terminalIndex k x) (terminalIndex k y) := by
    apply (conn_new_image_iff k Q _ _).1
    simpa only [hT] using h
  have hOldPair (x y : V) (hxy : Conn (layeredNetwork (k + 1)) (A.image (oldLabel k)) x.1 y.1) :
      x = y ∨ (x.1 ∈ ({oldBoundary k 0, oldBoundary k 1} : Finset _) ∧
        y.1 ∈ ({oldBoundary k 0, oldBoundary k 1} : Finset _)) := by
    rcases conn_old_eq_or_both_old k A hA hxy with h | ⟨⟨u, hu⟩, v, hv⟩
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr ⟨by simpa [T] using old_terminal_mem_pair k x.2 u hu,
        by simpa [T] using old_terminal_mem_pair k y.2 v hv⟩
  have hsharedT : Glue.SharedEndpointsIn (layeredNetwork (k + 1)) T
      (A.image (oldLabel k)) (Q.image (newLabel k)) := by
    intro e he f hf x hx hy
    have hx' := sharedEndpoints_old_new k A hA Q e he f hf x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
    simp only [T, Finset.mem_insert, Finset.mem_singleton]
    tauto
  constructor
  · intro h
    have ht : Glue.TerminalPieceConn (layeredNetwork (k + 1)) T
        (A.image (oldLabel k)) (Q.image (newLabel k)) (newVertex k 0) (newVertex k 1) :=
      (Glue.conn_union_terminals_iff _ hsharedT
        (by simp [T]) (by simp [T])).1 h
    let x₀ : V := ⟨newVertex k 0, by simp [T]⟩
    let y₀ : V := ⟨newVertex k 1, by simp [T]⟩
    change Glue.TerminalPieceConn _ _ _ _ x₀.1 y₀.1 at ht
    let R : V → V → Prop := fun x y =>
      Conn (layeredNetwork (k + 1)) (A.image (oldLabel k)) x.1 y.1 ∨
        Conn (layeredNetwork (k + 1)) (Q.image (newLabel k)) x.1 y.1
    have terminal_iff : ∀ {x y : LayerVertex (k + 1)},
        Glue.TerminalPieceConn (layeredNetwork (k + 1)) T
          (A.image (oldLabel k)) (Q.image (newLabel k)) x y → (x ∈ T ↔ y ∈ T) := by
      intro x y h
      induction h with
      | rel a b h => exact ⟨fun _ => h.2.1, fun _ => h.1⟩
      | refl a => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    have aux : ∀ {x y : LayerVertex (k + 1)},
        Glue.TerminalPieceConn (layeredNetwork (k + 1)) T
          (A.image (oldLabel k)) (Q.image (newLabel k)) x y →
        ∀ (hx : x ∈ T) (hy : y ∈ T),
          Relation.EqvGen R ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y h hx hy
      induction h with
      | rel a b h => exact Relation.EqvGen.rel _ _ h.2.2
      | refl a => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ (ih hy hx)
      | trans a b c hab hbc ih₁ ih₂ =>
          exact Relation.EqvGen.trans _ _ _ (ih₁ hx ((terminal_iff hab).mp hx))
            (ih₂ ((terminal_iff hab).mp hx) hy)
    have ht' : Relation.EqvGen R x₀ y₀ := aux ht x₀.2 y₀.2
    have n0 : newVertex k 0 ≠ oldBoundary k 0 :=
      fun h => oldVertex_ne_newVertex k (Fin.last k, 0) 0 h.symm
    have n1 : newVertex k 0 ≠ oldBoundary k 1 :=
      fun h => oldVertex_ne_newVertex k (Fin.last k, 1) 0 h.symm
    have n2 : newVertex k 1 ≠ oldBoundary k 0 :=
      fun h => oldVertex_ne_newVertex k (Fin.last k, 0) 1 h.symm
    have n3 : newVertex k 1 ≠ oldBoundary k 1 :=
      fun h => oldVertex_ne_newVertex k (Fin.last k, 1) 1 h.symm
    have n4 : newVertex k 1 ≠ newVertex k 0 := by simp [newVertex]
    by_cases hc : oldConnected
    · simp only [hc, ite_true]
      have hm := eqvGen_map (q := Conn connectedLayer Q) (fun z : V => connectedIndex (terminalIndex k z)) (fun x y h => ?_) ht'
      · have hm' : Conn connectedLayer Q
            (connectedIndex (terminalIndex k x₀)) (connectedIndex (terminalIndex k y₀)) :=
          (conn_equivalence connectedLayer Q).eqvGen_iff.mp hm
        simpa [x₀, y₀, terminalIndex, connectedIndex, n0, n1, n2, n3, n4] using hm'
      · rcases h with h | h
        · have hp := hOldPair x y h
          rcases hp with rfl | ⟨hx, hy⟩
          · exact conn_refl _ _ _
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            have i0 (z : V) (hz : z.1 = oldBoundary k 0) : terminalIndex k z = 0 := by
              simp [terminalIndex, hz]
            have i1 (z : V) (hz : z.1 = oldBoundary k 1) : terminalIndex k z = 1 := by
              simp [terminalIndex, hz, (oldBoundary_ne k).symm]
            rcases hx with hx | hx <;> rcases hy with hy | hy
            · rw [i0 x hx, i0 y hy]; exact conn_refl _ _ _
            · rw [i0 x hx, i1 y hy]; exact conn_refl _ _ _
            · rw [i1 x hx, i0 y hy]; exact conn_refl _ _ _
            · rw [i1 x hx, i1 y hy]; exact conn_refl _ _ _
        · exact connected_separated_sub Q (hLoc x y h)
    · simp only [hc, ite_false]
      have hm := eqvGen_map (q := Conn separatedLayer Q) (terminalIndex k) (fun x y h => ?_) ht'
      · have hm' : Conn separatedLayer Q (terminalIndex k x₀) (terminalIndex k y₀) :=
          (conn_equivalence separatedLayer Q).eqvGen_iff.mp hm
        simpa [x₀, y₀, terminalIndex, n0, n1, n2, n3, n4] using hm'
      · rcases h with h | h
        · have hp := hOldPair x y h
          rcases hp with rfl | ⟨hx, hy⟩
          · exact conn_refl _ _ _
          · have hEq := (old_disconnectedTrace k A hA (fun hc' => hc (hstate.mpr hc'))
              x.1 hx y.1 hy).1 h
            have hxy : x = y := Subtype.ext hEq
            subst y
            exact conn_refl _ _ _
        · exact hLoc x y h
  · intro h
    by_cases hc : oldConnected
    · have hcOld := hstate.mp hc
      simp only [hc, ite_true] at h
      have oldPath (i j : Fin 2) : Conn (layeredNetwork (k + 1)) (A.image (oldLabel k))
          (oldBoundary k i) (oldBoundary k j) := by
        change Conn _ _ (oldVertex k (Fin.last k, i)) (oldVertex k (Fin.last k, j))
        fin_cases i <;> fin_cases j
        · exact conn_refl _ _ _
        · exact (conn_old_image_iff k A hA _ _).2 hcOld
        · exact conn_symm _ ((conn_old_image_iff k A hA _ _).2 hcOld)
        · exact conn_refl _ _ _
      rw [local_new_connected_iff] at h
      have build (i j : Fin 2)
          (hi : Fin 4) (hj : Fin 4) (hij : localVertex k hi = oldBoundary k i)
          (hjj : localVertex k hj = oldBoundary k j)
          (hx : Conn separatedLayer Q 2 hi) (hy : Conn separatedLayer Q hj 3) :
          Conn (layeredNetwork (k + 1)) (A.image (oldLabel k) ∪ Q.image (newLabel k))
            (newVertex k 0) (newVertex k 1) := by
        apply conn_trans _ (conn_mono _ Finset.subset_union_right
          ((conn_new_image_iff k Q 2 hi).2 hx))
        rw [newVertex, hij]
        apply conn_trans _ (conn_mono _ Finset.subset_union_left (oldPath i j))
        apply conn_mono _ Finset.subset_union_right
        rw [← hjj]
        change Conn _ _ (localVertex k hj) (newVertex k 1)
        change Conn _ _ (localVertex k hj) (localVertex k 3)
        exact (conn_new_image_iff k Q hj 3).2 hy
      rcases h with h | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
      · exact conn_mono _ Finset.subset_union_right ((conn_new_image_iff k Q 2 3).2 h)
      · exact build 0 0 0 0 rfl rfl h₀ h₁
      · exact build 0 1 0 1 rfl rfl h₀ h₁
      · exact build 1 0 1 0 rfl rfl h₀ h₁
      · exact build 1 1 1 1 rfl rfl h₀ h₁
    · simp only [hc, ite_false] at h
      exact conn_mono _ Finset.subset_union_right ((conn_new_image_iff k Q 2 3).2 h)

/-- The marked weight of an old core forest. -/
def coreWeight (k : ℕ) (t x : ℝ) (A : Finset (LayerEdge k)) : ℝ :=
  (if firstMark k ∈ A then x else 1) * t ^ (A.erase (firstMark k)).card

lemma coreWeight_eq_prod_update (k : ℕ) (t x : ℝ) (A : Finset (LayerEdge k)) :
    (∏ e ∈ A, Function.update (fun _ : LayerEdge k => t) (firstMark k) x e) =
      coreWeight k t x A := by
  classical
  by_cases hm : firstMark k ∈ A
  · rw [← Finset.mul_prod_erase A _ hm]
    have hprod1 :
        (∏ e ∈ A.erase (firstMark k),
          Function.update (fun _ : LayerEdge k => t) (firstMark k) x e) =
          ∏ e ∈ A.erase (firstMark k), t := by
      apply Finset.prod_congr rfl
      intro e he
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he)]
    have hprod :
        (∏ e ∈ A.erase (firstMark k),
          Function.update (fun _ : LayerEdge k => t) (firstMark k) x e) =
          t ^ (A.erase (firstMark k)).card := by
      rw [hprod1]
      simp
    simp [coreWeight, hm, hprod]
  · have hprod :
        (∏ e ∈ A, Function.update (fun _ : LayerEdge k => t) (firstMark k) x e) =
          t ^ A.card := by
      calc
        (∏ e ∈ A, Function.update (fun _ : LayerEdge k => t) (firstMark k) x e) =
            ∏ e ∈ A, t := by
              apply Finset.prod_congr rfl
              intro e he
              have hne : firstMark k ≠ e := by
                intro h
                subst e
                exact hm he
              rw [Function.update_of_ne hne.symm]
        _ = t ^ A.card := by simp
    simp [coreWeight, hm, hprod]

/-- The contribution of forests whose final boundary pair is separated. -/
def separatedSectorSum (k : ℕ) (t x : ℝ) : ℝ :=
  ∑ A ∈ (oldCoreLabels k).powerset,
    if IsForest (layeredNetwork k) A ∧
        ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
    then coreWeight k t x A else 0

/-- The contribution of forests whose final boundary pair is connected. -/
def connectedSectorSum (k : ℕ) (t x : ℝ) : ℝ :=
  ∑ A ∈ (oldCoreLabels k).powerset,
    if IsForest (layeredNetwork k) A ∧
        Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
    then coreWeight k t x A else 0

/-- The two old-boundary sector sums, in separated/connected order. -/
def sectorVector (k : ℕ) (t x : ℝ) : Fin 2 → ℝ :=
  ![separatedSectorSum k t x, connectedSectorSum k t x]

lemma oldCore_partition (k : ℕ) :
    oldCoreLabels (k + 1) =
      (oldCoreLabels k).image (oldLabel k) ∪
        (Finset.univ : Finset (Fin 4)).image (newLabel k) := by
  classical
  ext e
  rcases e with (⟨i, a⟩ | j)
  · cases i using Fin.lastCases <;>
      simp [oldCoreLabels, oldLabel, newLabel, lastMark]
  · fin_cases j <;> simp [oldCoreLabels, oldLabel, newLabel, lastMark]

lemma oldLabel_ne_newLabel (k : ℕ) (e : LayerEdge k) (q : Fin 4) :
    oldLabel k e ≠ newLabel k q := by
  rcases e with (⟨i, a⟩ | j) <;> simp [oldLabel, newLabel]

lemma oldLabel_not_mem_newImage (k : ℕ) (Q : Finset (Fin 4)) (e : LayerEdge k) :
    oldLabel k e ∉ Q.image (newLabel k) := by
  intro h
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
  exact oldLabel_ne_newLabel k e q hq.symm

lemma newLabel_not_mem_oldImage (k : ℕ) (A : Finset (LayerEdge k)) (q : Fin 4) :
    newLabel k q ∉ A.image (oldLabel k) := by
  intro h
  obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
  exact oldLabel_ne_newLabel k e q he

lemma old_new_reconstruct (k : ℕ) (F : Finset (LayerEdge (k + 1)))
    (hF : F ⊆ oldCoreLabels (k + 1)) :
    (oldPart k F).image (oldLabel k) ∪ (newPart k F).image (newLabel k) = F := by
  classical
  ext e
  constructor
  · intro he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp ha).2
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_filter.mp hq).2
  · intro he
    have hecore := hF he
    rw [oldCore_partition k] at hecore
    rcases Finset.mem_union.mp hecore with heold | henew
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp heold
      apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      refine ⟨a, ?_, rfl⟩
      simp [oldPart, ha, he]
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp henew
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨q, ?_, rfl⟩
      simp [newPart, hq, he]

lemma oldPart_reconstruct (k : ℕ) (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4)) :
    oldPart k (A.image (oldLabel k) ∪ Q.image (newLabel k)) = A := by
  classical
  ext e
  simp only [oldPart, Finset.mem_filter]
  constructor
  · rintro ⟨hecore, heF⟩
    rcases Finset.mem_union.mp heF with heA | heQ
    · exact (oldLabel_mem_image_iff.mp heA)
    · exact False.elim (oldLabel_not_mem_newImage k Q e heQ)
  · intro he
    refine ⟨hA he, Finset.mem_union_left _ ?_⟩
    exact oldLabel_mem_image_iff.mpr he

lemma newPart_reconstruct (k : ℕ) (A : Finset (LayerEdge k)) (Q : Finset (Fin 4)) :
    newPart k (A.image (oldLabel k) ∪ Q.image (newLabel k)) = Q := by
  classical
  ext q
  simp only [newPart, Finset.mem_filter]
  constructor
  · rintro ⟨_, heF⟩
    rcases Finset.mem_union.mp heF with heA | heQ
    · exact False.elim (newLabel_not_mem_oldImage k A q heA)
    · exact newLabel_mem_image_iff.mp heQ
  · intro hq
    exact ⟨Finset.mem_univ _, Finset.mem_union_right _
      (newLabel_mem_image_iff.mpr hq)⟩

lemma oldLabel_firstMark (k : ℕ) : oldLabel k (firstMark k) = firstMark (k + 1) := rfl

lemma firstMark_mem_reconstruct_iff (k : ℕ) (A : Finset (LayerEdge k)) (Q : Finset (Fin 4)) :
    firstMark (k + 1) ∈ A.image (oldLabel k) ∪ Q.image (newLabel k) ↔
      firstMark k ∈ A := by
  rw [← oldLabel_firstMark]
  simp only [Finset.mem_union, oldLabel_mem_image_iff]
  exact ⟨fun h => h.elim id (False.elim ∘ oldLabel_not_mem_newImage k Q (firstMark k)),
    fun h => Or.inl h⟩

lemma coreWeight_reconstruct (k : ℕ) (t x : ℝ) (A : Finset (LayerEdge k))
    (Q : Finset (Fin 4)) :
    coreWeight (k + 1) t x (A.image (oldLabel k) ∪ Q.image (newLabel k)) =
      coreWeight k t x A * t ^ Q.card := by
  classical
  have hdis : Disjoint (A.image (oldLabel k)) (Q.image (newLabel k)) :=
    disjoint_old_new_images k A Q
  have hmark : firstMark (k + 1) ∈ A.image (oldLabel k) ∪ Q.image (newLabel k) ↔
      firstMark k ∈ A := firstMark_mem_reconstruct_iff k A Q
  have herase :
      ((A.image (oldLabel k) ∪ Q.image (newLabel k)).erase (firstMark (k + 1))) =
        (A.erase (firstMark k)).image (oldLabel k) ∪ Q.image (newLabel k) := by
    rw [Finset.erase_union_distrib, ← oldLabel_firstMark,
      ← Finset.image_erase (oldLabel_injective k)]
    congr 1
    apply Finset.erase_eq_of_notMem
    exact oldLabel_not_mem_newImage k Q (firstMark k)
  have hdis' : Disjoint ((A.erase (firstMark k)).image (oldLabel k))
      (Q.image (newLabel k)) := disjoint_old_new_images k _ Q
  have hcard :
      (((A.image (oldLabel k) ∪ Q.image (newLabel k)).erase (firstMark (k + 1))).card) =
        (A.erase (firstMark k)).card + Q.card := by
    rw [herase, Finset.card_union_of_disjoint hdis', Finset.card_image_of_injective _
      (oldLabel_injective k), Finset.card_image_of_injective _ (newLabel_injective k)]
  simp only [coreWeight]
  rw [if_congr hmark rfl rfl, hcard]
  rw [pow_add]
  exact (mul_assoc _ _ _).symm

/-- Which old boundary state a forest occupies. -/
def sectorStatePredicate (k : ℕ) (i : Fin 2) (A : Finset (LayerEdge k)) : Prop :=
  IsForest (layeredNetwork k) A ∧
    (if i = 0 then
      ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
    else Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1))

/-- Sum of old core forests in sector `i`, with the first marked weight `x`. -/
def sectorSum (k : ℕ) (t x : ℝ) (i : Fin 2) : ℝ :=
  ∑ A ∈ (oldCoreLabels k).powerset,
    if sectorStatePredicate k i A then coreWeight k t x A else 0

/-- Which output state a local layer gives from a specified old state. -/
def localStatePredicate (i j : Fin 2) (Q : Finset (Fin 4)) : Prop :=
  if i = 0 then
    IsForest separatedLayer Q ∧
      (if j = 0 then ¬ Conn separatedLayer Q 2 3 else Conn separatedLayer Q 2 3)
  else
    IsForest connectedLayer Q ∧
      (if j = 0 then ¬ Conn connectedLayer Q 1 2 else Conn connectedLayer Q 1 2)

/-- Local layer weight from state `i` to state `j`. -/
def localTransitionSum (i j : Fin 2) (t : ℝ) : ℝ :=
  ∑ Q ∈ (Finset.univ : Finset (Fin 4)).powerset,
    if localStatePredicate i j Q then t ^ Q.card else 0

lemma sectorSum_eq_state (k : ℕ) (t x : ℝ) (i : Fin 2) :
    (if i = 0 then separatedSectorSum k t x else connectedSectorSum k t x) =
      ∑ A ∈ (oldCoreLabels k).powerset,
        if sectorStatePredicate k i A then coreWeight k t x A else 0 := by
  classical
  fin_cases i <;> simp [separatedSectorSum, connectedSectorSum, sectorStatePredicate]

lemma localTransitionSum_eq_matrix (i j : Fin 2) (t : ℝ) :
    localTransitionSum i j t = transitionMatrix t i j := by
  classical
  fin_cases i <;> fin_cases j <;>
    simp [localTransitionSum, localStatePredicate, transitionMatrix,
      LayerTransfer.separatedToSeparated, LayerTransfer.separatedToConnected,
      LayerTransfer.connectedToSeparated, LayerTransfer.connectedToConnected,
      LayerTransfer.layerSum, ← finiteForest_iff, ← reachable_selectedGraph_iff,
      Finset.sum_filter]

/-- The four local sums give the explicit polynomial matrix in Example 2.2. -/
theorem transitionMatrix_eq_manuscript (t : ℝ) :
    transitionMatrix t = LayerTransfer.manuscriptTransitionMatrix t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transitionMatrix, LayerTransfer.manuscriptTransitionMatrix,
      LayerLocalCounts.separatedToSeparated_eq, LayerLocalCounts.separatedToConnected_eq,
      LayerLocalCounts.connectedToSeparated_eq, LayerLocalCounts.connectedToConnected_eq]

lemma sum_product_predicate {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (f : α → ℝ) (g : β → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, if p a ∧ q b then f a * g b else 0) =
      (∑ a ∈ s, if p a then f a else 0) * (∑ b ∈ t, if q b then g b else 0) := by
  classical
  calc
    (∑ a ∈ s, ∑ b ∈ t, if p a ∧ q b then f a * g b else 0) =
        ∑ a ∈ s, ∑ b ∈ t, (if p a then f a else 0) * (if q b then g b else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hp : p a <;> by_cases hq : q b <;> simp [hp, hq]
    _ = (∑ a ∈ s, if p a then f a else 0) * (∑ b ∈ t, if q b then g b else 0) :=
      (Finset.sum_mul_sum s t (fun a => if p a then f a else 0)
        (fun b => if q b then g b else 0)).symm

lemma sum_two_state_factor {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : Finset β)
    (p₀ p₁ : α → Prop) (q₀ q₁ : β → Prop)
    [DecidablePred p₀] [DecidablePred p₁] [DecidablePred q₀] [DecidablePred q₁]
    (hp : ∀ a, ¬ (p₀ a ∧ p₁ a)) (f : α → ℝ) (g : β → ℝ) :
    (∑ ab ∈ s ×ˢ t,
      if (p₀ ab.1 ∧ q₀ ab.2) ∨ (p₁ ab.1 ∧ q₁ ab.2)
      then f ab.1 * g ab.2 else 0) =
      (∑ a ∈ s, if p₀ a then f a else 0) * (∑ b ∈ t, if q₀ b then g b else 0) +
      (∑ a ∈ s, if p₁ a then f a else 0) * (∑ b ∈ t, if q₁ b then g b else 0) := by
  classical
  rw [Finset.sum_product]
  calc
    (∑ a ∈ s, ∑ b ∈ t,
      if (p₀ a ∧ q₀ b) ∨ (p₁ a ∧ q₁ b) then f a * g b else 0) =
        (∑ a ∈ s, ∑ b ∈ t, if p₀ a ∧ q₀ b then f a * g b else 0) +
        ∑ a ∈ s, ∑ b ∈ t, if p₁ a ∧ q₁ b then f a * g b else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hp₀ : p₀ a
      · have hp₁ : ¬ p₁ a := fun hp₁ => hp a ⟨hp₀, hp₁⟩
        by_cases hq₀ : q₀ b <;> by_cases hq₁ : q₁ b <;>
          simp [hp₀, hp₁, hq₀, hq₁]
      · by_cases hp₁ : p₁ a <;> by_cases hq₀ : q₀ b <;> by_cases hq₁ : q₁ b <;>
          simp [hp₀, hp₁, hq₀, hq₁]
    _ = (∑ a ∈ s, if p₀ a then f a else 0) * (∑ b ∈ t, if q₀ b then g b else 0) +
        (∑ a ∈ s, if p₁ a then f a else 0) * (∑ b ∈ t, if q₁ b then g b else 0) := by
      rw [sum_product_predicate, sum_product_predicate]

lemma sectorStatePredicate_disjoint (k : ℕ) (A : Finset (LayerEdge k)) :
    ¬ (sectorStatePredicate k 0 A ∧ sectorStatePredicate k 1 A) := by
  change ¬ ((IsForest (layeredNetwork k) A ∧
      ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)) ∧
    (IsForest (layeredNetwork k) A ∧
      Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)))
  rintro ⟨⟨_, hsep⟩, ⟨_, hconn⟩⟩
  exact hsep hconn

lemma extensionState_iff (k : ℕ) (A : Finset (LayerEdge k))
    (hA : A ⊆ oldCoreLabels k) (Q : Finset (Fin 4)) (j : Fin 2) :
    sectorStatePredicate (k + 1) j (A.image (oldLabel k) ∪ Q.image (newLabel k)) ↔
      (sectorStatePredicate k 0 A ∧ localStatePredicate 0 j Q) ∨
        (sectorStatePredicate k 1 A ∧ localStatePredicate 1 j Q) := by
  classical
  let oldConnected : Prop :=
    Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
  have hforest := layer_extension_iff k A hA Q oldConnected Iff.rfl
  have hconn := conn_union_old_new_iff k A hA Q oldConnected Iff.rfl
  have hconn' :
      Conn (layeredNetwork (k + 1)) (A.image (oldLabel k) ∪ Q.image (newLabel k))
        (Fin.last (k + 1), 0) (Fin.last (k + 1), 1) ↔
        if oldConnected then Conn connectedLayer Q 1 2 else Conn separatedLayer Q 2 3 := by
    simpa [newVertex] using hconn
  by_cases hc : oldConnected <;> fin_cases j <;>
    simp [sectorStatePredicate, localStatePredicate, oldConnected, hc, hforest, hconn', and_assoc]

/-- Reindex the next-layer sector sum by its old forest and its new local set. -/
lemma sectorSum_succ_pair (k : ℕ) (t x : ℝ) (j : Fin 2) :
    sectorSum (k + 1) t x j =
      ∑ AQ ∈ (oldCoreLabels k).powerset ×ˢ
          (Finset.univ : Finset (Fin 4)).powerset,
        if (sectorStatePredicate k 0 AQ.1 ∧ localStatePredicate 0 j AQ.2) ∨
            (sectorStatePredicate k 1 AQ.1 ∧ localStatePredicate 1 j AQ.2)
        then coreWeight k t x AQ.1 * t ^ AQ.2.card else 0 := by
  classical
  unfold sectorSum
  refine Finset.sum_bij'
    (fun F _ => (oldPart k F, newPart k F))
    (fun AQ _ => AQ.1.image (oldLabel k) ∪ AQ.2.image (newLabel k)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_powerset] at hF
    exact Finset.mem_product.mpr ⟨
      Finset.mem_powerset.mpr (fun e he => (Finset.mem_filter.mp he).1),
      Finset.mem_powerset.mpr (Finset.subset_univ _)⟩
  · intro AQ hAQ
    rw [Finset.mem_product] at hAQ
    apply Finset.mem_powerset.mpr
    rw [oldCore_partition k]
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_powerset.mp hAQ.1 ha, rfl⟩)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨q, Finset.mem_univ _, rfl⟩)
  · intro F hF
    exact old_new_reconstruct k F (Finset.mem_powerset.mp hF)
  · intro AQ hAQ
    rw [Finset.mem_product] at hAQ
    exact Prod.ext
      (oldPart_reconstruct k AQ.1 (Finset.mem_powerset.mp hAQ.1) AQ.2)
      (newPart_reconstruct k AQ.1 AQ.2)
  · intro F hF
    have hFcore := Finset.mem_powerset.mp hF
    have hA : oldPart k F ⊆ oldCoreLabels k := fun e he => (Finset.mem_filter.mp he).1
    have hsum : (oldPart k F).image (oldLabel k) ∪
        (newPart k F).image (newLabel k) = F := old_new_reconstruct k F hFcore
    have hstate := extensionState_iff k (oldPart k F) hA (newPart k F) j
    have hstate' : sectorStatePredicate (k + 1) j F ↔
        (sectorStatePredicate k 0 (oldPart k F) ∧ localStatePredicate 0 j (newPart k F)) ∨
          (sectorStatePredicate k 1 (oldPart k F) ∧ localStatePredicate 1 j (newPart k F)) :=
      (Iff.of_eq (congrArg (sectorStatePredicate (k + 1) j) hsum)).symm.trans hstate
    have hweight := coreWeight_reconstruct k t x (oldPart k F) (newPart k F)
    have hweight' : coreWeight (k + 1) t x F =
        coreWeight k t x (oldPart k F) * t ^ (newPart k F).card :=
      (congrArg (coreWeight (k + 1) t x) hsum).symm.trans hweight
    simp only [hstate', hweight']

/-- Weighted one-step transfer recurrence for the two forest sectors. -/
theorem sectorSum_succ (k : ℕ) (t x : ℝ) (j : Fin 2) :
    sectorSum (k + 1) t x j =
      sectorSum k t x (0 : Fin 2) * transitionMatrix t (0 : Fin 2) j +
        sectorSum k t x (1 : Fin 2) * transitionMatrix t (1 : Fin 2) j := by
  rw [sectorSum_succ_pair]
  rw [sum_two_state_factor
    (s := (oldCoreLabels k).powerset)
    (t := (Finset.univ : Finset (Fin 4)).powerset)
    (p₀ := fun A => sectorStatePredicate k 0 A)
    (p₁ := fun A => sectorStatePredicate k 1 A)
    (q₀ := fun Q => localStatePredicate 0 j Q)
    (q₁ := fun Q => localStatePredicate 1 j Q)
    (hp := sectorStatePredicate_disjoint k)
    (f := coreWeight k t x) (g := fun Q => t ^ Q.card)]
  rw [← localTransitionSum_eq_matrix 0 j t, ← localTransitionSum_eq_matrix 1 j t]
  rfl

lemma conn_empty_iff_eq {V E : Type*} (G : Network V E) {u v : V} :
    Conn G ∅ u v ↔ u = v := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => obtain ⟨e, he, _⟩ := h; simp at he
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · rintro rfl
    exact conn_refl G ∅ _

lemma isForest_singleton {V E : Type*} (G : Network V E) (e : E) :
    IsForest G {e} := by
  have hnot : e ∉ (∅ : Finset E) := by simp
  simpa using (isForest_insert_iff G (F := ∅) (e := e) hnot).2
    ⟨isForest_empty G, fun h => G.loopless e (conn_empty_iff_eq G |>.mp h)⟩

lemma oldCore_zero : oldCoreLabels 0 = {firstMark 0} := by
  classical
  ext e
  rcases e with (⟨i, a⟩ | j)
  · exact Fin.elim0 i
  · fin_cases j <;> simp [oldCoreLabels, firstMark, lastMark]

/-- At zero layers the two sector sums are exactly the initial vector. -/
theorem sectorSum_zero (t x : ℝ) :
    sectorSum 0 t x = initialVector x := by
  classical
  have hcore := oldCore_zero
  have hpow : ({firstMark 0} : Finset (LayerEdge 0)).powerset =
      {∅, {firstMark 0}} := by decide
  have hF0 : IsForest (layeredNetwork 0) ∅ := isForest_empty _
  have hF1 : IsForest (layeredNetwork 0) {firstMark 0} :=
    isForest_singleton _ _
  have hsep0 : ¬ Conn (layeredNetwork 0) ∅ (Fin.last 0, 0) (Fin.last 0, 1) := by
    rw [conn_empty_iff_eq]
    simp
  have hconn0 : Conn (layeredNetwork 0) {firstMark 0}
      (Fin.last 0, 0) (Fin.last 0, 1) := by
    simpa [layeredNetwork, firstMark] using
      (conn_of_mem (layeredNetwork 0) (F := {firstMark 0})
        (e := firstMark 0) (by simp [firstMark]))
  have hsep00 : ¬ Conn (layeredNetwork 0) ∅ (0, 0) (0, 1) := by
    simpa using hsep0
  have hconn00 : Conn (layeredNetwork 0) {firstMark 0} (0, 0) (0, 1) := by
    simpa using hconn0
  funext i
  fin_cases i <;>
    simp [sectorSum, sectorStatePredicate, coreWeight, initialVector,
      hcore, hpow, hF0, hF1, hsep00, hconn00]

/-- The row of forest-sector sums is the initial vector times the transfer power. -/
theorem sectorSum_eq_initial_mul_pow (k : ℕ) (t x : ℝ) :
    sectorSum k t x = Matrix.vecMul (initialVector x) (transitionMatrix t ^ k) := by
  induction k with
  | zero =>
      rw [sectorSum_zero, pow_zero, Matrix.vecMul_one]
  | succ k ih =>
      calc
        sectorSum (k + 1) t x =
            Matrix.vecMul (sectorSum k t x) (transitionMatrix t) := by
              funext j
              rw [Matrix.vecMul_apply_eq_sum]
              simp only [Fin.sum_univ_succ]
              simp
              rw [sectorSum_succ]
        _ = Matrix.vecMul (initialVector x) (transitionMatrix t ^ k * transitionMatrix t) := by
              rw [ih, Matrix.vecMul_vecMul]
        _ = Matrix.vecMul (initialVector x) (transitionMatrix t ^ (k + 1)) := by
              rw [pow_succ]

/-- Partition function after summing the final marked edge, which is legal
exactly in the separated sector. -/
def markedPartitionFunction (k : ℕ) (t x y : ℝ) : ℝ :=
  ∑ A ∈ (oldCoreLabels k).powerset,
    if IsForest (layeredNetwork k) A then
      coreWeight k t x A *
        (if Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1) then 1 else 1 + y)
    else 0

set_option linter.style.haveILetI false in
theorem markedPartitionFunction_eq_mass (k : ℕ) (t x y : ℝ) :
    markedPartitionFunction k t x y =
      mass (layeredNetwork k)
        (Function.update
          (Function.update (fun _ : LayerEdge k => t) (firstMark k) x) (lastMark k) y)
        (fun _ => True) := by
  classical
  let w : LayerEdge k → ℝ := Function.update
    (Function.update (fun _ => t) (firstMark k) x) (lastMark k) y
  have hnot : lastMark k ∉ oldCoreLabels k := by simp [oldCoreLabels]
  have hprod (A : Finset (LayerEdge k)) (hA : A ⊆ oldCoreLabels k) :
      (∏ e ∈ A, w e) = coreWeight k t x A := by
    calc
      (∏ e ∈ A, w e) =
          ∏ e ∈ A, Function.update (fun _ : LayerEdge k => t) (firstMark k) x e := by
            apply Finset.prod_congr rfl
            intro e he
            have hne : e ≠ lastMark k := by
              intro h
              have hmem := hA he
              simp [oldCoreLabels, h] at hmem
            simp [w, Function.update_of_ne hne]
      _ = coreWeight k t x A := coreWeight_eq_prod_update k t x A
  have hbase : ForestCorrelations.massOn (layeredNetwork k) w (oldCoreLabels k)
      (fun _ => True) =
      ∑ A ∈ (oldCoreLabels k).powerset,
        if IsForest (layeredNetwork k) A then coreWeight k t x A else 0 := by
    unfold ForestCorrelations.massOn
    apply Finset.sum_congr rfl
    intro A hA
    simp only [and_true]
    rw [hprod A (Finset.mem_powerset.mp hA)]
  have hsep : ∀ A : Finset (LayerEdge k),
      (¬ Conn (layeredNetwork k) A ((layeredNetwork k).src (lastMark k))
        ((layeredNetwork k).dst (lastMark k))) ↔
      ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1) := by
    intro A
    simp only [lastMark, layeredNetwork]
    constructor <;> intro h hc <;> exact h (conn_symm _ hc)
  have hsepMass : ForestCorrelations.massOn (layeredNetwork k) w (oldCoreLabels k)
      (fun A => ¬ Conn (layeredNetwork k) A
        ((layeredNetwork k).src (lastMark k)) ((layeredNetwork k).dst (lastMark k))) =
      ∑ A ∈ (oldCoreLabels k).powerset,
        if IsForest (layeredNetwork k) A ∧
          ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
        then coreWeight k t x A else 0 := by
    unfold ForestCorrelations.massOn
    apply Finset.sum_congr rfl
    intro A hA
    simp only [hsep A]
    rw [hprod A (Finset.mem_powerset.mp hA)]
  have hsplit : markedPartitionFunction k t x y =
      (∑ A ∈ (oldCoreLabels k).powerset,
        if IsForest (layeredNetwork k) A then coreWeight k t x A else 0) +
      y * (∑ A ∈ (oldCoreLabels k).powerset,
        if IsForest (layeredNetwork k) A ∧
          ¬ Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
        then coreWeight k t x A else 0) := by
    unfold markedPartitionFunction
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro A hA
    by_cases hf : IsForest (layeredNetwork k) A
    · by_cases hc : Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1)
      · simp [hf, hc]
      · simp [hf, hc]
        ring
    · simp [hf]
  letI : DecidableEq (LayerEdge k) := fun a b => Classical.propDecidable (a = b)
  have hlabels : insert (lastMark k) (oldCoreLabels k) = Finset.univ := by
    ext e
    by_cases h : e = lastMark k
    · simp [oldCoreLabels, h]
    · simp [oldCoreLabels, h]
  have hins := ForestCorrelations.massOn_insert (layeredNetwork k) w
    (oldCoreLabels k) (lastMark k) hnot (fun _ => True)
  rw [show w (lastMark k) = y by simp [w, lastMark]] at hins
  calc
    markedPartitionFunction k t x y =
        ForestCorrelations.massOn (layeredNetwork k) w (oldCoreLabels k) (fun _ => True) +
          y * ForestCorrelations.massOn (layeredNetwork k) w (oldCoreLabels k)
            (fun A => ¬ Conn (layeredNetwork k) A
              ((layeredNetwork k).src (lastMark k)) ((layeredNetwork k).dst (lastMark k))) := by
          rw [hsplit, ← hbase, ← hsepMass]
    _ = ForestCorrelations.massOn (layeredNetwork k) w
          (insert (lastMark k) (oldCoreLabels k)) (fun _ => True) := by
            simpa only [and_true] using hins.symm
    _ = mass (layeredNetwork k) w (fun _ => True) := by
          rw [hlabels]
          exact ForestCorrelations.massOn_univ (layeredNetwork k) w (fun _ => True)

theorem markedPartitionFunction_eq_sector_sums (k : ℕ) (t x y : ℝ) :
    markedPartitionFunction k t x y =
      separatedSectorSum k t x * (1 + y) + connectedSectorSum k t x := by
  classical
  unfold markedPartitionFunction separatedSectorSum connectedSectorSum
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  by_cases hf : IsForest (layeredNetwork k) A <;>
    by_cases hc : Conn (layeredNetwork k) A (Fin.last k, 0) (Fin.last k, 1) <;>
    simp [hf, hc]

/-- The marked partition function is the manuscript's bilinear transfer formula. -/
theorem markedPartitionFunction_eq_matrix_formula (k : ℕ) (t x y : ℝ) :
    markedPartitionFunction k t x y =
      dotProduct (Matrix.vecMul (initialVector x) (transitionMatrix t ^ k))
        (finalVector y) := by
  have hS0 : separatedSectorSum k t x = sectorSum k t x (0 : Fin 2) := by
    simpa [sectorSum] using sectorSum_eq_state k t x (0 : Fin 2)
  have hS1 : connectedSectorSum k t x = sectorSum k t x (1 : Fin 2) := by
    simpa [sectorSum] using sectorSum_eq_state k t x (1 : Fin 2)
  rw [markedPartitionFunction_eq_sector_sums, hS0, hS1, sectorSum_eq_initial_mul_pow]
  simp [dotProduct, finalVector, Fin.sum_univ_succ]

/-- Coefficients of `1, x, y, x*y` in the marked partition function. -/
def markedCoeffA (k : ℕ) (t : ℝ) : ℝ :=
  (transitionMatrix t ^ k) 0 0 + (transitionMatrix t ^ k) 0 1

def markedCoeffB (k : ℕ) (t : ℝ) : ℝ :=
  (transitionMatrix t ^ k) 1 0 + (transitionMatrix t ^ k) 1 1

def markedCoeffC (k : ℕ) (t : ℝ) : ℝ :=
  (transitionMatrix t ^ k) 0 0

def markedCoeffD (k : ℕ) (t : ℝ) : ℝ :=
  (transitionMatrix t ^ k) 1 0

theorem markedPartitionFunction_eq_coefficients (k : ℕ) (t x y : ℝ) :
    markedPartitionFunction k t x y =
      markedCoeffA k t + markedCoeffB k t * x + markedCoeffC k t * y +
        markedCoeffD k t * x * y := by
  rw [markedPartitionFunction_eq_matrix_formula]
  simp [markedCoeffA, markedCoeffB, markedCoeffC, markedCoeffD,
    dotProduct, Matrix.vecMul, initialVector, finalVector, Fin.sum_univ_succ]
  ring

private lemma updateTwo_decidableEq_irrel {α β : Type} (i j : DecidableEq α)
    (w : α → β) (e f : α) (x y : β) :
    @Function.update α (fun _ => β) i (@Function.update α (fun _ => β) i w e x) f y =
      @Function.update α (fun _ => β) j (@Function.update α (fun _ => β) j w e x) f y := by
  have hij : i = j := Subsingleton.elim _ _
  cases hij
  rfl

private lemma update_decidableEq_irrel {α β : Type} (i j : DecidableEq α)
    (w : α → β) (e : α) (x : β) :
    @Function.update α (fun _ => β) i w e x =
      @Function.update α (fun _ => β) j w e x := by
  have hij : i = j := Subsingleton.elim _ _
  cases hij
  rfl

/-- The four transfer coefficients are the four forest masses with both marks
reset to unit weight and fugacity `t` on every unmarked label. -/
theorem markedCoefficients_eq_unit_sector_masses (k : ℕ) (t : ℝ) :
    markedCoeffA k t =
        mass (layeredNetwork k)
          (Function.update (Function.update (fun _ : LayerEdge k => t) (firstMark k) 1)
            (lastMark k) 1)
          (fun F => firstMark k ∉ F ∧ lastMark k ∉ F) ∧
      markedCoeffB k t =
        mass (layeredNetwork k)
          (Function.update (Function.update (fun _ : LayerEdge k => t) (firstMark k) 1)
            (lastMark k) 1)
          (fun F => firstMark k ∈ F ∧ lastMark k ∉ F) ∧
      markedCoeffC k t =
        mass (layeredNetwork k)
          (Function.update (Function.update (fun _ : LayerEdge k => t) (firstMark k) 1)
            (lastMark k) 1)
          (fun F => firstMark k ∉ F ∧ lastMark k ∈ F) ∧
      markedCoeffD k t =
        mass (layeredNetwork k)
          (Function.update (Function.update (fun _ : LayerEdge k => t) (firstMark k) 1)
            (lastMark k) 1)
          (fun F => firstMark k ∈ F ∧ lastMark k ∈ F) := by
  let base : LayerEdge k → ℝ := fun _ => t
  let defaultDecEq : DecidableEq (LayerEdge k) := inferInstance
  let classicalDecEq : DecidableEq (LayerEdge k) :=
    fun a b => Classical.propDecidable (a = b)
  let unit := @Function.update _ (fun _ => ℝ) classicalDecEq
    (@Function.update _ (fun _ => ℝ) classicalDecEq base (firstMark k) 1)
    (lastMark k) 1
  let n := mass (layeredNetwork k) unit
    (fun F => firstMark k ∉ F ∧ lastMark k ∉ F)
  let b := mass (layeredNetwork k) unit
    (fun F => firstMark k ∈ F ∧ lastMark k ∉ F)
  let c := mass (layeredNetwork k) unit
    (fun F => firstMark k ∉ F ∧ lastMark k ∈ F)
  let d := mass (layeredNetwork k) unit
    (fun F => firstMark k ∈ F ∧ lastMark k ∈ F)
  have hunit := updateTwo_decidableEq_irrel classicalDecEq defaultDecEq base
    (firstMark k) (lastMark k) 1 1
  have hweight (x y : ℝ) :
      @Function.update _ (fun _ => ℝ) defaultDecEq
        (@Function.update _ (fun _ => ℝ) defaultDecEq base (firstMark k) x)
        (lastMark k) y =
        @Function.update _ (fun _ => ℝ) classicalDecEq
          (@Function.update _ (fun _ => ℝ) classicalDecEq base (firstMark k) x)
          (lastMark k) y :=
    updateTwo_decidableEq_irrel defaultDecEq classicalDecEq base
      (firstMark k) (lastMark k) x y
  have hformula (x y : ℝ) :
      markedPartitionFunction k t x y = n + x * b + y * c + x * y * d := by
    calc
      markedPartitionFunction k t x y =
          mass (layeredNetwork k)
            (@Function.update _ (fun _ => ℝ) defaultDecEq
              (@Function.update _ (fun _ => ℝ) defaultDecEq base (firstMark k) x)
              (lastMark k) y)
            (fun _ => True) := markedPartitionFunction_eq_mass k t x y
      _ = mass (layeredNetwork k)
            (@Function.update _ (fun _ => ℝ) classicalDecEq
              (@Function.update _ (fun _ => ℝ) classicalDecEq base (firstMark k) x)
              (lastMark k) y) (fun _ => True) := by rw [hweight x y]
      _ = n + x * b + y * c + x * y * d := by
        simpa [base, unit, n, b, c, d] using
          (ForestCorrelations.two_label_partition_function (layeredNetwork k) base
            (show firstMark k ≠ lastMark k by simp [firstMark, lastMark]) x y)
  have h00 := markedPartitionFunction_eq_coefficients k t 0 0
  rw [hformula 0 0] at h00
  simp only [zero_mul, mul_zero, add_zero] at h00
  have hA : markedCoeffA k t = n := by linarith
  have h10 := markedPartitionFunction_eq_coefficients k t 1 0
  rw [hformula 1 0] at h10
  simp only [one_mul, zero_mul, mul_zero, add_zero] at h10
  have hB : markedCoeffB k t = b := by linarith
  have h01 := markedPartitionFunction_eq_coefficients k t 0 1
  rw [hformula 0 1] at h01
  simp only [zero_mul, mul_zero, one_mul, add_zero] at h01
  have hC : markedCoeffC k t = c := by linarith
  have h11 := markedPartitionFunction_eq_coefficients k t 1 1
  rw [hformula 1 1] at h11
  simp only [one_mul] at h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [n, unit, base, hunit] using hA
  · simpa [b, unit, base, hunit] using hB
  · simpa [c, unit, base, hunit] using hC
  · have hD : markedCoeffD k t = d := by linarith
    simpa [d, unit, base, hunit] using hD

/-- The four-sector Rayleigh numerator is the determinant of the transfer power. -/
theorem markedRayleighNumerator_eq_det_power (k : ℕ) (t : ℝ) :
    markedCoeffB k t * markedCoeffC k t - markedCoeffA k t * markedCoeffD k t =
      (2 * t ^ 2 * (1 + 2 * t)) ^ k := by
  have hdet :
      markedCoeffB k t * markedCoeffC k t - markedCoeffA k t * markedCoeffD k t =
        (transitionMatrix t ^ k).det := by
    rw [Matrix.det_fin_two]
    simp [markedCoeffA, markedCoeffB, markedCoeffC, markedCoeffD]
    ring
  rw [hdet, Matrix.det_pow, transitionMatrix_eq_manuscript,
    LayerTransfer.det_manuscriptTransitionMatrix]

def transferCernayPolynomial : Polynomial ℝ :=
  Polynomial.C 2 * Polynomial.X ^ 2 * (1 + Polynomial.C 2 * Polynomial.X)

/-- After scaling every unmarked edge by `t`, the cernay polynomial evaluates
to the four marked transfer coefficients' determinant. -/
theorem cernayPolynomial_eval_eq_markedRayleigh (k : ℕ) (t : ℝ) :
    (ForestReflection.cernayPolynomial (layeredNetwork k) (fun _ => 1)
      (firstMark k) (lastMark k)).eval t =
      markedCoeffB k t * markedCoeffC k t - markedCoeffA k t * markedCoeffD k t := by
  rw [ForestReflection.cernayPolynomial_eval_smul (layeredNetwork k) (fun _ => 1)
    (show firstMark k ≠ lastMark k by simp [firstMark, lastMark]) t]
  have h := CovarianceBridge.cernayPolynomial_eval_one_eq_rayleigh
    (layeredNetwork k) (fun _ => t)
    (show firstMark k ≠ lastMark k by simp [firstMark, lastMark])
  dsimp only at h
  let base : LayerEdge k → ℝ := fun _ => t
  let classicalDecEq : DecidableEq (LayerEdge k) :=
    fun a b => Classical.propDecidable (a = b)
  have hinner := update_decidableEq_irrel classicalDecEq inferInstance base (firstMark k) 1
  have hunitB :
      @Function.update _ (fun _ => ℝ) inferInstance
          (@Function.update _ (fun _ => ℝ) classicalDecEq base (firstMark k) 1)
          (lastMark k) 1 =
        @Function.update _ (fun _ => ℝ) inferInstance
          (@Function.update _ (fun _ => ℝ) inferInstance base (firstMark k) 1)
          (lastMark k) 1 :=
    congrArg (fun w => @Function.update _ (fun _ => ℝ) inferInstance w (lastMark k) 1) hinner
  rw [hunitB] at h
  have hinst : (inferInstance : DecidableEq (LayerEdge k)) = instDecidableEqSum :=
    Subsingleton.elim _ _
  rw [hinst] at h
  have hwt : (fun g : LayerEdge k => t * (1 : ℝ)) = fun _ => t := by
    funext g
    simp
  rw [hwt]
  have hs := markedCoefficients_eq_unit_sector_masses k t
  rcases hs with ⟨hA, hB, hC, hD⟩
  rw [hB, hC, hA, hD]
  exact h

/-- The reflected transfer determinant is the exact cernay polynomial for the
layered network. -/
theorem cernayPolynomial_eq_transferPower (k : ℕ) :
    ForestReflection.cernayPolynomial (layeredNetwork k) (fun _ => 1)
      (firstMark k) (lastMark k) = transferCernayPolynomial ^ k := by
  apply Polynomial.funext
  intro t
  rw [cernayPolynomial_eval_eq_markedRayleigh, markedRayleighNumerator_eq_det_power]
  simp [transferCernayPolynomial, Polynomial.eval_pow, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]

/-- Reflection at the fixed vertex bound turns the cernay polynomial into the
normalized Rayleigh numerator. -/
theorem rayleighNumerator_eq_reflected_transferPower (k : ℕ) :
    ForestReflection.rayleighNumerator (layeredNetwork k) (fun _ => 1)
      (firstMark k) (lastMark k) = Polynomial.reflect (4 * k)
        (transferCernayPolynomial ^ k) := by
  rw [← ForestReflection.reflect_cernayPolynomial (layeredNetwork k) (fun _ => 1)
    (show firstMark k ≠ lastMark k by simp [firstMark, lastMark])]
  rw [cernayPolynomial_eq_transferPower]
  congr 1
  simp [LayerVertex]
  omega

private theorem transferCernayPolynomial_natDegree_le :
    transferCernayPolynomial.natDegree ≤ 3 := by
  have hlinear : (1 + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤ 1 := by
    calc
      (1 + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree ≤
          max (1 : Polynomial ℝ).natDegree
            (Polynomial.C (2 : ℝ) * Polynomial.X).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ = 1 := by
        rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X 2 (by norm_num)]
        norm_num
  calc
    transferCernayPolynomial.natDegree ≤
        (Polynomial.C (2 : ℝ) * Polynomial.X ^ 2).natDegree +
          (1 + Polynomial.C (2 : ℝ) * Polynomial.X).natDegree := by
            exact Polynomial.natDegree_mul_le
    _ ≤ 2 + 1 := Nat.add_le_add
      (Polynomial.natDegree_C_mul_X_pow_le (2 : ℝ) 2) hlinear
    _ = 3 := by omega

/-- The first reflected grade is exactly the Lean layer count. -/
theorem rayleighNumerator_first_grade (k : ℕ) :
    (∀ d < k,
      (ForestReflection.rayleighNumerator (layeredNetwork k) (fun _ => 1)
        (firstMark k) (lastMark k)).coeff d = 0) ∧
      0 < (ForestReflection.rayleighNumerator (layeredNetwork k) (fun _ => 1)
        (firstMark k) (lastMark k)).coeff k := by
  have href := rayleighNumerator_eq_reflected_transferPower k
  have hdeg : (transferCernayPolynomial ^ k).natDegree ≤ 3 * k := by
    simpa [Nat.mul_comm] using
      (Polynomial.natDegree_pow_le_of_le k transferCernayPolynomial_natDegree_le)
  have hform : transferCernayPolynomial =
      Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 2 ^ 2 * Polynomial.X ^ 3 := by
    dsimp [transferCernayPolynomial]
    ring
  have hconst : Polynomial.C (2 : ℝ) ^ 2 = Polynomial.C 4 := by
    calc
      Polynomial.C (2 : ℝ) ^ 2 = Polynomial.C (2 ^ 2 : ℝ) :=
        (Polynomial.C_pow (a := (2 : ℝ)) (n := 2)).symm
      _ = Polynomial.C 4 := by norm_num
  have hcoeff : transferCernayPolynomial.coeff 3 = 4 := by
    rw [hform, hconst]
    simp
  have hnat : transferCernayPolynomial.natDegree = 3 := by
    apply Nat.le_antisymm transferCernayPolynomial_natDegree_le
    by_contra hlt
    have hzero := Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hlt)
    rw [hcoeff] at hzero
    norm_num at hzero
  have hlead : transferCernayPolynomial.leadingCoeff = 4 := by
    simp [Polynomial.leadingCoeff, hnat, hcoeff]
  have htop : (transferCernayPolynomial ^ k).coeff (3 * k) = 4 ^ k := by
    have h := Polynomial.coeff_pow_mul_natDegree transferCernayPolynomial k
    rw [hnat] at h
    simpa [hlead, Nat.mul_comm] using h
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [href, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  · rw [href, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega)]
    rw [show 4 * k - k = 3 * k by omega, htop]
    exact pow_pos (by norm_num) k

private theorem conn_from_origin_rail (k n : ℕ) (hn : n ≤ k) (j : Fin 2) :
    Conn (layeredNetwork k) Finset.univ (0, j)
      (LargeFugacity.SharpGeometry.point k n hn j) := by
  induction n with
  | zero =>
      exact conn_refl (layeredNetwork k) Finset.univ (0, j)
  | succ n ih =>
      have hn' : n ≤ k := by omega
      have hprev := ih hn'
      have hstep : Conn (layeredNetwork k) Finset.univ
          (LargeFugacity.SharpGeometry.point k n hn' j)
          (LargeFugacity.SharpGeometry.point k (n + 1) hn j) := by
        let e := LargeFugacity.SharpGeometry.railEdge k n (by omega) j
        have he := conn_of_mem (layeredNetwork k)
          (F := Finset.univ) (e := e) (Finset.mem_univ _)
        have hlink := LargeFugacity.SharpGeometry.railEdge_link k n (by omega) j (by omega)
        rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [hs, hd] at he
          exact he
        · rw [hs, hd] at he
          exact conn_symm _ he
      exact conn_trans _ hprev hstep

/-- The layered network is connected: each boundary pair lies on a rail from
the first pair, and the first marked edge joins the two rails. -/
theorem layeredNetwork_connected (k : ℕ) :
    ∀ x y : LayerVertex k, Conn (layeredNetwork k) Finset.univ x y := by
  intro x y
  rcases x with ⟨i, j⟩
  rcases y with ⟨i', j'⟩
  have hx : Conn (layeredNetwork k) Finset.univ (0, j) (i, j) := by
    simpa [LargeFugacity.SharpGeometry.point] using
      conn_from_origin_rail k i.val (Nat.le_of_lt_succ i.isLt) j
  have hy : Conn (layeredNetwork k) Finset.univ (0, j') (i', j') := by
    simpa [LargeFugacity.SharpGeometry.point] using
      conn_from_origin_rail k i'.val (Nat.le_of_lt_succ i'.isLt) j'
  have hmark : Conn (layeredNetwork k) Finset.univ (0, 0) (0, 1) := by
    simpa [firstMark, layeredNetwork] using
      (conn_of_mem (layeredNetwork k) (F := Finset.univ) (e := firstMark k)
        (Finset.mem_univ _))
  fin_cases j
  · fin_cases j'
    · exact conn_trans _ (conn_symm _ hx) hy
    · exact conn_trans _ (conn_trans _ (conn_symm _ hx) hmark) hy
  · fin_cases j'
    · exact conn_trans _ (conn_trans _ (conn_symm _ hx) (conn_symm _ hmark)) hy
    · exact conn_trans _ (conn_symm _ hx) hy

/-- The first reflected grade is the decay exponent for the unit-weight
layered network. -/
theorem layeredNetwork_unit_decay (k : ℕ) :
    LargeFugacity.Decay (layeredNetwork k) (fun _ => 1)
      (firstMark k) (lastMark k) k := by
  rcases rayleighNumerator_first_grade k with ⟨hgrade, hpos⟩
  exact CovarianceBridge.decay_of_first_grade_of_connected
    (layeredNetwork k) (layeredNetwork_connected k) (fun _ => 1)
    (by intro e; norm_num)
    (by simp [firstMark, lastMark]) hgrade hpos

/-- The Roadmap `Sharpness` conclusion for every even block order.  Setting
the manuscript order to `2 * (k + 1)` gives distance and decay exponent `k`. -/
theorem sharpness_even_orders :
    ∀ n : ℕ, 2 ≤ n → n % 2 = 0 →
      ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
        (G : ForestCorrelations.Network V E) (e f : E),
        e ≠ f ∧ LargeFugacity.CommonCycle G e f ∧
          LargeFugacity.blockOrder G e = n ∧
          LargeFugacity.EndpointDist G e f (n / 2 - 1) ∧
          LargeFugacity.Decay G (fun _ => 1) e f (n / 2 - 1) := by
  intro n hn heven
  let k := n / 2 - 1
  have horder : 2 * (k + 1) = n := by
    dsimp [k]
    omega
  refine ⟨LayerVertex k, LayerEdge k, inferInstance, inferInstance,
    layeredNetwork k, firstMark k, lastMark k, ?_⟩
  refine ⟨?_, SharpGeometry.commonCycle_layeredNetwork k, ?_, ?_, ?_⟩
  · simp [firstMark, lastMark]
  · calc
      LargeFugacity.blockOrder (layeredNetwork k) (firstMark k) = 2 * (k + 1) :=
        SharpGeometry.blockOrder_layeredNetwork k
      _ = n := horder
  · simpa [k] using SharpGeometry.endpointDist_layeredNetwork k
  · simpa [k] using layeredNetwork_unit_decay k

end LargeFugacity.LayerTransferIteration


