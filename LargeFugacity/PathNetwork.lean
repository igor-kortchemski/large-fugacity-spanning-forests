module

public import LargeFugacity.EffectivePath
public import ForestCorrelations.Terminal.GlueForest
public import ForestCorrelations.Kernel.Choices.Embedding
import Mathlib.Tactic

/-!
# Replacing one unmarked label by a fresh path

The construction retains an injected copy of every old label, including `g`,
but its admissible label sets exclude `Sum.inl g`.  This distinction is
important: `g` is an original graph label, not a fresh path label.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.PathNetwork

open ForestCorrelations
open LargeFugacity.EffectivePath

universe u

variable {V : Type u} {E : Type}

/-- The vertices of the path replacing `g`, regarded as vertices of the old
carrier sum with its `l` fresh internal vertices. -/
def pathVertex (G : Network V E) (g : E) {l : ℕ} (i : Fin (l + 2)) : V ⊕ Fin l :=
  if hi : i.val = 0 then Sum.inl (G.src g)
  else if hlast : i.val = l + 1 then Sum.inl (G.dst g)
  else Sum.inr ⟨i.val - 1, by omega⟩

private theorem pathVertex_injective (G : Network V E) (g : E) (l : ℕ) :
    Function.Injective (pathVertex G g (l := l)) := by
  intro i j h
  have hi : i.val = 0 ∨ i.val = l + 1 ∨ (i.val ≠ 0 ∧ i.val ≠ l + 1) := by tauto
  have hj : j.val = 0 ∨ j.val = l + 1 ∨ (j.val ≠ 0 ∧ j.val ≠ l + 1) := by tauto
  rcases hi with hi0 | hiL | ⟨hi0, hiL⟩ <;>
    rcases hj with hj0 | hjL | ⟨hj0, hjL⟩
  · apply Fin.ext
    omega
  · have h' : (Sum.inl (G.src g) : V ⊕ Fin l) = Sum.inl (G.dst g) := by
      simpa [pathVertex, hi0, hjL] using h
    exact (G.loopless g (Sum.inl.inj h')).elim
  · simp [pathVertex, hi0, hj0, hjL] at h
  · have h' : (Sum.inl (G.dst g) : V ⊕ Fin l) = Sum.inl (G.src g) := by
      simpa [pathVertex, hiL, hj0] using h
    exact (G.loopless g (Sum.inl.inj h').symm).elim
  · apply Fin.ext
    omega
  · simp [pathVertex, hiL, hj0, hjL] at h
  · simp [pathVertex, hi0, hiL, hj0] at h
  · simp [pathVertex, hi0, hiL, hjL] at h
  · apply Fin.ext
    have h' : (Sum.inr (⟨i.val - 1, by omega⟩ : Fin l) : V ⊕ Fin l) =
        Sum.inr ⟨j.val - 1, by omega⟩ := by
      simpa [pathVertex, hi0, hiL, hj0, hjL] using h
    have hv := congrArg Fin.val (Sum.inr.inj h')
    change i.val - 1 = j.val - 1 at hv
    omega

/-- Replacement of the original label `g` by a path with `l + 1` fresh labels.
The labels `Sum.inl e` retain all old endpoints.  Admissible forests will be
required not to contain `Sum.inl g`. -/
def replacementNetwork (G : Network V E) (g : E) (l : ℕ) :
    Network (V ⊕ Fin l) (E ⊕ Fin (l + 1)) where
  src
    | Sum.inl e => Sum.inl (G.src e)
    | Sum.inr i => pathVertex G g i.castSucc
  dst
    | Sum.inl e => Sum.inl (G.dst e)
    | Sum.inr i => pathVertex G g i.succ
  loopless
    | Sum.inl e => by
        intro h
        exact G.loopless e (Sum.inl.inj h)
    | Sum.inr i => by
        intro h
        exact (pathNetwork (l + 1)).loopless i (pathVertex_injective G g l h)

private def oldEmbedding (G : Network V E) (g : E) (l : ℕ) :
    NetworkEmbedding G (replacementNetwork G g l) where
  vertex := ⟨Sum.inl, Sum.inl_injective⟩
  label := ⟨Sum.inl, Sum.inl_injective⟩
  source _ := rfl
  target _ := rfl

private def freshEmbedding (G : Network V E) (g : E) (l : ℕ) :
    NetworkEmbedding (pathNetwork (l + 1)) (replacementNetwork G g l) where
  vertex := ⟨pathVertex G g, pathVertex_injective G g l⟩
  label := ⟨Sum.inr, Sum.inr_injective⟩
  source _ := rfl
  target _ := rfl

/-- Only the two attachment vertices can be shared by old and fresh labels. -/
def pathTerminals (G : Network V E) (g : E) (l : ℕ) : Finset (V ⊕ Fin l) :=
  {Sum.inl (G.src g), Sum.inl (G.dst g)}

private theorem mem_pathTerminals_src (G : Network V E) (g : E) (l : ℕ) :
    Sum.inl (G.src g) ∈ pathTerminals G g l := by
  simp [pathTerminals]

private theorem mem_pathTerminals_dst (G : Network V E) (g : E) (l : ℕ) :
    Sum.inl (G.dst g) ∈ pathTerminals G g l := by
  simp [pathTerminals]

private theorem mem_pathTerminals_of_pathVertex_inl (G : Network V E) (g : E)
    {l : ℕ} {i : Fin (l + 2)} {x : V} (h : pathVertex G g i = Sum.inl x) :
    Sum.inl x ∈ pathTerminals G g l := by
  unfold pathVertex at h
  split_ifs at h <;> simp_all [pathTerminals]

private theorem conn_old_image_iff (G : Network V E) (g : E) (l : ℕ)
    (A : Finset E) (x y : V) :
    Conn (replacementNetwork G g l) (A.image Sum.inl) (Sum.inl x) (Sum.inl y) ↔
      Conn G A x y := by
  simpa only [Finset.map_eq_image, oldEmbedding, Function.Embedding.coeFn_mk] using
    (oldEmbedding G g l).conn_map_iff A x y

private theorem conn_fresh_image_iff (G : Network V E) (g : E) {l : ℕ}
    (Q : Finset (Fin (l + 1))) (i j : Fin (l + 2)) :
    Conn (replacementNetwork G g l) (Q.image Sum.inr)
        (pathVertex G g i) (pathVertex G g j) ↔
      Conn (pathNetwork (l + 1)) Q i j := by
  simpa only [Finset.map_eq_image, freshEmbedding, Function.Embedding.coeFn_mk] using
    (freshEmbedding G g l).conn_map_iff Q i j

private theorem conn_pathNetwork_zero_of_mem {l : ℕ} {Q : Finset (Fin l)}
    (i : Fin (l + 1)) (hQ : ∀ j : Fin l, j.val < i.val → j ∈ Q) :
    Conn (pathNetwork l) Q 0 i := by
  induction i using Fin.induction with
  | zero => exact conn_refl _ _ _
  | succ i ih =>
      apply conn_trans _
        (ih (fun j hj => hQ j (by simpa using Nat.lt_succ_of_lt hj)))
      exact conn_of_mem _ (e := i) (hQ i (by simp))

private theorem conn_pathNetwork_zero {l : ℕ} (i : Fin (l + 1)) :
    Conn (pathNetwork l) Finset.univ 0 i :=
  conn_pathNetwork_zero_of_mem i (fun _ _ => Finset.mem_univ _)

private theorem isForest_old_image (G : Network V E) (g : E) (l : ℕ)
    (A : Finset E) :
    IsForest (replacementNetwork G g l) (A.image Sum.inl) ↔ IsForest G A := by
  simpa only [Finset.map_eq_image, oldEmbedding, Function.Embedding.coeFn_mk] using
    (oldEmbedding G g l).isForest_map_iff A

private theorem isForest_fresh_image (G : Network V E) (g : E) {l : ℕ}
    (Q : Finset (Fin (l + 1))) :
    IsForest (replacementNetwork G g l) (Q.image Sum.inr) := by
  change IsForest (replacementNetwork G g l)
    (Q.image (freshEmbedding G g l).label)
  rw [← Finset.map_eq_image]
  exact (freshEmbedding G g l).isForest_map_iff Q |>.mpr (isForest_path Q)

private theorem sharedEndpoints_old_fresh (G : Network V E) (g : E) {l : ℕ}
    (A : Finset E) (Q : Finset (Fin (l + 1))) :
    Glue.SharedEndpointsIn (replacementNetwork G g l)
      (pathTerminals G g l) (A.image Sum.inl) (Q.image Sum.inr) := by
  intro e he f hf x hex hfx
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
  rcases hex with hex | hex
  · subst x
    rcases hfx with hfx | hfx
    · exact mem_pathTerminals_of_pathVertex_inl G g (i := i.castSucc) hfx
    · exact mem_pathTerminals_of_pathVertex_inl G g (i := i.succ) hfx
  · subst x
    rcases hfx with hfx | hfx
    · exact mem_pathTerminals_of_pathVertex_inl G g (i := i.castSucc) hfx
    · exact mem_pathTerminals_of_pathVertex_inl G g (i := i.succ) hfx

private theorem disjoint_old_fresh (A : Finset E) {l : ℕ}
    (Q : Finset (Fin (l + 1))) :
    Disjoint (A.image Sum.inl) (Q.image Sum.inr) := by
  simp [Finset.disjoint_left]

private theorem fresh_ends_conn_iff (G : Network V E) (g : E) {l : ℕ}
    (Q : Finset (Fin (l + 1))) :
    Conn (replacementNetwork G g l) (Q.image Sum.inr)
        (Sum.inl (G.src g)) (Sum.inl (G.dst g)) ↔
      Conn (pathNetwork (l + 1)) Q 0 (Fin.last (l + 1)) := by
  simpa [pathVertex] using
    (conn_fresh_image_iff G g Q (0 : Fin (l + 2)) (Fin.last (l + 1)))

private theorem not_fresh_ends_conn_of_ne_univ (G : Network V E) (g : E) {l : ℕ}
    {Q : Finset (Fin (l + 1))} (hQ : Q ≠ Finset.univ) :
    ¬ Conn (replacementNetwork G g l) (Q.image Sum.inr)
      (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by
  intro hc
  apply hQ
  apply Finset.eq_univ_of_forall
  intro i
  have hc' := (fresh_ends_conn_iff G g Q).mp hc
  exact mem_of_conn_path hc' (by simp) (by simp [Fin.last]; omega)

private theorem fresh_disconnectedTrace_of_ne_univ (G : Network V E) (g : E) {l : ℕ}
    {Q : Finset (Fin (l + 1))} (hQ : Q ≠ Finset.univ) :
    Glue.DisconnectedTrace (replacementNetwork G g l)
      (pathTerminals G g l) (Q.image Sum.inr) := by
  intro x hx y hy
  have hx' : x = Sum.inl (G.src g) ∨ x = Sum.inl (G.dst g) := by
    simpa [pathTerminals] using hx
  have hy' : y = Sum.inl (G.src g) ∨ y = Sum.inl (G.dst g) := by
    simpa [pathTerminals] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩
  · exact ⟨fun hc => (not_fresh_ends_conn_of_ne_univ G g hQ hc).elim,
      fun h => (G.loopless g (Sum.inl.inj h)).elim⟩
  · exact ⟨fun hc => (not_fresh_ends_conn_of_ne_univ G g hQ (conn_symm _ hc)).elim,
      fun h => (G.loopless g (Sum.inl.inj h).symm).elim⟩
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩

private theorem old_disconnectedTrace_of_separate (G : Network V E) (g : E) {l : ℕ}
    {A : Finset E} (hsep : ¬ Conn G A (G.src g) (G.dst g)) :
    Glue.DisconnectedTrace (replacementNetwork G g l)
      (pathTerminals G g l) (A.image Sum.inl) := by
  intro x hx y hy
  have hx' : x = Sum.inl (G.src g) ∨ x = Sum.inl (G.dst g) := by
    simpa [pathTerminals] using hx
  have hy' : y = Sum.inl (G.src g) ∨ y = Sum.inl (G.dst g) := by
    simpa [pathTerminals] using hy
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩
  · exact ⟨fun hc => (hsep ((conn_old_image_iff G g l A _ _).mp hc)).elim,
      fun h => (G.loopless g (Sum.inl.inj h)).elim⟩
  · exact ⟨fun hc => (hsep (conn_symm G ((conn_old_image_iff G g l A _ _).mp hc))).elim,
      fun h => (G.loopless g (Sum.inl.inj h).symm).elim⟩
  · exact ⟨fun _ => rfl, fun _ => conn_refl _ _ _⟩

/-- Exact forest criterion after replacing an unmarked original label by a
fresh path.  The old selected set `A` does not include the original label `g`.
A proper path sector is always compatible with an old forest.  In the full
path sector, and only there, the two attachment vertices must be separate in
the old selected forest. -/
theorem isForest_replacement_iff (G : Network V E) (g : E) {l : ℕ}
    (A : Finset E) (_hA : g ∉ A) (Q : Finset (Fin (l + 1))) :
    IsForest (replacementNetwork G g l) (A.image Sum.inl ∪ Q.image Sum.inr) ↔
      IsForest G A ∧ (Q = Finset.univ → ¬ Conn G A (G.src g) (G.dst g)) := by
  have hdisj := disjoint_old_fresh A Q
  have hshared := sharedEndpoints_old_fresh G g A Q
  have holdfresh : IsForest G A →
      IsForest (replacementNetwork G g l) (A.image Sum.inl) :=
    (isForest_old_image G g l A).mpr
  have hfresh := isForest_fresh_image G g Q
  constructor
  · intro hforest
    have hold : IsForest G A := by
      apply (isForest_old_image G g l A).mp
      exact Circuit.isForest_of_subset _ Finset.subset_union_left hforest
    refine ⟨hold, ?_⟩
    rintro rfl hconn
    have h₁ := (conn_old_image_iff G g l A _ _).mpr hconn
    have h₂ := (fresh_ends_conn_iff G g Finset.univ).mpr
      (conn_pathNetwork_zero (Fin.last (l + 1)))
    apply Glue.not_isForest_union_of_conn_of_ne (replacementNetwork G g l)
      hdisj (fun h => G.loopless g (Sum.inl.inj h)) h₁ h₂
    convert hforest using 1
    ext x; simp
  · rintro ⟨hold, hsep⟩
    by_cases hQ : Q = Finset.univ
    · subst Q
      let r : Fin (l + 1) := Fin.last l
      let Q' : Finset (Fin (l + 1)) := Finset.univ.erase r
      have hQ' : Q' ≠ Finset.univ := by
        intro h
        have hr : r ∈ Q' := h ▸ Finset.mem_univ r
        simp [Q'] at hr
      have hproper : Glue.DisconnectedTrace (replacementNetwork G g l)
          (pathTerminals G g l) (Q'.image Sum.inr) :=
        fresh_disconnectedTrace_of_ne_univ G g hQ'
      have hshared' := sharedEndpoints_old_fresh G g A Q'
      have hdisj' := disjoint_old_fresh A Q'
      have hbase : IsForest (replacementNetwork G g l)
          (A.image Sum.inl ∪ Q'.image Sum.inr) := by
        convert Glue.isForest_union_of_disconnectedTrace_right (replacementNetwork G g l)
          hshared' hdisj' (holdfresh hold) (isForest_fresh_image G g Q') hproper using 1
        ext x; simp
      have hunion : A.image Sum.inl ∪ (Finset.univ.image Sum.inr : Finset (E ⊕ Fin (l + 1))) =
          insert (Sum.inr r) (A.image Sum.inl ∪ Q'.image Sum.inr) := by
        ext x
        rcases x with e | i <;> simp [Q', r, eq_comm]
        all_goals tauto
      rw [hunion]
      have hsep' : ¬ Conn (replacementNetwork G g l)
          (A.image Sum.inl ∪ Q'.image Sum.inr)
          (pathVertex G g r.castSucc) (pathVertex G g r.succ) := by
        have htrace : Glue.DisconnectedTrace (replacementNetwork G g l)
            (pathTerminals G g l) (A.image Sum.inl ∪ Q'.image Sum.inr) := by
          convert (Glue.disconnectedTrace_union_iff (replacementNetwork G g l) hshared').mpr
            ⟨old_disconnectedTrace_of_separate G g (hsep rfl), hproper⟩ using 1
          ext x; simp
        have hprefix : Conn (replacementNetwork G g l)
            (A.image Sum.inl ∪ Q'.image Sum.inr)
            (Sum.inl (G.src g)) (pathVertex G g r.castSucc) := by
          apply conn_mono _ (Finset.subset_union_right (s₁ := A.image Sum.inl))
          apply (conn_fresh_image_iff G g Q' 0 r.castSucc).mpr
          apply conn_pathNetwork_zero_of_mem
          intro j hj
          simp only [Q', Finset.mem_erase, Finset.mem_univ, and_true]
          intro hjr
          have hv := congrArg Fin.val hjr
          simp [r] at hv
          simp [r] at hj
          omega
        intro hc
        have hc' : Conn (replacementNetwork G g l)
            (A.image Sum.inl ∪ Q'.image Sum.inr)
            (Sum.inl (G.src g)) (Sum.inl (G.dst g)) := by
          apply conn_trans _ hprefix
          simpa [r, pathVertex] using hc
        exact G.loopless g (Sum.inl.inj
          ((htrace _ (mem_pathTerminals_src G g l) _
            (mem_pathTerminals_dst G g l)).mp hc'))
      have hi := (isForest_insert_iff (replacementNetwork G g l)
        (F := A.image Sum.inl ∪ Q'.image Sum.inr) (e := Sum.inr r) (by simp [Q'])).mpr
        ⟨hbase, hsep'⟩
      convert hi using 1
      ext x; simp
    · convert Glue.isForest_union_of_disconnectedTrace_right (replacementNetwork G g l)
        hshared hdisj (holdfresh hold) hfresh (fresh_disconnectedTrace_of_ne_univ G g hQ) using 1
      ext x; simp

/-- The same criterion for an arbitrary admissible selected set.  Its old part
is exactly a set of original labels without `g`; no injected label `Sum.inl g`
is silently identified with an old selected label. -/
theorem isForest_admissible_iff (G : Network V E) [Fintype E] (g : E) {l : ℕ}
    {F : Finset (E ⊕ Fin (l + 1))}
    (hF : F ⊆ oldLabels g ∪ freshPathLabels (l + 1)) :
    IsForest (replacementNetwork G g l) F ↔
      IsForest G (oldPart F) ∧
        (pathPart F = Finset.univ → ¬ Conn G (oldPart F) (G.src g) (G.dst g)) := by
  have hg : g ∉ oldPart F := by
    intro hgF
    have hmem := hF (Finset.mem_filter.mp hgF).2
    simp [oldLabels, freshPathLabels] at hmem
  have hdecomp : (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr = F := by
    ext x
    rcases x with e | i <;> simp [oldPart, pathPart]
  calc
    IsForest (replacementNetwork G g l) F ↔
        IsForest (replacementNetwork G g l)
          ((oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr) := by rw [hdecomp]
    _ ↔ _ := isForest_replacement_iff G g (oldPart F) hg (pathPart F)


/-- Weights on the old injected labels and the fresh labels of a path. -/
def replacementWeights {l : ℕ} (w : E → ℝ) (t : ℝ) : E ⊕ Fin l → ℝ
  | Sum.inl e => w e
  | Sum.inr _ => t

private theorem oldPart_union [Fintype E] {l : ℕ} (A : Finset E) (Q : Finset (Fin l)) :
    oldPart (A.image Sum.inl ∪ Q.image Sum.inr) = A := by
  ext e
  simp [oldPart]

private theorem pathPart_union [Fintype E] {l : ℕ} (A : Finset E) (Q : Finset (Fin l)) :
    pathPart (A.image Sum.inl ∪ Q.image Sum.inr) = Q := by
  ext i
  simp [pathPart]

private theorem prod_replacement [Fintype E] {l : ℕ} (w : E → ℝ) (t : ℝ)
    (A : Finset E) (Q : Finset (Fin l)) :
    (∏ x ∈ A.image Sum.inl ∪ Q.image Sum.inr, replacementWeights w t x) =
      (∏ e ∈ A, w e) * t ^ Q.card := by
  have hd : Disjoint (A.image Sum.inl) (Q.image Sum.inr) := by
    simp [Finset.disjoint_left]
  rw [Finset.prod_union hd]
  congr 1
  · rw [Finset.prod_image]
    · rfl
    · intro a _ b _ hab
      exact Sum.inl.inj hab
  · rw [Finset.prod_image]
    · simp [replacementWeights]
    · intro a _ b _ hab
      exact Sum.inr.inj hab

/-- Expansion of replacement mass over old selected labels and path sectors. -/
theorem massOn_replacement_pairs (G : Network V E) [Fintype E] (w : E → ℝ)
    (g : E) {l : ℕ} (t : ℝ) (P : Finset E → Prop) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => P (oldPart F)) =
    ∑ A ∈ (Finset.univ.erase g).powerset, ∑ Q ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
      if (IsForest G A ∧ (Q = Finset.univ → ¬ Conn G A (G.src g) (G.dst g))) ∧ P A
      then (∏ e ∈ A, w e) * t ^ Q.card else 0 := by
  unfold massOn
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun F _ => (oldPart F, pathPart F))
    (fun AQ _ => AQ.1.image Sum.inl ∪ AQ.2.image Sum.inr) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [Finset.mem_powerset] at hF
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨?_, Finset.subset_univ _⟩
    intro e he
    have heF := (Finset.mem_filter.mp he).2
    have heL := hF heF
    simp only [oldLabels, freshPathLabels, Finset.mem_union, Finset.mem_image] at heL
    rcases heL with ⟨a, ha, hae⟩ | ⟨i, _, h⟩
    · cases hae
      exact ha
    · contradiction
  · intro AQ hAQ
    rw [Finset.mem_product] at hAQ
    have hA := Finset.mem_powerset.mp hAQ.1
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hA he))
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_union_right _ (by
        simp [freshPathLabels])
  · intro F _
    ext x
    rcases x with e | i <;> simp [oldPart, pathPart]
  · intro AQ _
    apply Prod.ext
    · exact oldPart_union AQ.1 AQ.2
    · exact pathPart_union AQ.1 AQ.2
  · intro F hF
    have hFsub := Finset.mem_powerset.mp hF
    have hdecomp : (oldPart F).image Sum.inl ∪ (pathPart F).image Sum.inr = F := by
      ext x
      rcases x with e | i <;> simp [oldPart, pathPart]
    rw [isForest_admissible_iff G g hFsub, ← hdecomp]
    simp only [oldPart_union, pathPart_union, prod_replacement]


private theorem sum_mul_path_split (a t : ℝ) (n : ℕ) :
    (∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset, a * t ^ Q.card) =
      (∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset,
        if Q ≠ Finset.univ then a * t ^ Q.card else 0) + a * t ^ n := by
  have hmem : (Finset.univ : Finset (Fin n)) ∈
      (Finset.univ : Finset (Fin n)).powerset := by simp
  rw [← Finset.sum_erase_add _ _ hmem]
  congr 1
  · calc
      _ = ∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset.erase Finset.univ,
          if Q ≠ Finset.univ then a * t ^ Q.card else 0 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        simp [(Finset.mem_erase.mp hQ).1]
      _ = _ := by
        apply Finset.sum_subset
          (f := fun Q : Finset (Fin n) => if Q ≠ Finset.univ then a * t ^ Q.card else 0)
          (Finset.erase_subset _ _)
        intro Q hQ hQnot
        have huniv : Q = Finset.univ := by
          by_contra hne
          exact hQnot (Finset.mem_erase.mpr ⟨hne, hQ⟩)
        simp [huniv]
  · simp

private theorem sum_mul_path_proper (a t : ℝ) (n : ℕ) :
    (∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset,
      if Q ≠ Finset.univ then a * t ^ Q.card else 0) = properPathWeight n t * a := by
  calc
    _ = a * ∑ Q ∈ (Finset.univ : Finset (Fin n)).powerset,
        if Q ≠ Finset.univ then t ^ Q.card else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro Q _
      by_cases hQ : Q = Finset.univ <;> simp [hQ]
    _ = properPathWeight n t * a := by rw [sum_proper_path_weights, mul_comm]

/-- Exact replacement of each old-label sector mass.  Proper path subsets
contribute the common factor `properPathWeight`; the full path contributes
`t ^ (l + 1)` and imposes exactly the forest criterion's separation event. -/
theorem massOn_replacement (G : Network V E) [Fintype E] (w : E → ℝ)
    (g : E) {l : ℕ} (t : ℝ) (P : Finset E → Prop) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => P (oldPart F)) =
    properPathWeight (l + 1) t * massOn G w (Finset.univ.erase g) P +
      t ^ (l + 1) * massOn G w (Finset.univ.erase g)
        (fun A => P A ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  rw [massOn_replacement_pairs]
  unfold massOn
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro A _
  by_cases hf : IsForest G A
  · by_cases hp : P A
    · by_cases hsep : ¬ Conn G A (G.src g) (G.dst g)
      · calc
          _ = ∑ Q ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
              (∏ e ∈ A, w e) * t ^ Q.card := by
            apply Finset.sum_congr rfl
            intro Q _
            simp [hf, hp, hsep]
          _ = (∑ Q ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
              if Q ≠ Finset.univ then (∏ e ∈ A, w e) * t ^ Q.card else 0) +
              (∏ e ∈ A, w e) * t ^ (l + 1) := sum_mul_path_split _ _ _
          _ = properPathWeight (l + 1) t * (∏ e ∈ A, w e) +
              t ^ (l + 1) * (∏ e ∈ A, w e) := by
            rw [sum_mul_path_proper]
            ring
          _ = _ := by simp [hf, hp, hsep]
      · calc
          _ = ∑ Q ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
              if Q ≠ Finset.univ then (∏ e ∈ A, w e) * t ^ Q.card else 0 := by
            apply Finset.sum_congr rfl
            intro Q _
            by_cases hQ : Q = Finset.univ <;> simp [hf, hp, hsep, hQ]
          _ = properPathWeight (l + 1) t * (∏ e ∈ A, w e) := sum_mul_path_proper _ _ _
          _ = _ := by simp [hf, hp, hsep]
    · simp [hf, hp]
  · simp [hf]

/-- The marked sector with neither mark after one unmarked edge replacement. -/
theorem massOn_replacement_neither (G : Network V E) [Fintype E] (w : E → ℝ)
    {e f g : E} (_hef : e ≠ f) (_he : e ≠ g) (_hf : f ≠ g)
    {l : ℕ} (t : ℝ) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => Sum.inl e ∉ F ∧ Sum.inl f ∉ F) =
    properPathWeight (l + 1) t * massOn G w (Finset.univ.erase g) (fun A => e ∉ A ∧ f ∉ A) +
      t ^ (l + 1) * massOn G w (Finset.univ.erase g)
        (fun A => (e ∉ A ∧ f ∉ A) ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  simpa only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and] using
    (massOn_replacement G w g t (fun A => e ∉ A ∧ f ∉ A))

/-- The marked sector with only the first mark after one unmarked edge replacement. -/
theorem massOn_replacement_left (G : Network V E) [Fintype E] (w : E → ℝ)
    {e f g : E} (_hef : e ≠ f) (_he : e ≠ g) (_hf : f ≠ g)
    {l : ℕ} (t : ℝ) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => Sum.inl e ∈ F ∧ Sum.inl f ∉ F) =
    properPathWeight (l + 1) t * massOn G w (Finset.univ.erase g) (fun A => e ∈ A ∧ f ∉ A) +
      t ^ (l + 1) * massOn G w (Finset.univ.erase g)
        (fun A => (e ∈ A ∧ f ∉ A) ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  simpa only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and] using
    (massOn_replacement G w g t (fun A => e ∈ A ∧ f ∉ A))

/-- The marked sector with only the second mark after one unmarked edge replacement. -/
theorem massOn_replacement_right (G : Network V E) [Fintype E] (w : E → ℝ)
    {e f g : E} (_hef : e ≠ f) (_he : e ≠ g) (_hf : f ≠ g)
    {l : ℕ} (t : ℝ) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => Sum.inl e ∉ F ∧ Sum.inl f ∈ F) =
    properPathWeight (l + 1) t * massOn G w (Finset.univ.erase g) (fun A => e ∉ A ∧ f ∈ A) +
      t ^ (l + 1) * massOn G w (Finset.univ.erase g)
        (fun A => (e ∉ A ∧ f ∈ A) ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  simpa only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and] using
    (massOn_replacement G w g t (fun A => e ∉ A ∧ f ∈ A))

/-- The marked sector with both marks after one unmarked edge replacement. -/
theorem massOn_replacement_both (G : Network V E) [Fintype E] (w : E → ℝ)
    {e f g : E} (_hef : e ≠ f) (_he : e ≠ g) (_hf : f ≠ g)
    {l : ℕ} (t : ℝ) :
    massOn (replacementNetwork G g l) (replacementWeights w t)
      (oldLabels g ∪ freshPathLabels (l + 1)) (fun F => Sum.inl e ∈ F ∧ Sum.inl f ∈ F) =
    properPathWeight (l + 1) t * massOn G w (Finset.univ.erase g) (fun A => e ∈ A ∧ f ∈ A) +
      t ^ (l + 1) * massOn G w (Finset.univ.erase g)
        (fun A => (e ∈ A ∧ f ∈ A) ∧ ¬ Conn G A (G.src g) (G.dst g)) := by
  simpa only [oldPart, Finset.mem_filter, Finset.mem_univ, true_and] using
    (massOn_replacement G w g t (fun A => e ∈ A ∧ f ∈ A))

end LargeFugacity.PathNetwork
