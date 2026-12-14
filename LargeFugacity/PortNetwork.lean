module

public import LargeFugacity.Roadmap
public import ForestCorrelations.Kernel.Choices.Embedding
import Mathlib.Tactic

/-!
# The fixed incidence-port network for Lemma 6.1

An incidence port is an occurrence of an original label at one of its two
ends.  At each old vertex the ports are enumerated by a finite linear order
and joined by a path.  An isolated vertex has one unused port.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
open scoped Classical

namespace LargeFugacity.PortNetwork

open ForestCorrelations

variable {V E : Type}

/-- An original label together with a proof that it occurs at `x`. -/
def Incidence (G : Network V E) (x : V) := {e : E // LargeFugacity.Incident G e x}

instance incidenceFintype (G : Network V E) [Fintype E] (x : V) :
    Fintype (Incidence G x) := by
  classical
  unfold Incidence
  infer_instance

/-- Every genuine incidence is a port; `none` is the unused port at an
isolated vertex. -/
def PortAt (G : Network V E) (x : V) := Option (Incidence G x)

instance portAtFintype (G : Network V E) [Fintype E] (x : V) :
    Fintype (PortAt G x) := by
  unfold PortAt
  infer_instance

/-- Vertices of the fixed port network. -/
def Port (G : Network V E) := Σ x, PortAt G x

instance portFintype (G : Network V E) [Fintype V] [Fintype E] :
    Fintype (Port G) := by
  unfold Port
  infer_instance

/-- The number of genuine ports at `x`. -/
def portSize (G : Network V E) [Fintype E] (x : V) : ℕ := Fintype.card (Incidence G x)

/-- Port-path labels at all old vertices. -/
def PathLabel (G : Network V E) [Fintype E] := Σ x, Fin (portSize G x)

instance pathLabelFintype (G : Network V E) [Fintype V] [Fintype E] :
    Fintype (PathLabel G) := by
  unfold PathLabel
  infer_instance

/-- Original labels and the new labels inside port paths. -/
def Label (G : Network V E) [Fintype E] := E ⊕ PathLabel G

instance labelFintype (G : Network V E) [Fintype V] [Fintype E] :
    Fintype (Label G) := by
  unfold Label
  infer_instance

/-- A chosen enumeration of the ports at each old vertex. -/
def portEquiv (G : Network V E) [Fintype E] (x : V) :
    Fin (portSize G x + 1) ≃ PortAt G x :=
  (Fintype.equivFinOfCardEq (by simp [PortAt, portSize])).symm

/-- The port at a specified position in its old vertex's path. -/
def portOfIndex (G : Network V E) [Fintype E] (x : V)
    (i : Fin (portSize G x + 1)) : Port G := ⟨x, portEquiv G x i⟩

/-- The position of a port in its old vertex's path. -/
def portIndex (G : Network V E) [Fintype E] (p : Port G) :
    Fin (portSize G p.1 + 1) := (portEquiv G p.1).symm p.2

@[simp] theorem portIndex_portOfIndex (G : Network V E) [Fintype E]
    (x : V) (i : Fin (portSize G x + 1)) : portIndex G (portOfIndex G x i) = i := by
  change (portEquiv G x).symm (portEquiv G x i) = i
  exact (portEquiv G x).symm_apply_apply i

/-- The original label carried by a port, if any. -/
def portOriginal (G : Network V E) (p : Port G) : Option E := p.2.map Subtype.val

/-- The source occurrence of an original label. -/
def sourcePort (G : Network V E) (e : E) : Port G :=
  ⟨G.src e, some ⟨e, Or.inl rfl⟩⟩

/-- The target occurrence of an original label. -/
def targetPort (G : Network V E) (e : E) : Port G :=
  ⟨G.dst e, some ⟨e, Or.inr rfl⟩⟩

/-- The source of a port-path edge. -/
def pathSource (G : Network V E) [Fintype E] (q : PathLabel G) : Port G :=
  portOfIndex G q.1 q.2.castSucc

/-- The target of a port-path edge. -/
def pathTarget (G : Network V E) [Fintype E] (q : PathLabel G) : Port G :=
  portOfIndex G q.1 q.2.succ

/-- The fixed incidence-port network. -/
def network (G : Network V E) [Fintype E] : Network (Port G) (Label G) where
  src
    | Sum.inl e => sourcePort G e
    | Sum.inr q => pathSource G q
  dst
    | Sum.inl e => targetPort G e
    | Sum.inr q => pathTarget G q
  loopless
    | Sum.inl e => by
        intro h
        exact G.loopless e (congrArg Sigma.fst h)
    | Sum.inr q => by
        intro h
        have hi := congrArg (fun p => (portIndex G p).val) h
        simp [pathSource, pathTarget] at hi

/-- Injection of all original labels into the port network. -/
def originalLabel (G : Network V E) [Fintype E] : E ↪ Label G :=
  ⟨Sum.inl, Sum.inl_injective⟩

theorem originalLabel_injective (G : Network V E) [Fintype E] :
    Function.Injective (originalLabel G) := (originalLabel G).injective

@[simp] theorem network_src_original (G : Network V E) [Fintype E] (e : E) :
    (network G).src (originalLabel G e) = sourcePort G e := rfl

@[simp] theorem network_dst_original (G : Network V E) [Fintype E] (e : E) :
    (network G).dst (originalLabel G e) = targetPort G e := rfl

/-- Exactly one original label is attached at each genuine incidence port,
and none is attached at an unused port. -/
theorem incident_original_iff_portOriginal (G : Network V E) [Fintype E]
    (e : E) (p : Port G) :
    LargeFugacity.Incident (network G) (Sum.inl e) p ↔ portOriginal G p = some e := by
  constructor
  · intro h
    rcases h with h | h
    · rw [← h]
      rfl
    · rw [← h]
      rfl
  · intro h
    rcases p with ⟨x, p⟩
    cases p with
    | none =>
        change (none : Option E) = some e at h
        contradiction
    | some a =>
        rcases a with ⟨f, hf⟩
        change some f = some e at h
        cases Option.some.inj h
        rcases hf with hs | hd
        · left
          cases hs
          rfl
        · right
          cases hd
          rfl

/-- The two distinguished labels remain distinct and retain their original
incidences. -/
theorem twoMarks_preserved (G : Network V E) [Fintype E] {e f : E} (hef : e ≠ f) :
    originalLabel G e ≠ originalLabel G f ∧
      Link (network G) (originalLabel G e) (sourcePort G e) (targetPort G e) ∧
      Link (network G) (originalLabel G f) (sourcePort G f) (targetPort G f) := by
  exact ⟨fun h => hef (originalLabel_injective G h), Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩

/-- The path edges belonging to one old vertex. -/
def portEdgesAt (G : Network V E) [Fintype E] (x : V) : Finset (Label G) :=
  Finset.univ.image (fun i : Fin (portSize G x) => Sum.inr ⟨x, i⟩)

/-- All newly introduced port-path edges. -/
def portEdges (G : Network V E) [Fintype V] [Fintype E] : Finset (Label G) :=
  Finset.univ.image (Sum.inr : PathLabel G → Label G)

/-- Consecutive ports, and hence every pair of ports at one old vertex, are
connected using precisely that old vertex's port edges. -/
theorem conn_port_subgraph_of_lt (G : Network V E) [Fintype E] (x : V)
    {i j : Fin (portSize G x + 1)} (hij : i < j) :
    Conn (network G) (portEdgesAt G x) (portOfIndex G x i) (portOfIndex G x j) := by
  let _ : IsTrans (Port G) (Conn (network G) (portEdgesAt G x)) :=
    ⟨fun _ _ _ h₁ h₂ => conn_trans (network G) h₁ h₂⟩
  have hsteps : ∀ k : Fin (portSize G x), Conn (network G) (portEdgesAt G x)
      (portOfIndex G x k.castSucc) (portOfIndex G x k.succ) := by
    intro k
    apply Relation.EqvGen.rel
    exact ⟨Sum.inr ⟨x, k⟩, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩,
      Or.inl ⟨rfl, rfl⟩⟩
  exact (Fin.liftFun_iff_succ (Conn (network G) (portEdgesAt G x))
    (f := portOfIndex G x)).mpr hsteps hij

/-- Exact connectivity of the port subgraph at each old vertex. -/
theorem conn_port_subgraph (G : Network V E) [Fintype E] (x : V) (a b : PortAt G x) :
    Conn (network G) (portEdgesAt G x) (⟨x, a⟩ : Port G) ⟨x, b⟩ := by
  let i := (portEquiv G x).symm a
  let j := (portEquiv G x).symm b
  have ha : portOfIndex G x i = (⟨x, a⟩ : Port G) := by
    simp [portOfIndex, i]; rfl
  have hb : portOfIndex G x j = (⟨x, b⟩ : Port G) := by
    simp [portOfIndex, j]; rfl
  rw [← ha, ← hb]
  rcases lt_trichotomy i j with hij | hij | hij
  · exact conn_port_subgraph_of_lt G x hij
  · simpa [hij] using conn_refl (network G) (portEdgesAt G x) (portOfIndex G x i)
  · exact conn_symm (network G) (conn_port_subgraph_of_lt G x hij)

private theorem pathSource_injective (G : Network V E) [Fintype E] :
    Function.Injective (pathSource G) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hxy : x = y := congrArg Sigma.fst h
  subst y
  have hij := congrArg (fun p => (portIndex G p).val) h
  simp [pathSource] at hij
  have : i = j := Fin.ext hij
  cases this
  rfl

private theorem pathTarget_injective (G : Network V E) [Fintype E] :
    Function.Injective (pathTarget G) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ h
  have hxy : x = y := congrArg Sigma.fst h
  subst y
  have hij := congrArg (fun p => (portIndex G p).val) h
  simp [pathTarget] at hij
  have : i = j := Fin.ext (by omega)
  cases this
  rfl

private theorem incident_original_unique (G : Network V E) [Fintype E]
    {e f : E} {p : Port G}
    (he : LargeFugacity.Incident (network G) (Sum.inl e) p)
    (hf : LargeFugacity.Incident (network G) (Sum.inl f) p) : e = f := by
  rw [incident_original_iff_portOriginal] at he hf
  exact Option.some.inj (he.symm.trans hf)

/-- Three possible ranks for a label incident to a fixed port: its original
label, its path predecessor, and its path successor. -/
def incidentRank (G : Network V E) [Fintype E] {p : Port G}
    (l : {l : Label G // LargeFugacity.Incident (network G) l p}) : Fin 3 :=
  match l.1 with
  | Sum.inl _ => 0
  | Sum.inr q => if pathTarget G q = p then 1 else 2

private theorem incidentRank_injective (G : Network V E) [Fintype E] {p : Port G} :
    Function.Injective (incidentRank G (p := p)) := by
  rintro ⟨e | q, he⟩ ⟨f | r, hf⟩ h
  · have hEF : e = f := incident_original_unique G he hf
    cases hEF
    rfl
  · simp [incidentRank] at h
    split_ifs at h <;> simp at h
  · simp [incidentRank] at h
    split_ifs at h <;> simp at h
  · have hqr : q = r := by
      by_cases hq : pathTarget G q = p <;> by_cases hr : pathTarget G r = p
      · exact pathTarget_injective G (hq.trans hr.symm)
      · simp [incidentRank, hq, hr] at h
      · simp [incidentRank, hq, hr] at h
      · apply pathSource_injective G
        exact (he.resolve_right hq).trans (hf.resolve_right hr).symm
    cases hqr
    rfl

/-- Every port has degree at most three: one original label and at most two
path labels. -/
theorem degree_le_three (G : Network V E) [Fintype V] [Fintype E] (p : Port G) :
    LargeFugacity.degree (network G) p ≤ 3 := by
  rw [LargeFugacity.degree, ← Fintype.card_subtype]
  simpa using Fintype.card_le_of_injective (incidentRank G (p := p))
    (incidentRank_injective G (p := p))

/-- Contract ports exactly when they have the same old-vertex provenance. -/
def sameVertexSetoid (G : Network V E) : Setoid (Port G) where
  r p q := p.1 = q.1
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The vertex type after contracting all port paths. -/
def ContractVertex (G : Network V E) := Quotient (sameVertexSetoid G)

/-- Image of a port in the contracted vertex type. -/
def contractPort (G : Network V E) (p : Port G) : ContractVertex G := Quotient.mk _ p

/-- The designated unused port at any old vertex. -/
def unusedPort (G : Network V E) (x : V) : Port G := ⟨x, none⟩

/-- The contracted vertices are exactly the original vertices, including
isolated vertices. -/
def contractVertexEquiv (G : Network V E) : ContractVertex G ≃ V where
  toFun := Quotient.lift Sigma.fst (fun _ _ h => h)
  invFun x := contractPort G (unusedPort G x)
  left_inv q := Quotient.inductionOn q (fun _p => Quotient.sound rfl)
  right_inv _ := rfl

/-- Connectivity through all port edges identifies precisely the ports with
the same old-vertex provenance. -/
theorem contractPort_eq_iff_conn_portEdges (G : Network V E) [Fintype V] [Fintype E]
    (p q : Port G) :
    contractPort G p = contractPort G q ↔ Conn (network G) (portEdges G) p q := by
  constructor
  · intro h
    have hpq : p.1 = q.1 := Quotient.exact h
    rcases p with ⟨x, a⟩
    rcases q with ⟨y, b⟩
    change x = y at hpq
    subst y
    apply conn_mono (network G) (F := portEdgesAt G x) (F' := portEdges G)
    · intro l hl
      rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨x, i⟩, Finset.mem_univ _, rfl⟩
    · exact conn_port_subgraph G x a b
  · intro h
    apply Quotient.sound
    induction h with
    | rel a b h =>
        obtain ⟨l, hl, hlink⟩ := h
        unfold portEdges at hl
        rcases Finset.mem_image.mp hl with ⟨r, _, rfl⟩
        rcases hlink with ⟨hs, hd⟩ | ⟨hs, hd⟩
        · rw [← hs, ← hd]
          rfl
        · rw [← hs, ← hd]
          rfl
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Contracting all port edges leaves precisely the original labels. -/
def contractedNetwork (G : Network V E) : Network (ContractVertex G) E where
  src e := contractPort G (sourcePort G e)
  dst e := contractPort G (targetPort G e)
  loopless e h := G.loopless e (congrArg (contractVertexEquiv G) h)

/-- An equivalence of labelled networks preserving both endpoint maps. -/
structure LabelledNetworkEquiv {V E W F : Type}
    (G : Network V E) (H : Network W F) where
  vertex : V ≃ W
  label : E ≃ F
  source (e : E) : vertex (G.src e) = H.src (label e)
  target (e : E) : vertex (G.dst e) = H.dst (label e)

/-- After contraction, the original labelled network is recovered exactly. -/
def contraction_recovers_original (G : Network V E) :
    LabelledNetworkEquiv (contractedNetwork G) G where
  vertex := contractVertexEquiv G
  label := Equiv.refl E
  source _ := rfl
  target _ := rfl

end LargeFugacity.PortNetwork
