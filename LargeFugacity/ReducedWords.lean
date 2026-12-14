module

public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Equiv.Basic

/-!
# Reduced words and the bounded matching action

For the proof of Lemma 6.2 (`lem:aux`), a reduced word is a list with no
adjacent equal letters.  The type `ReducedWord α g` imposes the additional
bound `g` on its length.  Right multiplication by a letter cancels a final
equal letter, appends otherwise when possible, and fixes words of length `g`.
-/

@[expose] public section

namespace LargeFugacity.ReducedWords

universe u

/-- A word over `α` with no adjacent equal letters and length at most `g`. -/
structure ReducedWord (α : Type u) (g : ℕ) where
  toList : List α
  isReduced : toList.IsChain (· ≠ ·)
  length_le : toList.length ≤ g

namespace ReducedWord

variable {α : Type u} {g : ℕ}

/-- Extensionality for reduced words. -/
@[ext] theorem ext {w v : ReducedWord α g} (h : w.toList = v.toList) : w = v := by
  cases w
  cases v
  cases h
  rfl

/-- The empty reduced word. -/
def empty : ReducedWord α g := ⟨[], by simp, Nat.zero_le g⟩

@[simp] theorem empty_toList : (empty : ReducedWord α g).toList = [] := rfl

/-- Package a list with the two defining properties of a bounded reduced word. -/
def ofList (l : List α) (hr : l.IsChain (· ≠ ·)) (hl : l.length ≤ g) :
    ReducedWord α g := ⟨l, hr, hl⟩

@[simp] theorem ofList_toList (l : List α) (hr : l.IsChain (· ≠ ·))
    (hl : l.length ≤ g) : (ofList l hr hl).toList = l := rfl

/-- A one-letter reduced word, available when the length bound is positive. -/
def singleton (a : α) (hg : 0 < g) : ReducedWord α g :=
  ofList [a] (by simp) hg

@[simp] theorem singleton_toList (a : α) (hg : 0 < g) :
    (singleton (g := g) a hg).toList = [a] := rfl

end ReducedWord

open ReducedWord

/-- Encode a bounded word as a vector indexed by its length. -/
def encode {α : Type u} {g : ℕ} (w : ReducedWord α g) :
    Σ n : Fin (g + 1), List.Vector α n.val :=
  ⟨⟨w.toList.length, Nat.lt_succ_of_le w.length_le⟩, ⟨w.toList, rfl⟩⟩

/-- The length-indexed vector encoding is injective. -/
theorem encode_injective {α : Type u} {g : ℕ} :
    Function.Injective (@encode α g) := by
  intro w v h
  apply ReducedWord.ext
  exact congrArg (fun x : Σ n : Fin (g + 1), List.Vector α n.val => x.2.1) h

/-- There are finitely many reduced words over a finite alphabet and a fixed length bound. -/
noncomputable instance {α : Type u} [Fintype α] (g : ℕ) :
    Fintype (ReducedWord α g) := by
  classical
  exact Fintype.ofInjective encode encode_injective

/-- Append a letter, or cancel a final equal letter, fixing length-`g` overflow. -/
def appendCancel {α : Type u} [DecidableEq α] (g : ℕ) (a : α) (l : List α) : List α :=
  if l.getLast? = some a then l.dropLast
  else if l.length < g then l ++ [a]
  else l

private theorem getLast?_ne_of_isChain_concat {α : Type u} {l : List α} {a : α}
    (h : (l ++ [a]).IsChain (· ≠ ·)) : l.getLast? ≠ some a := by
  intro hl
  have hr := (List.isChain_append.mp h).2.2 a (by simp [Option.mem_def, hl]) a (by simp)
  exact hr rfl

theorem isChain_appendCancel {α : Type u} [DecidableEq α] {g : ℕ} (a : α)
    {l : List α} (h : l.IsChain (· ≠ ·)) :
    (appendCancel g a l).IsChain (· ≠ ·) := by
  unfold appendCancel
  split_ifs with hlast hlen
  · exact h.dropLast
  · apply h.append (by simp)
    intro x hx y hy
    simp only [List.head?_singleton, Option.mem_some_iff] at hy
    subst y
    have hx' : l.getLast? = some x := by simpa [Option.mem_def] using hx
    intro hxa
    subst a
    exact hlast hx'
  · exact h

theorem length_appendCancel_le {α : Type u} [DecidableEq α] {g : ℕ} (a : α)
    {l : List α} (h : l.length ≤ g) : (appendCancel g a l).length ≤ g := by
  unfold appendCancel
  split_ifs with hlast hlt
  · simp only [List.length_dropLast]
    omega
  · simp only [List.length_append, List.length_singleton]
    omega
  · exact h

/-- The append/cancel operation on bounded reduced words. -/
def appendCancelWord {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    ReducedWord α g → ReducedWord α g := fun w =>
  ⟨appendCancel g a w.toList, isChain_appendCancel a w.isReduced,
    length_appendCancel_le a w.length_le⟩

@[simp] theorem appendCancelWord_toList {α : Type u} [DecidableEq α] (g : ℕ) (a : α)
    (w : ReducedWord α g) : (appendCancelWord g a w).toList = appendCancel g a w.toList := rfl

private theorem appendCancel_appendCancel {α : Type u} [DecidableEq α] (g : ℕ) (a : α)
    (l : List α) (hr : l.IsChain (· ≠ ·)) (hl : l.length ≤ g) :
    appendCancel g a (appendCancel g a l) = l := by
  induction l using List.reverseRecOn with
  | nil =>
      by_cases hg : 0 < g <;> simp [appendCancel, hg]
  | append_singleton l b ih =>
      clear ih
      by_cases hba : b = a
      · subst b
        have hlast := getLast?_ne_of_isChain_concat hr
        have hlt : l.length < g := by
          simp only [List.length_append, List.length_singleton] at hl
          omega
        simp [appendCancel, hlast, hlt]
      · by_cases hlt : (l ++ [b]).length < g
        · have hlt' : l.length + 1 < g := by simpa using hlt
          simp [appendCancel, hba, hlt']
        · have hlt' : ¬l.length + 1 < g := by simpa using hlt
          simp [appendCancel, hba, hlt']

/-- Every letter defines an involutive endomorphism of the bounded reduced words. -/
theorem appendCancelWord_involutive {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    Function.Involutive (appendCancelWord g a) := by
  intro w
  apply ReducedWord.ext
  exact appendCancel_appendCancel g a w.toList w.isReduced w.length_le

/-- The permutation of bounded reduced words induced by a letter. -/
def appendCancelPerm {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    Equiv.Perm (ReducedWord α g) :=
  (appendCancelWord_involutive g a).toPerm (appendCancelWord g a)

@[simp] theorem appendCancelPerm_apply {α : Type u} [DecidableEq α] (g : ℕ) (a : α)
    (w : ReducedWord α g) : appendCancelPerm g a w = appendCancelWord g a w := rfl

/-- `appendCancelPerm g a` has order dividing two. -/
theorem appendCancelPerm_involutive {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    Function.Involutive (appendCancelPerm g a) :=
  appendCancelWord_involutive g a

/-- Product of generator permutations, with letters acting from left to right. -/
def wordPerm {α : Type u} [DecidableEq α] (g : ℕ) (l : List α) :
    Equiv.Perm (ReducedWord α g) :=
  l.foldl (fun p a => appendCancelPerm g a * p) 1

@[simp] theorem wordPerm_nil {α : Type u} [DecidableEq α] (g : ℕ) :
    wordPerm g ([] : List α) = 1 := rfl

@[simp] theorem wordPerm_concat {α : Type u} [DecidableEq α] (g : ℕ) (l : List α) (a : α) :
    wordPerm g (l ++ [a]) = appendCancelPerm g a * wordPerm g l := by
  simp [wordPerm]

/-- Evaluating a reduced word at the empty word recovers the word.  The order of
permutation multiplication is essential in this statement and its proof. -/
theorem wordPerm_apply_empty {α : Type u} [DecidableEq α] (g : ℕ)
    (l : List α) (hr : l.IsChain (· ≠ ·)) (hl : l.length ≤ g) :
    wordPerm g l (empty : ReducedWord α g) = ofList l hr hl := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
      have hrl : l.IsChain (· ≠ ·) := hr.left_of_append
      have hll : l.length ≤ g := by
        simp only [List.length_append, List.length_singleton] at hl
        omega
      have hlast := getLast?_ne_of_isChain_concat hr
      have hlt : l.length < g := by
        simp only [List.length_append, List.length_singleton] at hl
        omega
      rw [wordPerm_concat, Equiv.Perm.mul_apply, ih hrl hll]
      apply ReducedWord.ext
      simp [appendCancelWord, appendCancel, hlast, hlt]

/-- The matching action of a nonempty bounded reduced word moves the empty word. -/
theorem moves_empty_of_nonempty {α : Type u} [DecidableEq α] {g : ℕ}
    (w : ReducedWord α g) (hw : w.toList ≠ []) :
    wordPerm g w.toList (empty : ReducedWord α g) ≠ empty := by
  have heval : wordPerm g w.toList (empty : ReducedWord α g) = w := by
    apply ReducedWord.ext
    exact congrArg ReducedWord.toList (wordPerm_apply_empty g w.toList w.isReduced w.length_le)
  intro hfix
  have hwe : w = empty := heval.symm.trans hfix
  exact hw (congrArg ReducedWord.toList hwe)

/-- The three Cayley generators, indexed by `Fin 3` in the intended application. -/
def generator {α : Type u} [DecidableEq α] (g : ℕ) (a : α) : Equiv.Perm (ReducedWord α g) :=
  appendCancelPerm g a

/-- Each generator is an involution. -/
theorem generator_involutive {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    Function.Involutive (generator g a) :=
  appendCancelPerm_involutive g a

/-- A generator moves the empty word to its singleton word. -/
theorem generator_apply_empty {α : Type u} [DecidableEq α] {g : ℕ} (hg : 0 < g) (a : α) :
    generator g a (empty : ReducedWord α g) = singleton a hg := by
  apply ReducedWord.ext
  simp [generator, appendCancelWord, appendCancel, hg]

/-- For positive length bounds, no generator is the identity permutation. -/
theorem generator_ne_one {α : Type u} [DecidableEq α] {g : ℕ} (hg : 0 < g) (a : α) :
    generator g a ≠ 1 := by
  intro h
  have happ := congrArg (fun p : Equiv.Perm (ReducedWord α g) => (p empty).toList) h
  rw [generator_apply_empty hg a] at happ
  simp at happ

/-- For positive length bounds, different letters give different generators. -/
theorem generator_injective {α : Type u} [DecidableEq α] {g : ℕ} (hg : 0 < g) :
    Function.Injective (generator (α := α) g) := by
  intro a b h
  have happ := congrArg (fun p : Equiv.Perm (ReducedWord α g) => (p empty).toList) h
  rw [generator_apply_empty hg a, generator_apply_empty hg b] at happ
  simp at happ
  exact happ

/-- Distinct letters index distinct nonidentity involutions. -/
theorem generator_ne_generator {α : Type u} [DecidableEq α] {g : ℕ} (hg : 0 < g)
    {a b : α} (hab : a ≠ b) : generator g a ≠ generator g b := by
  intro h
  exact hab (generator_injective hg h)


/-- Squaring a generator gives the identity permutation. -/
theorem generator_mul_self {α : Type u} [DecidableEq α] (g : ℕ) (a : α) :
    generator g a * generator g a = 1 := by
  apply Equiv.ext
  intro w
  exact generator_involutive g a w

/-- The parity group in its multiplicative wrapper. -/
abbrev Parity := Multiplicative (ZMod 2)

/-- The nontrivial parity element. -/
def oddParity : Parity := Multiplicative.ofAdd 1

/-- Parity of a natural number. -/
def parityOfNat (n : ℕ) : Parity := Multiplicative.ofAdd (n : ZMod 2)

/-- The ambient group for the matching construction. -/
abbrev MatchingGroup (g : ℕ) := Equiv.Perm (ReducedWord (Fin 3) g) × Parity

/-- A matching generator paired with odd parity. -/
def pairedGenerator (g : ℕ) (a : Fin 3) : MatchingGroup g :=
  (generator g a, oddParity)

/-- Every paired generator has square one. -/
theorem pairedGenerator_mul_self (g : ℕ) (a : Fin 3) :
    pairedGenerator g a * pairedGenerator g a = 1 := by
  apply Prod.ext
  · exact generator_mul_self g a
  · change oddParity * oddParity = 1
    decide

/-- Every paired generator is an involution. -/
theorem pairedGenerator_involutive (g : ℕ) (a : Fin 3) :
    Function.Involutive (pairedGenerator g a * ·) := by
  intro x
  change pairedGenerator g a * (pairedGenerator g a * x) = x
  rw [← mul_assoc, pairedGenerator_mul_self, one_mul]

/-- The odd coordinate prevents a paired generator from being the identity, including at `g = 0`. -/
theorem pairedGenerator_ne_one (g : ℕ) (a : Fin 3) : pairedGenerator g a ≠ 1 := by
  intro h
  have hp := congrArg (Multiplicative.toAdd ∘ Prod.snd) h
  exact one_ne_zero hp

/-- Different letters give different paired generators for every positive `g`. -/
theorem pairedGenerator_injective {g : ℕ} (hg : 0 < g) :
    Function.Injective (pairedGenerator g) := by
  intro a b h
  apply generator_injective hg
  exact congrArg Prod.fst h

/-- Distinct letters give distinct paired nonidentity involutions. -/
theorem pairedGenerator_ne_pairedGenerator {g : ℕ} (hg : 0 < g) {a b : Fin 3}
    (hab : a ≠ b) : pairedGenerator g a ≠ pairedGenerator g b := by
  intro h
  exact hab (pairedGenerator_injective hg h)

/-- Left-to-right product in the permutation group times the parity group. -/
def pairedWordPerm (g : ℕ) (l : List (Fin 3)) : MatchingGroup g :=
  l.foldl (fun p a => pairedGenerator g a * p) 1

@[simp] theorem pairedWordPerm_nil (g : ℕ) : pairedWordPerm g [] = 1 := rfl

@[simp] theorem pairedWordPerm_concat (g : ℕ) (l : List (Fin 3)) (a : Fin 3) :
    pairedWordPerm g (l ++ [a]) = pairedGenerator g a * pairedWordPerm g l := by
  simp [pairedWordPerm]

/-- The first coordinate of `pairedWordPerm` is the matching permutation. -/
theorem pairedWordPerm_fst (g : ℕ) (l : List (Fin 3)) :
    (pairedWordPerm g l).1 = wordPerm g l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
      rw [pairedWordPerm_concat, wordPerm_concat]
      change generator g a * (pairedWordPerm g l).1 = appendCancelPerm g a * wordPerm g l
      rw [ih]
      rfl

/-- The second coordinate of `pairedWordPerm` is the length parity. -/
theorem pairedWordPerm_snd (g : ℕ) (l : List (Fin 3)) :
    (pairedWordPerm g l).2 = parityOfNat l.length := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
      rw [pairedWordPerm_concat]
      change oddParity * (pairedWordPerm g l).2 = parityOfNat (l ++ [a]).length
      rw [ih, mul_comm]
      simp [oddParity, parityOfNat]

/-- The combined word/parity action evaluates a reduced word at the identity basepoint. -/
theorem pairedWordPerm_eq_word_and_parity (g : ℕ) (l : List (Fin 3))
    (hr : l.IsChain (· ≠ ·)) (hl : l.length ≤ g) :
    ((pairedWordPerm g l).1 (empty : ReducedWord (Fin 3) g), (pairedWordPerm g l).2) =
      (ofList l hr hl, parityOfNat l.length) := by
  apply Prod.ext
  · rw [pairedWordPerm_fst]
    exact wordPerm_apply_empty g l hr hl
  · exact pairedWordPerm_snd g l

/-- The first coordinate evaluates a reduced word at the empty word. -/
theorem pairedWordPerm_fst_apply_empty (g : ℕ) (l : List (Fin 3))
    (hr : l.IsChain (· ≠ ·)) (hl : l.length ≤ g) :
    (pairedWordPerm g l).1 (empty : ReducedWord (Fin 3) g) = ofList l hr hl := by
  rw [pairedWordPerm_fst]
  exact wordPerm_apply_empty g l hr hl

/-- A nonempty bounded reduced word gives a nonidentity element of the parity product. -/
theorem paired_ne_one_of_nonempty {g : ℕ} (w : ReducedWord (Fin 3) g)
    (hw : w.toList ≠ []) : pairedWordPerm g w.toList ≠ 1 := by
  intro hfix
  apply moves_empty_of_nonempty w hw
  have hp := congrArg (fun p : MatchingGroup g => p.1 empty) hfix
  change wordPerm g w.toList empty = empty
  simpa [pairedWordPerm_fst] using hp

end LargeFugacity.ReducedWords
