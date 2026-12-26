module

public import Mathlib
public import BladeProofs.BorrowExecution
public import BladeProofs.BorrowLoop

/-!
# BladeBorrowScope.v

Range-loop correspondence with fresh lexical locals. A loop can change `Live` even when the dirty
set is unchanged. Only a borrower used before a dominating bind has to be live at entry.

Encoding: the Rocq binder `prefix` of `scoped_range_elimination` is `pre` (`prefix` is a Lean
keyword); `Nat.eqb`, `Bool.eqb` are `==`; `forallb` is `List.all`.
-/

@[expose] public section

namespace Blade.BorrowScope

open Blade.BorrowExecution Blade.BorrowLoop
open Blade.Materialization (descriptor)

section Scope

variable {V X : Type} (reads : ℕ → footprint)

def defines (p : code V X) (b : ℕ) : Bool :=
  match p with
  | .Bind a => b == a
  | .Seq l r => defines l b || defines r b
  | .Branch _ l r => defines l b && defines r b
  | _ => false

def needs (p : code V X) (b : ℕ) : Bool :=
  match p with
  | .Use a _ | .Snapshot a => b == a
  | .Seq l r => needs l b || (!defines l b && needs r b)
  | .Branch _ l r => needs l b || needs r b
  | _ => false

def «scoped» (d : facts) (p : code V X) : Prop := ∀ b, needs p b = true → d b ≠ Off

/-- BladeBorrowScope.v `defined_forgets`. -/
theorem defined_forgets (p : code V X) (b : ℕ) (s t : status) (H : defines p b = true) :
    step reads b p s = step reads b p t := by
  induction p generalizing s t with
  | Bind a =>
    simp only [defines, beq_iff_eq] at H
    subst H
    simp [step]
  | Seq l r ihl ihr =>
    simp only [defines, Bool.or_eq_true] at H
    simp only [step]
    rcases H with L | R
    · rw [ihl s t L]
    · exact ihr _ _ R
  | Branch c l r ihl ihr =>
    simp only [defines, Bool.and_eq_true] at H
    simp only [step, ihl s t H.1, ihr s t H.2]
  | _ => simp [defines] at H

/-- Helper (not a Rocq result): a borrower below a usable one is usable. -/
theorem below_usable (f d : facts) (a : ℕ) (h : below (f a) (d a)) (hu : usable d a = true) :
    usable f a = true := by
  unfold usable at hu ⊢
  generalize f a = x at h ⊢
  generalize d a = y at h hu
  cases x <;> cases y <;> simp_all [below]

/-- BladeBorrowScope.v `replay_scoped`. -/
theorem replay_scoped (p : code V X) (d e f : facts) (H : check reads p d = some e)
    (A : ∀ b, needs p b = true → below (f b) (d b)) : ∃ g, check reads p f = some g := by
  induction p generalizing d e f with
  | Use a x =>
    have Aa := A a (by simp [needs])
    simp only [check] at H ⊢
    cases U : usable d a with
    | false => simp [U] at H
    | true => simp [below_usable f d a Aa U]
  | Snapshot a =>
    have Aa := A a (by simp [needs])
    simp only [check] at H ⊢
    cases U : usable d a with
    | false => simp [U] at H
    | true => simp [below_usable f d a Aa U]
  | Seq l r ihl ihr =>
    simp only [check] at H ⊢
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      simp only [L] at H
      obtain ⟨n, N⟩ := ihl d m f L (fun b B => A b (by simp [needs, B]))
      simp only [N]
      refine ihr m e n H ?_
      intro b B
      rw [projected reads l f n N b, projected reads l d m L b]
      cases D : defines l b with
      | true =>
        rw [defined_forgets reads l b (f b) (d b) D]
        generalize step reads b l (d b) = z
        cases z <;> simp [below]
      | false =>
        apply monotone
        apply A
        simp [needs, D, B]
  | Branch c l r ihl ihr =>
    simp only [check] at H ⊢
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      cases R : check reads r d with
      | none => simp [L, R] at H
      | some n =>
        obtain ⟨x, P⟩ := ihl d m f L (fun b B => A b (by simp [needs, B]))
        obtain ⟨y, Q⟩ := ihr d n f R (fun b B => A b (by simp [needs, B]))
        simp only [P, Q]
        exact ⟨_, rfl⟩
  | _ => exact ⟨_, rfl⟩

def outer (d a b : facts) : Prop := ∀ i, d i ≠ Off → a i = b i

/-- BladeBorrowScope.v `scoped_pass`. -/
theorem scoped_pass (p : code V X) (d e a : facts) (S : «scoped» d p)
    (H : check reads p e ≠ none) (E : outer d e a) : ∃ b, check reads p a = some b := by
  cases C : check reads p e with
  | none => exact absurd C H
  | some f =>
    apply replay_scoped reads p e f a C
    intro i N
    rw [← E i (S i N)]
    generalize e i = z
    cases z <;> simp [below]

/-- The exact predicate of `IRForRange`. A pass which would hit is represented by `none`. Equal
dirty domains skip the second pass. -/
def range_ok (p : code V X) (d e f : facts) : Prop :=
  check reads p d = some e ∧
    ((same_dirty d e ∧ f = e) ∨ (¬ same_dirty d e ∧ check reads p e = some f))

/-- BladeBorrowScope.v `next_pass`. -/
theorem next_pass (p : code V X) (d e f : facts) (S : «scoped» d p)
    (R : range_ok reads p d e f) : check reads p e ≠ none := by
  obtain ⟨H, ⟨D, _⟩ | ⟨_, K⟩⟩ := R
  · have E : outer d d e := by
      intro b L
      have Db := D b
      have U : e b ≠ Off := by
        rw [projected reads p d e H b]
        exact stays_live reads b p _ L
      cases hd : d b <;> cases he : e b <;> simp_all
    obtain ⟨g, G⟩ := scoped_pass reads p d d e S (by rw [H]; simp) E
    rw [G]; simp
  · rw [K]; simp

/-- BladeBorrowScope.v `unroll_outer`. -/
theorem unroll_outer (p : code V X) (d e : facts) (S : «scoped» d p)
    (H : check reads p d = some e) (K : check reads p e ≠ none) (paths : List (ℕ → Bool))
    (a : facts) (E : outer d e a) :
    ∃ b, check reads (unroll p paths) a = some b ∧ outer d e b := by
  induction paths generalizing a with
  | nil => exact ⟨a, rfl, E⟩
  | cons path paths ih =>
    obtain ⟨b, C⟩ := scoped_pass reads p d e a S K E
    simp only [unroll, check, check_choose, C]
    apply ih
    intro i L
    rw [projected reads p a b C i, ← E i L, projected reads p d e H i]
    exact (live_fixed reads i p (d i) L).symm

/-- BladeBorrowScope.v `join_covers`. -/
theorem join_covers (a b c : status) :
    below a (join_one a (join_one b c)) ∧ below b (join_one a (join_one b c)) := by
  cases a <;> cases b <;> cases c <;> simp [below, join_one]

/-- BladeBorrowScope.v `range_continuation`. An arbitrary continuation may read any outer
borrower and introduce its own locals. It may not observe a previous iteration's private locals
without binding them. -/
theorem range_continuation (p : code V X) (d e f : facts) (tail : code V X) (g : facts)
    (S : «scoped» d p) (T : «scoped» d tail) (R : range_ok reads p d e f)
    (K : check reads tail (join d (join e f)) = some g) (paths : List (ℕ → Bool)) :
    ∃ h, check reads (Seq (unroll p paths) tail) d = some h := by
  have U := next_pass reads p d e f S R
  obtain ⟨H, _⟩ := R
  cases paths with
  | nil =>
    simp only [unroll, check]
    apply replay_scoped reads tail _ g d K
    intro b _
    exact (join_covers (d b) (e b) (f b)).1
  | cons path paths =>
    obtain ⟨a, C, E⟩ := unroll_outer reads p d e S H U paths e (fun _ _ => rfl)
    simp only [unroll, check, check_choose, H, C]
    apply replay_scoped reads tail _ g a K
    intro b N
    rw [← E b (T b N)]
    exact (join_covers (d b) (e b) (f b)).2

/-- BladeBorrowScope.v `scoped_range_elimination`. -/
theorem scoped_range_elimination (zero : V) (layout : ℕ → descriptor X V)
    (cell : ℕ → (ℕ → V) → ℕ → V)
    (E : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (pre p : code V X) (d e f : facts) (tail : code V X) (g : facts)
    (P : check reads pre empty = some d) (S : «scoped» d p) (T : «scoped» d tail)
    (R : range_ok reads p d e f) (K : check reads tail (join d (join e f)) = some g)
    (paths : List (ℕ → Bool)) (m : ℕ → V) (left right : ℕ → Bool) :
    let prog := Seq pre (Seq (unroll p paths) tail)
    visible_state (run zero layout reads cell left prog (initial m)) =
      visible_state (run zero layout reads cell right prog (initial m)) := by
  intro prog
  obtain ⟨h, C⟩ := range_continuation reads p d e f tail g S T R K paths
  apply borrow_elimination zero layout reads cell E prog m h
  rw [show check reads prog empty =
      (match check reads pre empty with
        | some e => check reads (Seq (unroll p paths) tail) e
        | none => none) from rfl, P]
  exact C

end Scope

/-! Executable decision on a finite universe of borrower IDs. Only `Bind` can introduce a
previously absent ID. -/
section Decision

variable {V X : Type} (reads : ℕ → footprint)

def binders (p : code V X) : List ℕ :=
  match p with
  | .Bind b => [b]
  | .Seq l r | .Branch _ l r => binders l ++ binders r
  | _ => []

/-- BladeBorrowScope.v `off_unchanged`. -/
theorem off_unchanged (p : code V X) (b : ℕ) (H : b ∉ binders p) :
    step reads b p Off = Off := by
  induction p with
  | Bind a => simp only [binders, List.mem_singleton] at H; simp [step, H]
  | Seq l r ihl ihr =>
    simp only [binders, List.mem_append, not_or] at H
    simp only [step, ihl H.1, ihr H.2]
  | Branch c l r ihl ihr =>
    simp only [binders, List.mem_append, not_or] at H
    simp [step, ihl H.1, ihr H.2, join_one]
  | _ => rfl

def dirty_bit (s : status) : Bool :=
  match s with
  | Dirty => true
  | _ => false

def shortcut_test (domain : List ℕ) (d e : facts) : Bool :=
  domain.all (fun b => dirty_bit (d b) == dirty_bit (e b))

def decide_range (domain : List ℕ) (p : code V X) (d : facts) : Option facts :=
  match check reads p d with
  | none => none
  | some e =>
    let last := if shortcut_test domain d e then some e else check reads p e
    match last with
    | some f => some (join d (join e f))
    | none => none

/-- BladeBorrowScope.v `shortcut_test_spec`. -/
theorem shortcut_test_spec (domain : List ℕ) (p : code V X) (d e : facts)
    (H : check reads p d = some e) (S : ∀ b, b ∉ domain → d b = Off ∧ b ∉ binders p) :
    shortcut_test domain d e = true ↔ same_dirty d e := by
  unfold shortcut_test same_dirty
  rw [List.all_eq_true]
  constructor
  · intro L b
    by_cases I : b ∈ domain
    · have hb := L b I
      cases hd : d b <;> cases he : e b <;> simp_all [dirty_bit]
    · obtain ⟨D, B⟩ := S b I
      rw [projected reads p d e H b, D, off_unchanged reads p b B]
  · intro A b _
    have hb := A b
    cases hd : d b <;> cases he : e b <;> simp_all [dirty_bit]

/-- BladeBorrowScope.v `decision_exact`. -/
theorem decision_exact (domain : List ℕ) (p : code V X) (d out : facts)
    (S : ∀ b, b ∉ domain → d b = Off ∧ b ∉ binders p) :
    decide_range reads domain p d = some out ↔
      ∃ e f, range_ok reads p d e f ∧ out = join d (join e f) := by
  unfold decide_range range_ok
  cases H : check reads p d with
  | none => simp
  | some e =>
    have A := shortcut_test_spec reads domain p d e H S
    show (match (if shortcut_test domain d e then some e else check reads p e) with
      | some f => some (join d (join e f))
      | none => none) = some out ↔ _
    cases T : shortcut_test domain d e with
    | true =>
      have sd : same_dirty d e := A.mp T
      simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro E
        exact ⟨e, e, ⟨rfl, Or.inl ⟨sd, rfl⟩⟩, E.symm⟩
      · rintro ⟨x, y, ⟨E, K⟩, R⟩
        subst E
        rcases K with ⟨_, rfl⟩ | ⟨N, _⟩
        · exact R.symm
        · exact absurd sd N
    | false =>
      have nsd : ¬ same_dirty d e := fun h => by simp [A.mpr h] at T
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases K : check reads p e with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨x, y, ⟨E, K'⟩, R⟩
        cases E
        rcases K' with ⟨D, _⟩ | ⟨_, K'⟩
        · exact nsd D
        · rw [K] at K'; cases K'
      | some f =>
        simp only [Option.some.injEq]
        constructor
        · intro E
          exact ⟨e, f, ⟨rfl, Or.inr ⟨nsd, K⟩⟩, E.symm⟩
        · rintro ⟨x, y, ⟨E, K'⟩, R⟩
          subst E
          rcases K' with ⟨D, _⟩ | ⟨_, K'⟩
          · exact absurd D nsd
          · rw [K] at K'
            cases K'
            exact R.symm

end Decision

end Blade.BorrowScope
