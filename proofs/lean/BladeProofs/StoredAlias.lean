module

public import Mathlib
public import BladeProofs.BorrowIR
public import BladeProofs.BorrowExecution

/-!
# BladeStoredAlias.v

`TypeCheck.storedAliasWriteProof` on one module with unique names. Each row has a unique key,
even a statement with no bound name. Edges point from a declaration to the top-level declarations
it references. `hazard` is the assigns-or-foreign bit. A row here has at most one binder. Seeding
a call also includes its backward reach.

Encoding: Rocq's `nat * nat * nat` is `(ℕ × ℕ) × ℕ`; `Forall P events` is `∀ e ∈ events, P e`;
the section parameter `writes` and hypothesis `coverage` are explicit arguments.
-/

@[expose] public section

namespace Blade.StoredAlias

open Blade.BorrowIR Blade.BorrowExecution

section Stored

variable (rows : List ℕ) (dependencies : edges) (hazard : ℕ → Bool) (root : ℕ) (via_call : Bool)
  (seeds : List ℕ)

def users : edges := reverse_on rows dependencies
def back : List ℕ := if via_call then close dependencies [root] rows.length else []
def members : List ℕ :=
  close (users rows dependencies) (seeds ++ back rows dependencies root via_call) rows.length
def writers : List ℕ := close (users rows dependencies) (rows.filter hazard) rows.length
def touches (d : ℕ) : Bool :=
  (dependencies d).any (fun r => member r (members rows dependencies root via_call seeds))
def offender (d : ℕ) : Bool :=
  (member d (back rows dependencies root via_call) ||
      touches rows dependencies root via_call seeds d) &&
    member d (writers rows dependencies hazard)
def accepts_alias (imported : Bool) : Bool :=
  !imported &&
    (if via_call then closed dependencies (back rows dependencies root via_call) else true) &&
    closed (users rows dependencies) (members rows dependencies root via_call seeds) &&
    closed (users rows dependencies) (writers rows dependencies hazard) &&
    !(rows.any (offender rows dependencies hazard root via_call seeds))

def in_reach (d : ℕ) : Prop := via_call = true ∧ reaches dependencies [root] d
def in_class (x : ℕ) : Prop :=
  reaches (users rows dependencies) (seeds ++ back rows dependencies root via_call) x
def may_write (d : ℕ) : Prop := reaches (users rows dependencies) (rows.filter hazard) d

/-- BladeStoredAlias.v `backward_complete`. -/
theorem backward_complete (d : ℕ)
    (H : (if via_call then closed dependencies (back rows dependencies root via_call)
      else true) = true) :
    d ∈ back rows dependencies root via_call ↔ in_reach dependencies root via_call d := by
  unfold back in_reach at *
  cases via_call with
  | true =>
    simp only [↓reduceIte] at H ⊢
    rw [worklist_exact _ _ _ H]
    simp
  | false => simp

/-- BladeStoredAlias.v `alias_criterion`. -/
theorem alias_criterion (imported : Bool)
    (H : accepts_alias rows dependencies hazard root via_call seeds imported = true) :
    imported = false ∧
      ∀ d, d ∈ rows → may_write rows dependencies hazard d →
        ¬ in_reach dependencies root via_call d ∧
          ∀ x, x ∈ dependencies d → ¬ in_class rows dependencies root via_call seeds x := by
  unfold accepts_alias at H
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at H
  obtain ⟨⟨⟨⟨I, B⟩, M⟩, W⟩, N⟩ := H
  refine ⟨I, ?_⟩
  intro d D R
  have O : offender rows dependencies hazard root via_call seeds d = false := by
    rw [List.any_eq_false] at N
    simpa using N d D
  have U : member d (writers rows dependencies hazard) = true :=
    (member_iff _ _).mpr ((worklist_exact _ _ _ W d).mpr R)
  unfold offender at O
  rw [U, Bool.and_true, Bool.or_eq_false_iff] at O
  obtain ⟨L, F⟩ := O
  constructor
  · intro P
    have h := (member_iff _ _).mpr ((backward_complete rows dependencies root via_call d B).mpr P)
    rw [L] at h
    exact Bool.noConfusion h
  · intro x X C
    have T : touches rows dependencies root via_call seeds d = true := by
      unfold touches
      rw [List.any_eq_true]
      exact ⟨x, X, (member_iff _ _).mpr ((worklist_exact _ _ _ M x).mpr C)⟩
    rw [F] at T
    exact Bool.noConfusion T

/-! The residual source obligation is coverage: every write to the stored root has to be
represented by a writing declaration that either occurs in the root's reach or touches a
member. -/

/-- BladeStoredAlias.v `class_stable`. -/
theorem class_stable (writes : ℕ → ℕ → Prop)
    (coverage : ∀ d a, writes d a → in_class rows dependencies root via_call seeds a →
      d ∈ rows ∧ may_write rows dependencies hazard d ∧
        (in_reach dependencies root via_call d ∨
          ∃ x, x ∈ dependencies d ∧ in_class rows dependencies root via_call seeds x))
    (imported : Bool)
    (H : accepts_alias rows dependencies hazard root via_call seeds imported = true)
    (d a : ℕ) (W : writes d a) : ¬ in_class rows dependencies root via_call seeds a := by
  intro C
  obtain ⟨D, R, E⟩ := coverage d a W C
  obtain ⟨N, F⟩ :=
    (alias_criterion rows dependencies hazard root via_call seeds imported H).2 d D R
  rcases E with E | ⟨x, X, K⟩
  · exact N E
  · exact F x X K

def apply_writes (events : List ((ℕ × ℕ) × ℕ)) (m : ℕ → ℕ) : ℕ → ℕ :=
  events.foldl (fun s e => Materialization.write_store s e.1.2 e.2) m

/-- BladeStoredAlias.v `stored_read_preserved`. -/
theorem stored_read_preserved (writes : ℕ → ℕ → Prop)
    (coverage : ∀ d a, writes d a → in_class rows dependencies root via_call seeds a →
      d ∈ rows ∧ may_write rows dependencies hazard d ∧
        (in_reach dependencies root via_call d ∨
          ∃ x, x ∈ dependencies d ∧ in_class rows dependencies root via_call seeds x))
    (imported : Bool)
    (H : accepts_alias rows dependencies hazard root via_call seeds imported = true)
    (events : List ((ℕ × ℕ) × ℕ)) (A : ∀ e ∈ events, writes e.1.1 e.1.2) (a : ℕ)
    (B : a ∈ seeds) (m : ℕ → ℕ) : apply_writes events m a = m a := by
  induction events generalizing m with
  | nil => rfl
  | cons e events ih =>
    obtain ⟨⟨d, x⟩, v⟩ := e
    have h := ih (fun e he => A e (List.mem_cons_of_mem _ he))
      (Materialization.write_store m x v)
    unfold apply_writes at h ⊢
    simp only [List.foldl_cons]
    rw [h]
    unfold Materialization.write_store
    split_ifs with hax
    · subst hax
      exact absurd (reaches.Seed a (List.mem_append_left _ B))
        (class_stable rows dependencies hazard root via_call seeds writes coverage imported H
          d a (A ((d, a), v) (by simp)))
    · rfl

end Stored

end Blade.StoredAlias
