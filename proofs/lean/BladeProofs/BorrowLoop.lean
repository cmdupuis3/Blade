module

public import Mathlib
public import BladeProofs.BorrowExecution

/-!
# BladeBorrowLoop.v

`Lowering.borrowWalk` for `IRForRange`. The loop body uses the same summarized events every
iteration. Branch decisions may vary. The shortcut on equal `Dirty` domains needs a scope
condition.
-/

@[expose] public section

namespace Blade.BorrowLoop

open Blade.BorrowExecution
open Blade.Materialization (descriptor)

def below (a b : status) : Prop :=
  match a with
  | Off => True
  | Clean => b ≠ Off
  | Dirty => b = Dirty

/-- BladeBorrowLoop.v `join_below`. -/
theorem join_below (a b c d : status) (h1 : below a b) (h2 : below c d) :
    below (join_one a c) (join_one b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [below, join_one]

section Loop

variable {V X : Type} (reads : ℕ → footprint)

/-- Project the final facts of one walk to one borrower. No other borrower's state enters this
map. -/
def step (b : ℕ) (p : code V X) (s : status) : status :=
  match p with
  | .Bind a => if b = a then Clean else s
  | .Write u a _ => dirty_if s (affected (reads b) (if u then none else some a))
  | .Seq l r => step b r (step b l s)
  | .Branch _ l r => join_one (step b l s) (step b r s)
  | _ => s

/-- BladeBorrowLoop.v `projected`. -/
theorem projected (p : code V X) (d e : facts) (H : check reads p d = some e) (b : ℕ) :
    e b = step reads b p (d b) := by
  induction p generalizing d e with
  | Skip => simp only [check, Option.some.injEq] at H; subst H; rfl
  | Bind a => simp only [check, Option.some.injEq] at H; subst H; simp [step, update]
  | Write u a v => simp only [check, Option.some.injEq] at H; subst H; simp [step, mark]
  | Use a x =>
    simp only [check] at H
    cases U : usable d a with
    | false => simp [U] at H
    | true => simp only [U, ↓reduceIte, Option.some.injEq] at H; subst H; rfl
  | Snapshot a =>
    simp only [check] at H
    cases U : usable d a with
    | false => simp [U] at H
    | true => simp only [U, ↓reduceIte, Option.some.injEq] at H; subst H; rfl
  | Saved a x => simp only [check, Option.some.injEq] at H; subst H; rfl
  | Seq l r ihl ihr =>
    simp only [check] at H
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      simp only [L] at H
      simp only [step, ihr m e H, ihl d m L]
  | Branch c l r ihl ihr =>
    simp only [check] at H
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      cases R : check reads r d with
      | none => simp [L, R] at H
      | some n =>
        simp only [L, R, Option.some.injEq] at H; subst H
        simp only [step, join, ihl d m L, ihr d n R]

/-- BladeBorrowLoop.v `monotone`. -/
theorem monotone (b : ℕ) (p : code V X) (s t : status) (H : below s t) :
    below (step reads b p s) (step reads b p t) := by
  induction p generalizing s t with
  | Bind a =>
    simp only [step]
    split_ifs
    · simp [below]
    · exact H
  | Write u a v =>
    simp only [step]
    generalize affected (reads b) (if u then none else some a) = h
    cases s <;> cases t <;> cases h <;> simp_all [below, dirty_if]
  | Seq l r ihl ihr => exact ihr _ _ (ihl _ _ H)
  | Branch c l r ihl ihr => exact join_below _ _ _ _ (ihl _ _ H) (ihr _ _ H)
  | _ => exact H

/-- BladeBorrowLoop.v `stays_live`. -/
theorem stays_live (b : ℕ) (p : code V X) (s : status) (H : s ≠ Off) :
    step reads b p s ≠ Off := by
  induction p generalizing s with
  | Bind a =>
    simp only [step]
    split_ifs
    · simp
    · exact H
  | Write u a v =>
    simp only [step]
    generalize affected (reads b) (if u then none else some a) = h
    cases s <;> cases h <;> simp_all [dirty_if]
  | Seq l r ihl ihr => exact ihr _ (ihl _ H)
  | Branch c l r ihl ihr =>
    have h1 := ihl s H
    simp only [step]
    generalize step reads b l s = x at h1 ⊢
    generalize step reads b r s = y
    cases x <;> cases y <;> simp_all [join_one]
  | _ => exact H

/-- BladeBorrowLoop.v `live_fixed`. Active borrowers have just two possible statuses. A monotone
function on these is idempotent, even if a rebind resets `Dirty`. -/
theorem live_fixed (b : ℕ) (p : code V X) (s : status) (H : s ≠ Off) :
    step reads b p (step reads b p s) = step reads b p s := by
  have M := monotone reads b p Clean Dirty (by simp [below])
  have L := stays_live reads b p Clean (by simp)
  cases s with
  | Off => exact absurd rfl H
  | Clean =>
    cases hC : step reads b p Clean with
    | Off => exact absurd hC L
    | Clean => exact hC
    | Dirty => rw [hC] at M; simpa [below] using M
  | Dirty =>
    cases hD : step reads b p Dirty with
    | Off =>
      rw [hD] at M
      cases hC : step reads b p Clean with
      | Off => exact absurd hC L
      | Clean => rw [hC] at M; simp [below] at M
      | Dirty => rw [hC] at M; simp [below] at M
    | Clean =>
      rw [hD] at M
      cases hC : step reads b p Clean with
      | Off => exact absurd hC L
      | Clean => rfl
      | Dirty => rw [hC] at M; simp [below] at M
    | Dirty => exact hD

/-- The checker uses only `Dirty` membership for acceptance. A loop must not turn an initially
absent borrower into an escaping clean borrower that can become dirty on the next pass. -/
def scope_ok (p : code V X) (d : facts) : Prop :=
  ∀ b, d b = Off → step reads b p Off = Clean → step reads b p Clean = Clean

/-- BladeBorrowLoop.v `stable_after_one`. -/
theorem stable_after_one (p : code V X) (d e : facts) (S : scope_ok reads p d)
    (H : check reads p d = some e) (b : ℕ) : step reads b p (e b) = e b := by
  rw [projected reads p d e H b]
  cases D : d b with
  | Off =>
    cases E : step reads b p Off with
    | Off => exact E
    | Clean => exact S b D E
    | Dirty =>
      have M := monotone reads b p Off Dirty trivial
      rw [E] at M
      simpa [below] using M
  | Clean => exact live_fixed reads b p Clean (by simp)
  | Dirty => exact live_fixed reads b p Dirty (by simp)

def same_dirty (d e : facts) : Prop := ∀ b, d b = Dirty ↔ e b = Dirty

def agrees (d e : facts) : Prop := ∀ b, d b = e b

/-- BladeBorrowLoop.v `agrees_usable`. -/
theorem agrees_usable (d e : facts) (H : agrees d e) (b : ℕ) : usable d b = usable e b := by
  unfold usable; rw [H b]

/-- BladeBorrowLoop.v `replay`. -/
theorem replay (p : code V X) (d e f : facts) (H : check reads p d = some e) (A : agrees d f) :
    ∃ g, check reads p f = some g ∧ agrees e g := by
  induction p generalizing d e f with
  | Skip => simp only [check, Option.some.injEq] at H; subst H; exact ⟨f, rfl, A⟩
  | Bind a =>
    simp only [check, Option.some.injEq] at H; subst H
    exact ⟨_, rfl, fun x => by simp only [update, A x]⟩
  | Write u a v =>
    simp only [check, Option.some.injEq] at H; subst H
    exact ⟨_, rfl, fun x => by simp only [mark, A x]⟩
  | Use a x =>
    simp only [check] at H ⊢
    rw [← agrees_usable d f A a]
    cases U : usable d a with
    | false => simp [U] at H
    | true =>
      simp only [U, ↓reduceIte, Option.some.injEq] at H ⊢; subst H
      exact ⟨f, rfl, A⟩
  | Snapshot a =>
    simp only [check] at H ⊢
    rw [← agrees_usable d f A a]
    cases U : usable d a with
    | false => simp [U] at H
    | true =>
      simp only [U, ↓reduceIte, Option.some.injEq] at H ⊢; subst H
      exact ⟨f, rfl, A⟩
  | Saved a x => simp only [check, Option.some.injEq] at H; subst H; exact ⟨f, rfl, A⟩
  | Seq l r ihl ihr =>
    simp only [check] at H ⊢
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      simp only [L] at H
      obtain ⟨n, E, B⟩ := ihl d m f L A
      simp only [E]
      exact ihr m e n H B
  | Branch c l r ihl ihr =>
    simp only [check] at H ⊢
    cases L : check reads l d with
    | none => simp [L] at H
    | some m =>
      cases R : check reads r d with
      | none => simp [L, R] at H
      | some n =>
        simp only [L, R, Option.some.injEq] at H; subst H
        obtain ⟨x, P, B⟩ := ihl d m f L A
        obtain ⟨y, Q, C⟩ := ihr d n f R A
        simp only [P, Q]
        exact ⟨_, rfl, fun b => by simp only [join, B b, C b]⟩

/-- The skip-second-walk optimization is justified in particular when the set of live IDs is
stable. -/
def stable_live (d e : facts) : Prop := ∀ b, d b = Off ↔ e b = Off

/-- BladeBorrowLoop.v `shortcut`. -/
theorem shortcut (p : code V X) (d e : facts) (H : check reads p d = some e)
    (L : stable_live d e) (D : same_dirty d e) :
    ∃ f, check reads p e = some f ∧ agrees e f := by
  apply replay reads p d e e H
  intro b
  have Lb := L b
  have Db := D b
  cases hd : d b <;> cases he : e b <;> simp_all

/-- BladeBorrowLoop.v `two_walks`. -/
theorem two_walks (p : code V X) (d e f : facts) (S : scope_ok reads p d)
    (H : check reads p d = some e) (K : check reads p e = some f) : agrees e f := by
  intro b
  rw [projected reads p e f K b, stable_after_one reads p d e S H b]

/-- A fresh path selection for each iteration. Both arms enter `check`, so selecting a different
path cannot change its result. -/
def choose (path : ℕ → Bool) (n : ℕ) (p : code V X) : code V X :=
  match p with
  | .Seq l r => Seq (choose path (2 * n + 1) l) (choose path (2 * n + 2) r)
  | .Branch _ l r => Branch (path n) (choose path (2 * n + 1) l) (choose path (2 * n + 2) r)
  | _ => p

/-- BladeBorrowLoop.v `check_choose`. -/
theorem check_choose (p : code V X) (path : ℕ → Bool) (n : ℕ) (d : facts) :
    check reads (choose path n p) d = check reads p d := by
  induction p generalizing n d with
  | Seq l r ihl ihr => simp only [choose, check, ihl, ihr]
  | Branch c l r ihl ihr => simp only [choose, check, ihl, ihr]
  | _ => rfl

def unroll (p : code V X) (paths : List (ℕ → Bool)) : code V X :=
  match paths with
  | [] => Skip
  | path :: rest => Seq (choose path 0 p) (unroll p rest)

/-- BladeBorrowLoop.v `iterate_fixed`. -/
theorem iterate_fixed (p : code V X) (e f : facts) (H : check reads p e = some f)
    (A : agrees e f) (paths : List (ℕ → Bool)) (d : facts) (D : agrees e d) :
    ∃ g, check reads (unroll p paths) d = some g ∧ agrees e g := by
  induction paths generalizing d with
  | nil => exact ⟨d, rfl, D⟩
  | cons path paths ih =>
    obtain ⟨g, G, E⟩ := replay reads p e f d H D
    simp only [unroll, check, check_choose, G]
    exact ih g (fun b => by rw [A b, E b])

/-- BladeBorrowLoop.v `loop_simulation`. The caller can use the compiler's second walk or the
shortcut above. The joined postcondition covers zero iterations as well. -/
theorem loop_simulation (zero : V) (layout : ℕ → descriptor X V)
    (cell : ℕ → (ℕ → V) → ℕ → V)
    (R : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (p : code V X) (d e f : facts) (H : check reads p d = some e)
    (K : check reads p e = some f) (A : agrees e f) (paths : List (ℕ → Bool))
    (s t : state V) (left right : ℕ → Bool) (S : simulation zero layout reads cell d s t) :
    simulation zero layout reads cell (join d (join e f))
      (run zero layout reads cell left (unroll p paths) s)
      (run zero layout reads cell right (unroll p paths) t) := by
  cases paths with
  | nil =>
    obtain ⟨L, B, E⟩ := S
    exact ⟨valid_join_l zero layout reads cell _ _ _ L,
      valid_join_l zero layout reads cell _ _ _ B, E⟩
  | cons path paths =>
    obtain ⟨g, G, E⟩ := iterate_fixed reads p e f K A paths e (fun _ => rfl)
    have C : check reads (unroll p (path :: paths)) d = some g := by
      simp only [unroll, check, check_choose, H]
      exact G
    obtain ⟨L, B, O⟩ :=
      checked_execution zero layout reads cell R _ _ _ s t left right C S
    have hg : ∀ u : state V, valid zero layout reads cell g u →
        valid zero layout reads cell e u := by
      intro u hu b
      rw [E b]
      exact hu b
    exact ⟨valid_join_r zero layout reads cell d _ _
        (valid_join_l zero layout reads cell e f _ (hg _ L)),
      valid_join_r zero layout reads cell d _ _
        (valid_join_l zero layout reads cell e f _ (hg _ B)), O⟩

end Loop

/-- The compiler skips the second walk if no dirty keys changed. For arbitrary events this needs
a scoping argument. This example uses borrower 0 before it is bound. It is not a Blade source
program. -/
def unscoped : code ℕ Unit :=
  Seq (Write false 0 5) (Seq (Use 0 ()) (Bind 0))

/-- BladeBorrowLoop.v `dirty_domain_alone_insufficient`. -/
theorem dirty_domain_alone_insufficient :
    ∃ e, check demo_reads unscoped empty = some e ∧
      same_dirty empty e ∧ check demo_reads unscoped e = none := by
  refine ⟨update (mark demo_reads empty (some 0)) 0 Clean, rfl, ?_, rfl⟩
  intro b
  simp only [empty, update, mark, dirty_if]
  split_ifs <;> simp

/-- BladeBorrowLoop.v `second_walk_needed`. A well-scoped loop over an outer borrower. The
cross-iteration conflict is invisible in the first pass and caught in the second. -/
theorem second_walk_needed :
    let body : code ℕ Unit := Seq (Use 0 ()) (Write false 0 5)
    ∃ e, check demo_reads body (update empty 0 Clean) = some e ∧
      check demo_reads body e = none :=
  ⟨_, rfl, rfl⟩

end Blade.BorrowLoop
