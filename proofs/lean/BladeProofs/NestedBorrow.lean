module

public import Mathlib
public import BladeProofs.BorrowExecution
public import BladeProofs.BorrowLoop

/-!
# BladeNestedBorrow.v

Compositional validator for nested range bodies. The existing two-walk analysis can propose an
invariant. This additional check verifies the back edge, including every nested range,
independently. It may conservatively reject a program accepted by the F# shortcut.
-/

@[expose] public section

namespace Blade.NestedBorrow

open Blade.BorrowExecution Blade.BorrowLoop
open Blade.Materialization (descriptor)

def weaker (d e : facts) : Prop := ∀ b, below (d b) (e b)

/-- BladeNestedBorrow.v `join_weaker_l`. -/
theorem join_weaker_l (d e : facts) : weaker d (join d e) := by
  intro b
  unfold join
  generalize d b = x
  generalize e b = y
  cases x <;> cases y <;> simp [below, join_one]

/-- BladeNestedBorrow.v `join_weaker_r`. -/
theorem join_weaker_r (d e : facts) : weaker e (join d e) := by
  intro b
  unfold join
  generalize d b = x
  generalize e b = y
  cases x <;> cases y <;> simp [below, join_one]

inductive block (V X : Type) where
  | Atom (p : code V X)
  | Then (l r : block V X)
  | Either (l r : block V X)
  | Range (invariant : facts) (body : block V X)

section Nested

variable {V X : Type} (reads : ℕ → footprint)

/-- One certificate covers every trip count. No assumed loop bound. -/
inductive verified : facts → block V X → facts → Prop where
  | atom_ok (d : facts) (p : code V X) (e : facts) :
      check reads p d = some e → verified d (.Atom p) e
  | then_ok (d : facts) (l : block V X) (m : facts) (r : block V X) (e : facts) :
      verified d l m → verified m r e → verified d (.Then l r) e
  | either_ok (d : facts) (l : block V X) (m : facts) (r : block V X) (e : facts) :
      verified d l m → verified d r e → verified d (.Either l r) (join m e)
  | range_ok (d i : facts) (body : block V X) (e : facts) :
      weaker d i → verified i body e → weaker e i → verified d (.Range i body) i

/-- An execution witness chooses branches and unrolls only the iterations actually taken. Each
nested invocation is independent. -/
inductive executes : block V X → code V X → Prop where
  | atom_run (p : code V X) : executes (.Atom p) p
  | then_run (l r : block V X) (a b : code V X) :
      executes l a → executes r b → executes (.Then l r) (.Seq a b)
  | left_run (l r : block V X) (a : code V X) : executes l a → executes (.Either l r) a
  | right_run (l r : block V X) (a : code V X) : executes r a → executes (.Either l r) a
  | done_run (i : facts) (body : block V X) : executes (.Range i body) .Skip
  | more_run (i : facts) (body : block V X) (a rest : code V X) :
      executes body a → executes (.Range i body) rest → executes (.Range i body) (.Seq a rest)

variable (zero : V) (layout : ℕ → descriptor X V) (cell : ℕ → (ℕ → V) → ℕ → V)

/-- BladeNestedBorrow.v `valid_weaken`. -/
theorem valid_weaken (d e : facts) (s : state V) (W : weaker d e)
    (H : valid zero layout reads cell d s) : valid zero layout reads cell e s := by
  intro b
  have Wb := W b
  have Hb := H b
  cases hd : d b <;> cases he : e b <;> simp only [hd, he, below] at Wb Hb ⊢ <;>
    first
    | trivial
    | (intro x; simp only [current, Hb])

/-- BladeNestedBorrow.v `weaken`. -/
theorem weaken (d e : facts) (s t : state V) (W : weaker d e)
    (S : simulation zero layout reads cell d s t) : simulation zero layout reads cell e s t := by
  obtain ⟨A, B, K⟩ := S
  exact ⟨valid_weaken reads zero layout cell d e s W A,
    valid_weaken reads zero layout cell d e t W B, K⟩

/-- BladeNestedBorrow.v `nested_simulation`. -/
theorem nested_simulation
    (ext : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (program : block V X) (path : code V X) (E : executes program path) :
    ∀ d e, verified reads d program e →
      ∀ (left right : ℕ → Bool) (s t : state V), simulation zero layout reads cell d s t →
        simulation zero layout reads cell e (run zero layout reads cell left path s)
          (run zero layout reads cell right path t) := by
  induction E with
  | atom_run p =>
    intro d post H left right s t S
    cases H with
    | atom_ok _ _ _ hc =>
      exact checked_execution zero layout reads cell ext p d post s t left right hc S
  | then_run l r a b _ _ ih1 ih2 =>
    intro d post H left right s t S
    cases H with
    | then_ok _ _ m _ _ h1 h2 =>
      exact ih2 m post h2 left right _ _ (ih1 d m h1 left right s t S)
  | left_run l r a _ ih =>
    intro d post H left right s t S
    cases H with
    | either_ok _ _ m _ e h1 h2 =>
      exact weaken reads zero layout cell m (join m e) _ _ (join_weaker_l m e)
        (ih d m h1 left right s t S)
  | right_run l r a _ ih =>
    intro d post H left right s t S
    cases H with
    | either_ok _ _ m _ e h1 h2 =>
      exact weaken reads zero layout cell e (join m e) _ _ (join_weaker_r m e)
        (ih d e h2 left right s t S)
  | done_run i body =>
    intro d post H left right s t S
    cases H with
    | range_ok _ _ _ e hw hv hb => exact weaken reads zero layout cell d i s t hw S
  | more_run i body a rest _ _ ih1 ih2 =>
    intro d post H left right s t S
    cases H with
    | range_ok _ _ _ e hw hv hb =>
      have W : weaker i i := by
        intro b
        generalize i b = z
        cases z <;> simp [below]
      exact ih2 i i (verified.range_ok i i body e W hv hb) left right _ _
        (weaken reads zero layout cell e i _ _ hb
          (ih1 i e hv left right _ _ (weaken reads zero layout cell d i s t hw S)))

/-- BladeNestedBorrow.v `nested_elimination`. -/
theorem nested_elimination
    (ext : ∀ b (m n : ℕ → V), (∀ a, m a = n a) → ∀ k, cell b m k = cell b n k)
    (program : block V X) (e : facts) (path : code V X) (H : verified reads empty program e)
    (E : executes program path) (m : ℕ → V) (left right : ℕ → Bool) :
    visible_state (run zero layout reads cell left path (initial m)) =
      visible_state (run zero layout reads cell right path (initial m)) :=
  (nested_simulation reads zero layout cell ext program path E empty e H left right (initial m)
    (initial m)
    ⟨fun _ => rfl, fun _ => rfl, rfl⟩).2.2

end Nested

end Blade.NestedBorrow
