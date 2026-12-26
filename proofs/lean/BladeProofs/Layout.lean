module

public import Mathlib

/-!
# BladeLayout.v

Only section 4 of the Rocq file (axis exchange is a semantic move, gated by declared symmetry)
is ported so far: the integer matrix helpers that `BladeRelativeAction.v` imports. Every other
row of `ledger/BladeLayout.tsv` is `todo`.

Encoding: `zsum` is `List.foldr (· + ·) 0`, which is `List.sum`; `seq 0 n` is `List.range n`.
-/

@[expose] public section

namespace Blade.Layout

def zsum (l : List ℤ) : ℤ := l.foldr (· + ·) 0

def mmul (n : ℕ) (A B : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  zsum ((List.range n).map (fun k => A i k * B k j))

def mtr (A : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ := A j i

def zsgn (b : Bool) (x : ℤ) : ℤ := if b then -x else x

/-- BladeLayout.v `zsum_ext`. -/
theorem zsum_ext (f g : ℕ → ℤ) (l : List ℕ) (H : ∀ k, f k = g k) :
    zsum (l.map f) = zsum (l.map g) := by
  rw [show f = g from funext H]

/-- BladeLayout.v `zsum_opp`. -/
theorem zsum_opp (f : ℕ → ℤ) (l : List ℕ) :
    zsum (l.map (fun k => -(f k))) = -(zsum (l.map f)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, zsum, List.foldr_cons] at ih ⊢
    rw [ih]; ring

/-- BladeLayout.v `transpose_preserves_when_symmetric`. -/
theorem transpose_preserves_when_symmetric (A : ℕ → ℕ → ℤ) (H : ∀ i j, A j i = A i j)
    (i j : ℕ) : mtr A i j = A i j := H i j

/-- BladeLayout.v `transpose_negates_when_antisymmetric`. -/
theorem transpose_negates_when_antisymmetric (A : ℕ → ℕ → ℤ) (H : ∀ i j, A j i = -(A i j))
    (i j : ℕ) : mtr A i j = -(A i j) := H i j

end Blade.Layout
