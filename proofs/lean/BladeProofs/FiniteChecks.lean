module

/-!
# Bounded kernel computations

Each `decide +kernel` checks one closed proposition. Splitting a large enumeration
lets the kernel release its reduction cache between parts. The final goal always
covers the entire remaining list, even when the enumeration changes size.
-/

@[expose] public section

namespace Blade.FiniteChecks

theorem all_parts {α : Type} {xs : List α} {p : α → Bool} (n : Nat)
    (head : (xs.take n).all p = true) (tail : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, head, tail]
  rfl

theorem filter_parts {α : Type} {xs : List α} {p q : α → Bool} (n : Nat)
    (head : (xs.take n).filter p = (xs.take n).filter q)
    (tail : (xs.drop n).filter p = (xs.drop n).filter q) :
    xs.filter p = xs.filter q := by
  rw [← List.take_append_drop n xs, List.filter_append, List.filter_append, head, tail]

theorem nodup_parts {α : Type} {xs : List α} (n : Nat)
    (head : (xs.take n).Nodup ∧ ∀ x ∈ xs.take n, x ∉ xs.drop n)
    (tail : (xs.drop n).Nodup) : xs.Nodup := by
  rw [← List.take_append_drop n xs]
  exact List.nodup_append.mpr ⟨head.1, tail, fun x hx y hy e => head.2 x hx (e ▸ hy)⟩

end Blade.FiniteChecks
