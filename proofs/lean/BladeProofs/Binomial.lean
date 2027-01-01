module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Sym.Card
public import BladeProofs.DMWF

@[expose] public section

/-!
# BladeBinomial.v: the storage cardinality closed form

`|SymIdx<r> over [l, u)| = C(u - l + r - 1, r)`.

The Rocq file defines its own Pascal-recursion binomial `C`; here `C` is `Nat.choose`, so
`C_zero` and `C_small` are Mathlib theorems. The count is also tied to Mathlib's multiset
coefficient and to the cardinality of `Sym (Fin n) r` (`storage_cardinality_multichoose`,
`storage_cardinality_sym`), which are not in the Rocq file.
-/

namespace Blade.Binomial

open Blade.DMWF

/-- BladeBinomial.v `C`: the binomial coefficient. It is `Nat.choose`; the Rocq definition is
the same Pascal recursion (`Nat.choose_succ_succ'`). -/
abbrev C (n k : ℕ) : ℕ := Nat.choose n k

/-- BladeBinomial.v `C_4_2`. -/
theorem C_4_2 : C 4 2 = 6 := by decide

/-- BladeBinomial.v `hockey`: the hockey-stick identity in the shape the DMWF recursion
produces. Mathlib's `Nat.sum_Icc_choose` is the same identity over a `Finset.Icc`. -/
theorem hockey : ∀ (m r l : ℕ),
    lsum ((List.range' l m).map fun i => C (l + m - i + r - 1) r) = C (m + r) (r + 1) := by
  intro m
  induction m with
  | zero =>
    intro r l
    simp [lsum, C]
  | succ m ih =>
    intro r l
    have hmap : ((List.range' (l + 1) m).map fun i => C (l + (m + 1) - i + r - 1) r) =
        (List.range' (l + 1) m).map fun i => C (l + 1 + m - i + r - 1) r := by
      refine List.map_congr_left fun i _ => ?_
      congr 1
      omega
    have h1 : l + (m + 1) - l + r - 1 = m + r := by omega
    have h2 : m + 1 + r = (m + r) + 1 := by omega
    have ih' := ih r (l + 1)
    simp only [lsum, C] at ih' hmap ⊢
    rw [List.range'_succ, List.map_cons, List.sum_cons, hmap, ih', h1, h2,
      Nat.choose_succ_succ']

/-- BladeBinomial.v `mscard_binom`. -/
theorem mscard_binom : ∀ (r l u : ℕ), mscard r l u = C (u - l + r - 1) r := by
  intro r
  induction r with
  | zero => intro l u; simp [mscard, C]
  | succ r ih =>
    intro l u
    rcases Nat.lt_or_ge u l with hlt | hle
    rotate_left
    · have hmap : ((List.range' l (u - l)).map fun i => mscard r i u) =
          (List.range' l (u - l)).map fun i => C (l + (u - l) - i + r - 1) r := by
        refine List.map_congr_left fun i _ => ?_
        rw [ih]
        congr 1
        omega
      rw [mscard, hmap, hockey]
      congr 1
    · have h0 : u - l = 0 := by omega
      simp only [mscard, h0, List.range'_zero, List.map_nil, lsum, List.sum_nil, C]
      exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- BladeBinomial.v `enum_length_binom`: the symmetric arrow's enumeration, and so its storage,
has the multiset-coefficient size. -/
theorem enum_length_binom (r l u : ℕ) : (enum r l u).length = C (u - l + r - 1) r := by
  rw [enum_length, mscard_binom]

/-- BladeBinomial.v `storage_cardinality`: `|SymIdx<r, n>| = C(n + r - 1, r)`. -/
theorem storage_cardinality (r n : ℕ) : (enum r 0 n).length = C (n + r - 1) r := by
  rw [enum_length_binom, Nat.sub_zero]

/-- Not in the Rocq file: the storage size is Mathlib's multiset coefficient. -/
theorem storage_cardinality_multichoose (r n : ℕ) : (enum r 0 n).length = Nat.multichoose n r := by
  rw [storage_cardinality, Nat.multichoose_eq]

/-- Not in the Rocq file: the storage size is the number of multisets of size `r` on `n`
points, Mathlib's `Sym (Fin n) r`. -/
theorem storage_cardinality_sym (r n : ℕ) :
    (enum r 0 n).length = Fintype.card (Sym (Fin n) r) := by
  rw [storage_cardinality_multichoose, Sym.card_sym_eq_multichoose, Fintype.card_fin]

end Blade.Binomial
