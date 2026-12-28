module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import BladeProofs.Basic

@[expose] public section

/-!
# BladeCore.v: the r = 2 core results

The group law (both halves), the counting lemma at r = 2, Reynolds soundness, left-justified
coordinates, canonicalization, the typing skeleton, the versioning explosion.

Encoding: section variables are arguments (types implicit); a destructuring `let (a, b) := p in`
of the Rocq statements is written with the projections `p.1`, `p.2`.
-/

namespace Blade.Core

/-- BladeCore.v `Out` (section `GroupLaw`). -/
def Out {T U : Type} (f : T → T → U) (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) : U :=
  f (A i1 j1) (A i2 j2)

/-- BladeCore.v `diagonal_swap_is_symmetry`: the diagonal swap is a symmetry of the output, for
any commutative kernel. -/
theorem diagonal_swap_is_symmetry {T U : Type} (f : T → T → U)
    (f_comm : ∀ x y, f x y = f y x) (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) :
    Out f A i2 i1 j2 j1 = Out f A i1 i2 j1 j2 :=
  f_comm _ _

namespace ProductCounterexample

/-- BladeCore.v `ProductCounterexample.A`. -/
def A : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ => 10
  | _, 0 => 100
  | _, _ => 1000

/-- BladeCore.v `ProductCounterexample.Out`. -/
def Out (i1 i2 j1 j2 : ℕ) : ℕ := A i1 j1 + A i2 j2

/-- BladeCore.v `per_dim_swap_not_symmetry`: the per-dimension swap is not a symmetry, even for
a commutative, additively separable kernel. -/
theorem per_dim_swap_not_symmetry : Out 1 0 0 1 ≠ Out 0 1 0 1 := by decide

end ProductCounterexample

/-- BladeCore.v `counting_lemma_r2`: product-simplex storage has strictly fewer cells than the
number of distinct values under the diagonal symmetry (both sides times 4). -/
theorem counting_lemma_r2 (n1 n2 : ℕ) (h1 : 2 ≤ n1) (h2 : 2 ≤ n2) :
    (n1 * (n1 + 1)) * (n2 * (n2 + 1)) < 2 * ((n1 * n2) * (n1 * n2 + 1)) := by
  obtain ⟨a, rfl⟩ : ∃ a, n1 = a + 2 := ⟨n1 - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n2 = b + 2 := ⟨n2 - 2, by omega⟩
  have hkey : (a + 2 + 1) * (b + 2 + 1) < 2 * ((a + 2) * (b + 2) + 1) := by nlinarith
  have hpos : 0 < (a + 2) * (b + 2) := by positivity
  calc (a + 2) * (a + 2 + 1) * ((b + 2) * (b + 2 + 1))
      = (a + 2) * (b + 2) * ((a + 2 + 1) * (b + 2 + 1)) := by ring
    _ < (a + 2) * (b + 2) * (2 * ((a + 2) * (b + 2) + 1)) :=
        Nat.mul_lt_mul_of_pos_left hkey hpos
    _ = 2 * ((a + 2) * (b + 2) * ((a + 2) * (b + 2) + 1)) := by ring

/-- BladeCore.v `counting_3_3`. -/
theorem counting_3_3 : (3 * (3 + 1)) * (3 * (3 + 1)) < 2 * ((3 * 3) * (3 * 3 + 1)) := by decide

/-- BladeCore.v `R`: the per-dimension Reynolds symmetrization. -/
def R {T U : Type} (add : U → U → U) (f : T → T → U) (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) : U :=
  add (f (A i1 j1) (A i2 j2)) (f (A i1 j2) (A i2 j1))

/-- BladeCore.v `reynolds_lat_swap`. -/
theorem reynolds_lat_swap {T U : Type} (add : U → U → U) (add_comm : ∀ x y, add x y = add y x)
    (f : T → T → U) (f_comm : ∀ x y, f x y = f y x) (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) :
    R add f A i2 i1 j1 j2 = R add f A i1 i2 j1 j2 := by
  unfold R
  rw [f_comm (A i2 j1) (A i1 j2), f_comm (A i2 j2) (A i1 j1)]
  exact add_comm _ _

/-- BladeCore.v `reynolds_lon_swap`. -/
theorem reynolds_lon_swap {T U : Type} (add : U → U → U) (add_comm : ∀ x y, add x y = add y x)
    (f : T → T → U) (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) :
    R add f A i1 i2 j2 j1 = R add f A i1 i2 j1 j2 :=
  add_comm _ _

/-- BladeCore.v `reynolds_full_product_symmetry`. -/
theorem reynolds_full_product_symmetry {T U : Type} (add : U → U → U)
    (add_comm : ∀ x y, add x y = add y x) (f : T → T → U) (f_comm : ∀ x y, f x y = f y x)
    (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) :
    R add f A i2 i1 j2 j1 = R add f A i1 i2 j1 j2 := by
  rw [reynolds_lat_swap add add_comm f f_comm, reynolds_lon_swap add add_comm]

/-- BladeCore.v `canon2`: sort a pair. -/
def canon2 (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

/-- BladeCore.v `reynolds_canonical_access`: the value at any logical index equals the value at
the per-axis sorted index. -/
theorem reynolds_canonical_access {T U : Type} (add : U → U → U)
    (add_comm : ∀ x y, add x y = add y x) (f : T → T → U) (f_comm : ∀ x y, f x y = f y x)
    (A : ℕ → ℕ → T) (i1 i2 j1 j2 : ℕ) :
    R add f A (canon2 i1 i2).1 (canon2 i1 i2).2 (canon2 j1 j2).1 (canon2 j1 j2).2 =
      R add f A i1 i2 j1 j2 := by
  unfold canon2
  by_cases hi : i1 ≤ i2 <;> by_cases hj : j1 ≤ j2 <;> simp only [hi, hj, ite_true, ite_false]
  · exact reynolds_lon_swap add add_comm f A _ _ _ _
  · exact reynolds_lat_swap add add_comm f f_comm A _ _ _ _
  · exact reynolds_full_product_symmetry add add_comm f f_comm A _ _ _ _

/-- BladeCore.v `lj2`. -/
def lj2 (i j : ℕ) : ℕ × ℕ := (i, j - i)

/-- BladeCore.v `lj2_inv`. -/
def lj2_inv (a b : ℕ) : ℕ × ℕ := (a, a + b)

/-- BladeCore.v `lj2_forward`. -/
theorem lj2_forward (n i j : ℕ) (hij : i ≤ j) (hj : j < n) :
    (lj2 i j).1 + (lj2 i j).2 < n ∧ lj2_inv (lj2 i j).1 (lj2 i j).2 = (i, j) := by
  simp only [lj2, lj2_inv, Prod.mk.injEq, true_and]
  omega

/-- BladeCore.v `lj2_backward`. -/
theorem lj2_backward (n a b : ℕ) (h : a + b < n) :
    (lj2_inv a b).1 ≤ (lj2_inv a b).2 ∧ (lj2_inv a b).2 < n ∧
      lj2 (lj2_inv a b).1 (lj2_inv a b).2 = (a, b) := by
  simp only [lj2, lj2_inv, Prod.mk.injEq, true_and]
  omega

/-- BladeCore.v `lj3`. -/
def lj3 (i j k : ℕ) : ℕ × ℕ × ℕ := (i, j - i, k - j)

/-- BladeCore.v `lj3_inv`. -/
def lj3_inv (a b c : ℕ) : ℕ × ℕ × ℕ := (a, a + b, a + b + c)

/-- BladeCore.v `lj3_forward`. -/
theorem lj3_forward (n i j k : ℕ) (hij : i ≤ j) (hjk : j ≤ k) (hk : k < n) :
    (lj3 i j k).1 + (lj3 i j k).2.1 + (lj3 i j k).2.2 < n ∧
      lj3_inv (lj3 i j k).1 (lj3 i j k).2.1 (lj3 i j k).2.2 = (i, j, k) := by
  simp only [lj3, lj3_inv, Prod.mk.injEq, true_and]
  omega

/-- BladeCore.v `lj3_backward`. -/
theorem lj3_backward (n a b c : ℕ) (h : a + b + c < n) :
    (lj3_inv a b c).1 ≤ (lj3_inv a b c).2.1 ∧ (lj3_inv a b c).2.1 ≤ (lj3_inv a b c).2.2 ∧
      (lj3_inv a b c).2.2 < n ∧
      lj3 (lj3_inv a b c).1 (lj3_inv a b c).2.1 (lj3_inv a b c).2.2 = (a, b, c) := by
  simp only [lj3, lj3_inv, Prod.mk.injEq, true_and]
  omega

/-- BladeCore.v `store`: storage cell `(a, b)` holds the canonical element `S a (a + b)`. -/
def store {T : Type} (S : ℕ → ℕ → T) (a b : ℕ) : T := S a (a + b)

/-- BladeCore.v `canon`. -/
def canon (i j : ℕ) : ℕ × ℕ := if i ≤ j then (i, j) else (j, i)

/-- BladeCore.v `access_exact`: sort, then left-justify, reads back the exact value at every
logical index of a symmetric tensor. -/
theorem access_exact {T : Type} (S : ℕ → ℕ → T) (S_sym : ∀ i j, S i j = S j i) (i j : ℕ) :
    store S (canon i j).1 ((canon i j).2 - (canon i j).1) = S i j := by
  unfold canon store
  by_cases h : i ≤ j
  · simp only [h, ite_true]
    rw [show i + (j - i) = j by omega]
  · simp only [h, ite_false]
    rw [show j + (i - j) = i by omega]
    exact S_sym j i

/-- BladeCore.v `canon_identifies_orbit`. -/
theorem canon_identifies_orbit (i j : ℕ) : canon i j = canon j i := by
  unfold canon
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i <;> simp only [h1, h2, ite_true, ite_false]
  · have : i = j := by omega
    rw [this]
  · omega

/-- BladeCore.v `BoundedIdx`: an index value that carries its bound proofs. -/
structure BoundedIdx (l u : ℕ) : Type where
  /-- the index value -/
  bval : ℕ
  /-- the lower bound -/
  b_lo : l ≤ bval
  /-- the upper bound -/
  b_hi : bval < u

/-- BladeCore.v `Idx`: `Idx<n>` is `BoundedIdx 0 n`. -/
abbrev Idx (n : ℕ) := BoundedIdx 0 n

/-- BladeCore.v `Arr`: a rank-1 array is a total function on its index type. -/
abbrev Arr (T : Type) (n : ℕ) := Idx n → T

/-- BladeCore.v `SymArr`: a `SymIdx<2, n>` array in curried form; the inner index type depends
on the outer index value. -/
abbrev SymArr (T : Type) (n : ℕ) := (i : Idx n) → BoundedIdx i.bval n → T

/-- BladeCore.v `curry_sym`. -/
def curry_sym {T : Type} {n : ℕ} (A : SymArr T n) (i : Idx n) : BoundedIdx i.bval n → T := A i

/-- BladeCore.v `indexing_total`. Vacuous by construction, as the Rocq file says: it holds for
any function type and says nothing about bounds. The safety result is
`Blade.Safety.typed_access_safe`. -/
theorem indexing_total {T : Type} (n : ℕ) (A : SymArr T n) (i : Idx n)
    (j : BoundedIdx i.bval n) : ∃ v : T, A i j = v :=
  ⟨A i j, rfl⟩

/-- BladeCore.v `versioning_explosion`: `k` composed nodes with `c ≥ 2` configurations each
need at least `2 ^ k` specializations. An instance of `Nat.pow_le_pow_left`. -/
theorem versioning_explosion (c k : ℕ) (h : 2 ≤ c) : 2 ^ k ≤ c ^ k :=
  Nat.pow_le_pow_left h k

end Blade.Core
