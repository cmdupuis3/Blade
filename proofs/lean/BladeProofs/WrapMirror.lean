module

public import Mathlib
public import BladeProofs.KernelMirror

/-!
# BladeWrapMirror.v

Integer result bits for `KernelMirror`. The analysis still runs in mathematical ℤ. Each executed
arithmetic operation wraps, including negation during reconstruction. No division or
comparisons.

Encoding: Rocq's `Z.modulo` is `Int.fmod` (both round the quotient down, and both give `z` at
modulus 0), not Lean's `%` on `ℤ`, which is the Euclidean remainder and differs for a negative
modulus. `plus_bits`, `minus_bits`, `mul_bits` are `Int.add_fmod`, `Int.sub_fmod`,
`Int.mul_fmod` read right to left and are not restated. The section hypothesis `m ≠ 0` is kept
as an argument where the Rocq theorem has it; the Lean proofs do not use it.
-/

@[expose] public section

namespace Blade.WrapMirror

open Blade.KernelMirror

section Machine

variable (m : ℤ)

def bits (z : ℤ) : ℤ := z.fmod m

def machine (e : expr) (x y : ℤ) : ℤ :=
  match e with
  | .X => bits m x
  | .Y => bits m y
  | .Lit z => bits m z
  | .Add l r => bits m (machine l x y + machine r x y)
  | .Sub l r => bits m (machine l x y - machine r x y)
  | .Mul l r => bits m (machine l x y * machine r x y)

/-- BladeWrapMirror.v `neg_bits`. -/
theorem neg_bits (_nonzero : m ≠ 0) (x : ℤ) : bits m (-(bits m x)) = bits m (-x) := by
  have h := (Int.sub_fmod 0 x m).symm
  simpa [bits] using h

/-- BladeWrapMirror.v `machine_exact`. -/
theorem machine_exact (_nonzero : m ≠ 0) (e : expr) (x y : ℤ) :
    machine m e x y = bits m (eval e x y) := by
  induction e with
  | X => rfl
  | Y => rfl
  | Lit z => rfl
  | Add l r ihl ihr =>
    simp only [machine, eval, ihl, ihr, bits]
    exact (Int.add_fmod _ _ m).symm
  | Sub l r ihl ihr =>
    simp only [machine, eval, ihl, ihr, bits]
    exact (Int.sub_fmod _ _ m).symm
  | Mul l r ihl ihr =>
    simp only [machine, eval, ihl, ihr, bits]
    exact (Int.mul_fmod _ _ m).symm

def direct (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) : ℤ :=
  machine m e (q i) (sign_action n (q j))

def chosen (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) : ℤ :=
  match detect n e with
  | KeepDense => direct m n e q i j
  | Upper => if i ≤ j then direct m n e q i j else direct m n e q j i
  | StrictUpper =>
    if i = j then bits m 0
    else if i ≤ j then direct m n e q i j else bits m (-(direct m n e q j i))

/-- BladeWrapMirror.v `machine_triangle`. -/
theorem machine_triangle (nonzero : m ≠ 0) (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) :
    chosen m n e q i j = direct m n e q i j := by
  have key : bits m (realize n e q i j) = direct m n e q i j := by
    rw [detect_sound]
    exact (machine_exact m nonzero e _ _).symm
  rw [← key]
  unfold chosen realize RelativeAction.packed RelativeAction.result direct
  simp only [machine_exact m nonzero]
  cases detect n e with
  | KeepDense => rfl
  | Upper => simp only; split_ifs <;> rfl
  | StrictUpper =>
    simp only
    split_ifs
    · rfl
    · rfl
    · exact neg_bits m nonzero _

end Machine

/-- BladeWrapMirror.v `wrapping_int32`. -/
theorem wrapping_int32 (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) :
    chosen (2 ^ 32) n e q i j = direct (2 ^ 32) n e q i j :=
  machine_triangle _ (by decide) n e q i j

/-- BladeWrapMirror.v `wrapping_int64`. -/
theorem wrapping_int64 (n : Bool) (e : expr) (q : ℕ → ℤ) (i j : ℕ) :
    chosen (2 ^ 64) n e q i j = direct (2 ^ 64) n e q i j :=
  machine_triangle _ (by decide) n e q i j

/-- BladeWrapMirror.v `minimum_is_fixed`. -/
theorem minimum_is_fixed :
    bits (2 ^ 32) (-(2 ^ 31)) = bits (2 ^ 32) (2 ^ 31) ∧ bits (2 ^ 32) (2 ^ 31) ≠ 0 := by
  decide

end Blade.WrapMirror
