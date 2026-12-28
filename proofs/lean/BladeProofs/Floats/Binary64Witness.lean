module

public import BladeProofs.Basic

/-!
# floats/BladeBinary64Witness.v

Exact recurrence reduction: IEEE binary64 does not preserve the reduction, checked on the real
thing.

THIS FILE IS NOT PART OF THE KERNEL-CHECKED LAYER. Lean's `Float` is opaque to the kernel: every
theorem here is proved by `native_decide`, which runs Lean's compiled code on the machine's
binary64 arithmetic and trusts both (the Rocq file trusts the Rocq kernel's binary64 evaluation
to the same extent). The statement at every precision that needs no such trust is
`BladeNumericContract.v`.

Encoding: Rocq's `=` on primitive floats is equality of bit patterns, `x.toBits = y.toBits`
(no value compared here is a not-a-number); `PrimFloat.eqb` is `==`; `is_nan` is `Float.isNaN`;
a hexadecimal float literal is given by its bit pattern.
-/

@[expose] public section

namespace Blade.Floats.Binary64Witness

/-! Part A. Two particles, `a = b = 1`. Because `a = 1` the product `a * x` is exact, so a fused
multiply-add computes the same values. -/

def two53 : Float := 9007199254740992

def orig2 (a b x1 x2 : Float) : Float := (a * x1 + b) + (a * x2 + b)
def red2 (a b x1 x2 : Float) : Float := a * (x1 + x2) + 2 * b

/-- floats/BladeBinary64Witness.v `binary64_original_inexact`. Exact answer 2. The original
fold returns 1; the reduced form 2. -/
theorem binary64_original_inexact :
    (orig2 1 1 two53 (-two53)).toBits = (1 : Float).toBits ∧
      (red2 1 1 two53 (-two53)).toBits = (2 : Float).toBits := by
  native_decide

/-- floats/BladeBinary64Witness.v `binary64_reduced_inexact`. Exact answer `-2^53 + 1`. The
original fold is exact (`-0x1.fffffffffffffp+52`); the reduced form returns `-2^53 + 2`
(`-0x1.ffffffffffffep+52`). -/
theorem binary64_reduced_inexact :
    (orig2 1 1 (-two53) (-1)).toBits = 0xC33FFFFFFFFFFFFF ∧
      (red2 1 1 (-two53) (-1)).toBits = 0xC33FFFFFFFFFFFFE := by
  native_decide

/-- floats/BladeBinary64Witness.v `binary64_update_not_bitwise`. -/
theorem binary64_update_not_bitwise :
    (orig2 1 1 two53 (-two53) == red2 1 1 two53 (-two53)) = false := by
  native_decide

/-! Part B. A reassociation license is not a distributivity license. Three particles: all twelve
orderings and parenthesizations of the original fold, against all orderings of the reduced
form. -/

def orders3 (y1 y2 y3 : Float) : List Float :=
  [(y1, y2, y3), (y1, y3, y2), (y2, y1, y3), (y2, y3, y1), (y3, y1, y2), (y3, y2, y1)].flatMap
    fun t => [(t.1 + t.2.1) + t.2.2, t.1 + (t.2.1 + t.2.2)]

def orig3 (a b x1 x2 x3 : Float) : List Float :=
  orders3 (a * x1 + b) (a * x2 + b) (a * x3 + b)

def red3 (a b x1 x2 x3 : Float) : List Float :=
  (orders3 x1 x2 x3).flatMap fun S => [a * S + 3 * b, 3 * b + a * S]

def all_equal_to (v : Float) (l : List Float) : Bool := l.all fun y => y == v

/-- floats/BladeBinary64Witness.v `binary64_no_ordering_recovers_the_reduced_value`. Exact
answer `2^53 + 7`. Every ordering of the original gives `2^53 + 6` (`0x1.0000000000003p+53`);
every ordering of the reduced form gives `2^53 + 8` (`0x1.0000000000004p+53`). -/
theorem binary64_no_ordering_recovers_the_reduced_value :
    all_equal_to (Float.ofBits 0x4340000000000003) (orig3 1 1 1 3 two53) = true ∧
      all_equal_to (Float.ofBits 0x4340000000000004) (red3 1 1 1 3 two53) = true := by
  native_decide

/-! Part C. Exceptional values. The reduced form can overflow, or produce a not-a-number, where
the original is finite. -/

/-- `0x1p+1023`. -/
def big : Float := Float.ofBits 0x7FE0000000000000
def infinity : Float := Float.ofBits 0x7FF0000000000000

/-- floats/BladeBinary64Witness.v `binary64_reduced_overflows`. With `a = 0x1p-2`: the original
is `0x1p+1022`, the reduced form infinity. -/
theorem binary64_reduced_overflows :
    (orig2 ((1 : Float) / 4) 0 big big).toBits = 0x7FD0000000000000 ∧
      (red2 ((1 : Float) / 4) 0 big big).toBits = infinity.toBits := by
  native_decide

/-- floats/BladeBinary64Witness.v `binary64_reduced_nan`. -/
theorem binary64_reduced_nan :
    (orig2 0 1 big big).toBits = (2 : Float).toBits ∧ (red2 0 1 big big).isNaN = true := by
  native_decide

/-! Part D. Why the float summary is shifted. Three particles at 1e8, 1e8 + 1, 1e8 + 2; exact
variance 2/3. -/

def p1 : Float := 100000000
def p2 : Float := 100000001
def p3 : Float := 100000002

def raw_var : Float :=
  let S := (p1 + p2) + p3
  let Q := (p1 * p1 + p2 * p2) + p3 * p3
  Q / 3 - (S / 3) * (S / 3)

def central_var : Float :=
  let m := ((p1 + p2) + p3) / 3
  (((p1 - m) * (p1 - m) + (p2 - m) * (p2 - m)) + (p3 - m) * (p3 - m)) / 3

/-- floats/BladeBinary64Witness.v `binary64_raw_moments_lose_the_variance`. The raw formula
returns 2; the central one `0x1.5555555555555p-1`, which is 2/3 correctly rounded. -/
theorem binary64_raw_moments_lose_the_variance :
    raw_var.toBits = (2 : Float).toBits ∧ central_var.toBits = 0x3FE5555555555555 := by
  native_decide

/-! Part E. Where the real model's premises fail. -/

def bigx : Float := 10000000000000000
def mean3 : Float := (3 + ((-bigx) + bigx)) / 3
def seeded_m1 : Float := (3 - mean3) + (((-bigx) - mean3) + (bigx - mean3))

/-- floats/BladeBinary64Witness.v `binary64_two_pass_seed_first_moment`. -/
theorem binary64_two_pass_seed_first_moment :
    mean3.toBits = (1 : Float).toBits ∧ seeded_m1.toBits = (2 : Float).toBits := by
  native_decide

/-- floats/BladeBinary64Witness.v `binary64_zero_spread_normalization_nan`. -/
theorem binary64_zero_spread_normalization_nan :
    ((1 / Float.sqrt 0) * 0).isNaN = true := by
  native_decide

/-- floats/BladeBinary64Witness.v `binary64_negative_radicand_nan`. -/
theorem binary64_negative_radicand_nan : (Float.sqrt (-1)).isNaN = true := by
  native_decide

end Blade.Floats.Binary64Witness
