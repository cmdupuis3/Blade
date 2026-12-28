module

public import BladeProofs.Basic

/-!
# floats/BladeFloatMirrorWitness.v

Why a float pair law is read off the kernel's tree and not proved by algebra, on real binary64.

THIS FILE IS NOT PART OF THE KERNEL-CHECKED LAYER. Lean's `Float` is opaque to the kernel: every
theorem here is proved by `native_decide`, which runs Lean's compiled code on the machine's
binary64 arithmetic and trusts both (the Rocq file trusts the Rocq kernel's binary64 evaluation
to the same extent). The statement that needs no such trust is `Blade.FloatMirror`, an abstract
model.

Encoding: Rocq's `=?` (`PrimFloat.eqb`, IEEE equality) is `==` on `Float`; `e308` is given by
its bit pattern, `0x1.1ccf385ebc8ap+1023`.
-/

@[expose] public section

namespace Blade.Floats.FloatMirrorWitness

def e16 : Float := 10000000000000000
def e308 : Float := Float.ofBits 0x7FE1CCF385EBC8A0
def infinity : Float := Float.ofBits 0x7FF0000000000000

/-- floats/BladeFloatMirrorWitness.v `binary64_absorption`. `(1 + 1e16) - 1e16` is 0;
`1 + (1e16 - 1e16)` is 1. -/
theorem binary64_absorption :
    (((1 + e16) - e16 == 0) = true) ∧ ((1 + (e16 - e16) == 1) = true) := by
  native_decide

def shifted (a b : Float) : Float := ((a + e308) + b) - e308

/-- floats/BladeFloatMirrorWitness.v `binary64_diagonal_overflows`. -/
theorem binary64_diagonal_overflows :
    ((shifted e308 (-e308) == infinity) = true) ∧ ((e308 + (-e308) == 0) = true) := by
  native_decide

def divisor (a : Float) : Float := ((a + 1) - a) + 1

/-- floats/BladeFloatMirrorWitness.v `binary64_divisor_cancels`. -/
theorem binary64_divisor_cancels :
    ((divisor e16 == 1) = true) ∧ ((divisor (-2) == 2) = true) := by
  native_decide

def pairsum (a b : Float) : Float := a + b

/-- floats/BladeFloatMirrorWitness.v `binary64_tree_law_holds`. -/
theorem binary64_tree_law_holds :
    ((pairsum 2 (-e16) == -(pairsum e16 (-2))) = true) ∧ ((pairsum e16 (-e16) == 0) = true) := by
  native_decide

end Blade.Floats.FloatMirrorWitness
