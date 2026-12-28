import BladeProofs.TransposeReplay

/- Counterexamples to treating an empty swap sequence as sufficient evidence
for a binding copy or for a splice. Keep these independent of the optimizer. -/
open Blade.TransposeReplay Blade.StructuralCalls

private def innerSwap : Side := ⟨1, [4, 5], [5, 4], [.Swap 0 1]⟩
private def outerSwap : Side := ⟨2, [5, 4], [4, 5], [.Swap 0 1]⟩
private def directRead : Side := ⟨1, [4, 5], [4, 5], []⟩
private def chain := combined innerSwap outerSwap

example : accepts chain directRead = false := by decide +kernel
example : identityAt chain directRead 3 = true := by decide +kernel
example : identityAt chain directRead 1 = false := by decide +kernel
example : identityAt chain {directRead with root := 5} 3 = false := by decide +kernel
example : identityAt chain {directRead with resultAxes := [5, 4]} 3 = false := by decide +kernel
example : identityAt innerSwap directRead 3 = false := by decide +kernel

example : named innerSwap outerSwap [1, 2] = true := by decide +kernel
example : named innerSwap outerSwap [1] = false := by decide +kernel
example : named innerSwap outerSwap [2] = false := by decide +kernel
example : named innerSwap {outerSwap with axes := [4, 5]} [1, 2] = false := by decide +kernel
example : named innerSwap {outerSwap with root := 1} [1, 2] = false := by decide +kernel
