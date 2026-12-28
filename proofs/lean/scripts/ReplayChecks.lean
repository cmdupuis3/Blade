import BladeProofs.PayloadReplay
import BladeProofs.ComputationReplay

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

open Blade.PayloadReplay

private def anti : Side := ⟨1, [7], [7], [.Neg, .Neg]⟩
private def bare : Side := { anti with steps := [] }
example : acceptsPayload .anti64 anti bare 3 = true := by decide +kernel
example : acceptsPayload .anti64 {anti with steps := [.Neg]} bare 3 = false := by decide +kernel
example : acceptsPayload .hermitian128 anti bare 3 = false := by decide +kernel
example : acceptsPayload .complex128
    {chain with steps := [.Swap 0 1, .Conj, .Swap 1 0, .Conj]} directRead 3 = true := by decide +kernel
example : acceptsPayload .complex128
    {chain with steps := [.Swap 0 1, .Conj, .Swap 1 0]} directRead 3 = false := by decide +kernel
example : flip 0 = 0x8000000000000000 := by decide +kernel
example : flip (flip 0x7ff8000000001234) = 0x7ff8000000001234 := flip_twice _
example : (none : Option Cell).map negate = none := rfl

open Blade.IndexDomain Blade.ComputationReplay

private def rect : Domain := ⟨⟨11, 2⟩, ⟨12, 3⟩⟩
private def square : Domain := ⟨⟨11, 2⟩, ⟨12, 2⟩⟩
private def ordered : Walk := ⟨1, rect, rect.flip, ⟨1, true⟩⟩
private def permuted : Walk := ⟨1, rect, rect, ⟨1, false⟩⟩
example : ordered.accepts = true := by decide +kernel
example : permuted.accepts = true := by decide +kernel
example : ordered.original = ordered.actual := (accepted_walk _ (by decide +kernel : ordered.accepts = true)).2.2.2 rfl
example : permuted.original ≠ permuted.actual := by decide +kernel
example : ({ordered with loops := rect} : Walk).accepts = false := by decide +kernel
example : ({ordered with root := 3} : Walk).accepts = false := by decide +kernel
example : (⟨1, square, square, ⟨1, true⟩⟩ : Walk).accepts = false := by decide +kernel
example : (⟨1, rect, ⟨⟨11,2⟩,⟨12,4⟩⟩, ⟨1,false⟩⟩ : Walk).accepts = false := by decide +kernel
example : (⟨⟨1, 0⟩, ⟨2, 5⟩⟩ : Domain).cells = [] := by decide +kernel

private def valid : Facts := ⟨.addF64, true, false, false, false, true, true, true⟩
example : Licensed permuted valid :=
  licensed_fold _ _ (accepted_walk _ (by decide +kernel)) (by decide +kernel)
example : ¬ MayReorder {valid with repro := true} := by decide +kernel
example : ¬ MayReorder {valid with total := false} := by decide +kernel
example : ¬ MayReorder {valid with mapTotal := false} := by decide +kernel
example : ¬ MayReorder {valid with writes := true} := by decide +kernel
example : ¬ Safe {valid with foreignRead := true} := by decide +kernel
example : ¬ Safe {valid with stored := false} := by decide +kernel
example : Strict ordered {valid with repro := true, total := false, mapped := false} :=
  strict_fold _ _ (accepted_walk _ (by decide +kernel)) (by decide +kernel)
example : Wrapped permuted {valid with op := .addI64, mapped := false} :=
  wrap_add _ _ (accepted_walk _ (by decide +kernel)) (by decide +kernel)
example : ¬ Licensed permuted {valid with op := .other} := by
  intro h
  cases h.2.1 <;> contradiction

private def point : Point :=
  ⟨rect.flip, rect.flip, [⟨rect, ⟨1, true⟩⟩, ⟨rect.flip, ⟨2, false⟩⟩],
    [⟨1, true⟩, ⟨2, false⟩]⟩
example : point.accepts [1] = true := by decide +kernel
example : point.accepts [2] = false := by decide +kernel
example : ({point with reads := point.reads.reverse} : Point).accepts [1] = false := by decide +kernel
example : ({point with loops := rect} : Point).accepts [1] = false := by decide +kernel
