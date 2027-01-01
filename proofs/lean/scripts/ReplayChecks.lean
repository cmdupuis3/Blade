import BladeProofs.IdentityReplay
import BladeProofs.KernelReplay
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

namespace IdentityChecks
open Blade.IdentityReplay Blade.StorageReplay

private def key : Certificate :=
  ⟨0, 1, 1, .i64, ⟨1, [6], [6], [.Neg, .Neg]⟩, ⟨1, [6], [6], []⟩, [0], false, false⟩
private def graph : Graph :=
  ⟨[⟨1, [], [], true, false, false⟩, ⟨2, [1], [], true, false, false⟩], [], [], []⟩

example : acceptsKey key = true := by decide +kernel
example : acceptsKey { key with version := 2 } = false := by decide +kernel
example : acceptsKey { key with negative := true } = false := by decide +kernel
example : acceptsKey { key with permutation := [1] } = false := by decide +kernel
example : acceptsKey { key with target := {key.target with axes := [7]} } = false := by decide +kernel
example : acceptsKey { key with source := {key.source with steps := [.Conj, .Conj]} } = false := by decide +kernel
example : selects key (.named 2 [.Neg]) [1, 2] = false := by decide +kernel
example : selects key (.named 2 [.Neg, .Neg]) [1] = false := by decide +kernel
example : selects key .mapped [1, 2] = false := by decide +kernel
example : materializes key none = false := by decide +kernel
example : materializes key (some 1) = false := by decide +kernel
example : materializes key (some 2) = true := by decide +kernel
example : readSite key graph [(2, [.Neg])] [.Neg] [1] = false := by decide +kernel
example : readSite key graph [(2, [.Neg])] [.Neg] [2] = false := by decide +kernel
example : readSite key graph [(2, [.Neg])] [.Neg] [1, 2] = true := by decide +kernel
example : readSite key graph [(2, [.Neg])] [.Conj] [1, 2] = false := by decide +kernel
example : readSite key graph [(3, [.Neg])] [.Neg] [1, 3] = false := by decide +kernel
example : Blade.StorageReplay.accepts {graph with assigned := [2]} [1,2] = false := by decide +kernel

private theorem stable : Stable graph [1, 2] := accepted_stability _ _ (by decide +kernel)
private theorem typed : Persistent key (.named 2 [.Neg, .Neg]) graph [1, 2] :=
  accepted_identity _ _ _ _ _ stable (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : Observed key graph [(2, [.Neg])] [.Neg] :=
  accepted_read _ _ _ _ _ typed.1 stable (by decide +kernel)

example : (neg .i64 (0x8000000000000000,0)).1 = 0x8000000000000000 := by decide +kernel
example : (neg .i32 (0x80000000,0)).1 = 0x80000000 := by decide +kernel
example : (neg .f64 (0,0)).1 = 0x8000000000000000 := by decide +kernel
example : (neg .f32 (0,0)).1 = 0x80000000 := by decide +kernel
example : star .c128 (neg .c128 (0,0)) = (0x8000000000000000,0) := by decide +kernel
example : (none : Option (Value .f64)).map (neg .f64) = none := rfl

end IdentityChecks

namespace BackendChecks
open Blade.BackendReplay

private def a : Ref := ⟨1, "A", .i64, .matrix 2 3⟩
private def b : Ref := ⟨2, "B", .i64, .matrix 2 3⟩
private def t : Ref := ⟨3, "T", .i64, .matrix 3 2⟩
private def x : Ref := ⟨4, "x", .i64, .scalar⟩
private def seed : Stmt :=
  .literal a [⟨1,"1"⟩,⟨2,"1"⟩,⟨3,"1"⟩,⟨4,"1"⟩,⟨5,"1"⟩,⟨6,"1"⟩]
private def snapshot (share : Bool) : List Stmt :=
  [seed, .copy b a share, .store a 1 0 ⟨7,"1LL"⟩, .load x b 1 0]
private def transposed : List Stmt :=
  [seed, .transpose t a false, .load x t 2 0]

-- The value of every literal is one. Losing a snapshot is still observable.
example : agrees [] {} (snapshot true) = false := by decide +kernel
example : agrees [] {} (snapshot false) = true := by decide +kernel
example : agrees [] {} [seed, .copy b a true, .store b 1 0 ⟨7,"1LL"⟩] = false := by decide +kernel
example : agrees [] {} [seed, .copy b a true, .load x b 0 2] = true := by decide +kernel
example : agrees [] {} [seed, .load x a 0 3] = false := by decide +kernel
example : agrees [] {} [seed, .transpose b a false] = false := by decide +kernel
example : agrees [] {} [seed, seed] = false := by decide +kernel
example : agrees [] {} [.copy b a true] = false := by decide +kernel
example : agrees [] {} [seed, .transpose t a true, .load x t 2 0] = true := by decide +kernel
example : copyOrder 3 2 true = [(0,0),(1,0),(2,0),(0,1),(1,1),(2,1)] := by decide +kernel
example : (copyOrder 257 2 true).drop 512 = [(256,0),(256,1)] := by decide +kernel
example : agrees [] {} transposed = true := by decide +kernel
example : ((transposed.flatMap lower).foldlM execute {}).bind (fun m => pool m t)
    = some [1, 4, 2, 5, 3, 6] := by decide +kernel
example : body (snapshot true) ≠ body (snapshot false) := by decide +kernel
example : render (.store a 1 0 ⟨7,"1LL"⟩) ≠ ["A[0LL][1LL] = 1LL;"] := by decide +kernel

end BackendChecks

namespace KernelChecks
open Blade.BackendReplay Blade.KernelReplay

private def a : Ref := ⟨1, "A", .i64, .vector 1000000⟩
private def b : Ref := ⟨2, "B", .i64, a.shape⟩
private def c : Ref := ⟨3, "C", .i64, .matrix 1000 1000⟩
private def x : Ref := ⟨4, "x", .i64, .scalar⟩
private def fill : Step := ⟨[], [⟨a, .grid "" "j" (.cast .i64 (.coord false))⟩], true⟩
private def pointwise (dst src : Ref) : Job :=
  ⟨dst, .flat [src] (.bin .sub (.point src) (.bin .mul (.point src) (.point src)))⟩
private def loadLast (i : Nat) : Step := ⟨[], [⟨x, .scalar (.fixed b 0 i)⟩], false⟩
private def finish : Step := ⟨[b], [pointwise b a], true⟩

-- These checks inspect only the schedule and expressions. Reduction of
-- a million loop iterations would exceed the default kernel budget.
example : valid [fill, finish, loadLast 999999] = true := by decide +kernel
example : valid [fill, finish, loadLast 1000000] = false := by decide +kernel
example : valid [fill, ⟨[b], [], false⟩] = false := by decide +kernel
example : valid [fill, ⟨[b], [], false⟩, loadLast 0, ⟨[],[pointwise b a],true⟩] = false := by decide +kernel
example : valid [fill, ⟨[b],[pointwise b b],true⟩] = false := by decide +kernel
example : valid [fill, ⟨[b],[pointwise b a, pointwise b a],true⟩] = false := by decide +kernel
example : valid [fill, ⟨[c],[pointwise c a],true⟩] = false := by decide +kernel
example : valid [fill, ⟨[b],[⟨b,.flat [a] (.bin .div (.point a) (.point a))⟩], true⟩] = false := by decide +kernel
example : visits true 257 2 1 256 1 := by decide +kernel
example : ¬ visits true 257 2 0 256 1 := by decide +kernel
example : ¬ visits true 257 2 1 257 0 := by decide +kernel
example : nest 3 (fun i j => i*10+j) (fun _ => 42) 2 5 = 12 := by decide +kernel
example : nest 3 (fun i j => i*10+j) (fun _ => 42) 2 6 = 42 := by decide +kernel

end KernelChecks
