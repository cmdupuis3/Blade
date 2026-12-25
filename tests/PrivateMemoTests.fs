// The private memo v1's PLAN (decision-6 round, lead rulings L13 / L16 / L18; survey S5 B.7;
// src/OptimizePrivateMemo.fs, `blade plan` rule `private-memo v1`, knob BLADE_PRIVATE_MEMO).
//
// The corpus witnesses tests/corpus/private-memo pin the VALUES (the same in every lane with or without
// the memo: no lane emits it yet); this block pins each witness's DECISION -- applied with its fill mode
// and uses, or declined with its first failed condition -- so a plan that silently stops applying, or
// starts applying where it must not, fails here. Inline programs pin what the corpus cannot run: a cuda
// kernel's decline, an escaping use, the gate, and the storage gate's two G364 programs (their values, memo
// on and off in both compiled lanes, are CLI cases in src/CliSelfTests.fs). The slot table checks, per memo behaviour, that a witness's emitted C++ declares `__blade_memo<id>` and its LLVM module `@blade_memo_<id>`. Lowering and emission only, no toolchain. `blade test private-memo-plan`.
module Blade.Tests.PrivateMemoTests

open System
open System.IO
open Blade
open Blade.Lowering
open Blade.Tests.TestHarness

/// Every decision lowering records for `src`.
let private decisionsOf (src: string) : Result<Blade.Effects.Decision list, string> =
    Blade.Effects.Decisions.start ()
    let r =
        match lower src with
        | Error e -> Error ($"lower: {e}")
        | Ok _ -> Ok (Blade.Effects.Decisions.drain ())
    Blade.Effects.Decisions.drain () |> ignore
    r

/// Every decision lowering records for a MULTI-FILE corpus test (tests/corpus/multifile/<dir>): each member is
/// copied under its module's name into a private temporary directory, where `import` finds it, and the member
/// declaring `module Main` is lowered.
let private decisionsOfMultifile (dir: string) : Result<Blade.Effects.Decision list, string> =
    let tmp = Path.Combine(Path.GetTempPath(), "blade-private-memo-plan-" + Guid.NewGuid().ToString("N"))
    Directory.CreateDirectory tmp |> ignore
    try
        let mutable mainPath : string option = None
        for f in Directory.GetFiles(dir, "*.blade") do
            let text = File.ReadAllText f
            let m = Text.RegularExpressions.Regex.Match(text, @"(?m)^module (\w+)")
            if m.Success then
                let dest = Path.Combine(tmp, m.Groups[1].Value + ".blade")
                File.WriteAllText(dest, text)
                if m.Groups[1].Value = "Main" then mainPath <- Some dest
        match mainPath with
        | None -> Error $"no `module Main` member in {dir}"
        | Some p ->
            Blade.Effects.Decisions.start ()
            let r =
                match fst (lowerFileDiag p (File.ReadAllText p)) with
                | Error ds -> Error ("lower: " + (ds |> List.map (fun d -> d.Code + " " + d.Message) |> String.concat "; "))
                | Ok _ -> Ok (Blade.Effects.Decisions.drain ())
            Blade.Effects.Decisions.drain () |> ignore
            r
    finally
        try Directory.Delete(tmp, true) with :? IOException | :? UnauthorizedAccessException -> ()


/// Run `f` with the environment variable `var` set to `value`, restoring it
/// (the gate is read per call).
let private withGate (var: string) (value: string | null) (f: unit -> 'a) : 'a =
    let prior = Environment.GetEnvironmentVariable var
    Environment.SetEnvironmentVariable(var, value)
    try f () finally Environment.SetEnvironmentVariable(var, prior)

/// What one record must say: applied with every listed evidence substring, or
/// declined with a reason containing the text (and every listed evidence substring).
type private Want =
    | WantApplied of string list
    | WantDeclined of string * string list

let private matches (want: Want) (d: Blade.Effects.Decision) : bool =
    let hasAll (subs: string list) = subs |> List.forall (fun s -> d.Evidence |> List.exists (fun e -> e.Contains s))
    match want, d.Outcome with
    | WantApplied subs, Blade.Effects.Applied -> hasAll subs
    | WantDeclined (why, subs), Blade.Effects.Declined r -> r.Contains why && hasAll subs
    | _ -> false

/// A Want in words (for a failure line).
let private wantText (w: Want) =
    match w with
    | WantApplied subs -> "is applied with " + String.concat " / " subs
    | WantDeclined (why, subs) -> "is declined -- " + why + (if subs.IsEmpty then "" else " [" + String.concat " / " subs + "]")

/// (multifile corpus directory, the record's subject prefix, what it must say): a deferred map of an IMPORTED
/// module read privately by that module's own functions (reviewer pass 2).
let private multifileTable : (string * string * Want) list =
    [ "120_private_memo_imported_map_two_library_functions", "MemoLib.g",
          WantApplied [ "one slot (fill mode lazy)"; "1 x positional read in `rd`"; "1 x positional read in `rd2`" ]
      "121_private_memo_imported_map_library_function_as_kernel", "MemoLib.g",
          WantApplied [ "1 x positional read in `rd`" ]
      "122_private_memo_imported_map_may_fail_aborts_at_caller", "MemoLib.g",
          WantApplied [ "one slot (fill mode lazy)"; "1 x positional read in `rd`" ]
      "123_private_memo_imported_map_forced_at_library_top_level", "MemoLib.g",
          WantApplied [ "1 x positional read in `rd`" ]
      "124_private_memo_two_modules_same_map_name", "MemoA.g",
          WantApplied [ "1 x positional read in `rd`" ]
      "124_private_memo_two_modules_same_map_name", "MemoB.g",
          WantApplied [ "1 x positional read in `rd`" ]
      "125_private_memo_imported_map_also_named_by_importer", "MemoLib.g",
          WantDeclined ("`MemoLib.g` is named by another module", [])
      "126_private_memo_imported_map_read_under_importer_omp_team", "MemoLib.g",
          WantApplied [ "one slot (fill mode locked)"; "is not a site this module shows" ] ]

/// (corpus file, the record's subject prefix, what it must say).
let private corpusTable : (string * string * Want) list =
    [ "001_applied_function_three_calls.blade", "g2",
          WantApplied [ "one slot (fill mode eager)"; "1 x positional read in `f`"; "slot: 5 cells x 8 bytes = 40 bytes, held to the end of main"
                        "no module-level force"; "fill mode eager: `g2` and every deferred value its producer reads are total (IRTotality)" ]
      "002_applied_lambda_call.blade", "g2",
          WantApplied [ "one slot (fill mode eager)"; "x positional read in `h`"; "shared with the module-level force at `g0`" ]
      "003_applied_alias_class.blade", "g2",
          WantApplied [ "one slot for the alias class `g2`, `g3`"; "2 x positional read in `f`" ]
      "004_declined_block_local_map.blade", "__v",
          WantDeclined ("is not a top-level deferred map of this module (a map local to the block of `s7`", [])
      "005_declined_no_private_use.blade", "g2",
          WantDeclined ("no callable body evaluates `g2` privately", [])
      "006_applied_input_written_after_last_use.blade", "g2",
          WantApplied [ "the borrow judgment accepted the program with `g2` a borrower" ]
      "007_parallel_total_before_team.blade", "g2",
          WantApplied [ "one slot (fill mode eager)"; "filled at the map's binding"; "are total (IRTotality)" ]
      "008_parallel_mayfail_locked.blade", "gi",
          WantApplied [ "one slot (fill mode locked)"; "is not proved total"; "under a critical section" ]
      "009_kernel_named_function.blade", "g2",
          WantApplied [ "x positional read in `kf`" ]
      "010_kernel_lambda_capture.blade", "g2",
          WantApplied [ "(kernel of a traversal at main's top level)"; "shared with the module-level force at `g0`" ]
      // G415: what a TOP-LEVEL map's totality reading proves beyond the shared whitelist, and the negative twins
      "203_eager_map_over_total_maps.blade", "v",
          WantApplied [ "one slot (fill mode eager)" ]
      "203_eager_map_over_total_maps.blade", "u",
          WantApplied [ "one slot (fill mode eager)" ]
      "204_map_over_failing_map_stays_lazy.blade", "v",
          WantApplied [ "one slot (fill mode lazy)" ]
      "206_eager_map_with_row_kernels.blade", "t",
          WantApplied [ "one slot (fill mode eager)" ]
      "206_eager_map_with_row_kernels.blade", "e",
          WantApplied [ "one slot (fill mode eager)" ]
      "207_map_with_dividing_row_kernel_stays_lazy.blade", "t",
          WantApplied [ "one slot (fill mode lazy)" ]
      "208_eager_map_reading_an_unnamed_axis.blade", "v",
          WantApplied [ "one slot (fill mode eager)" ]
      "209_map_past_an_unnamed_axis_stays_lazy.blade", "v",
          WantApplied [ "one slot (fill mode lazy)" ]
      "213_map_over_an_array_bound_again_shorter_aborts.blade", "v",
          WantApplied [ "one slot (fill mode lazy)" ]
      "212_failing_kernel_over_a_chosen_array_stays_lazy.blade", "v",
          WantApplied [ "one slot (fill mode lazy)" ]
      // G984: arrays walked together must be proved equal in length (OptimizeStorage.coIterationAgrees)
      "215_zip_of_run_time_lengths_waits_for_its_branch.blade", "m",
          WantApplied [ "one slot (fill mode lazy)" ]
      "215_zip_of_run_time_lengths_waits_for_its_branch.blade", "w",
          WantApplied [ "one slot (fill mode lazy)" ]
      "217_zip_of_equal_lengths_is_filled_eagerly.blade", "lit",
          WantApplied [ "one slot (fill mode eager)" ]
      "217_zip_of_equal_lengths_is_filled_eagerly.blade", "same",
          WantApplied [ "one slot (fill mode eager)" ]
      "217_zip_of_equal_lengths_is_filled_eagerly.blade", "mapped",
          WantApplied [ "one slot (fill mode eager)" ]
      "217_zip_of_equal_lengths_is_filled_eagerly.blade", "ranges",
          WantApplied [ "one slot (fill mode eager)" ]
      "217_zip_of_equal_lengths_is_filled_eagerly.blade", "fair",
          WantApplied [ "one slot (fill mode lazy)" ]
      "218_zip_whose_length_source_changed_stays_lazy.blade", "m",
          WantApplied [ "one slot (fill mode lazy)" ]
      "218_zip_whose_length_source_changed_stays_lazy.blade", "v",
          WantApplied [ "one slot (fill mode lazy)" ]
      "214_lazy_map_that_can_fail_over_eager_map.blade", "v",
          WantApplied [ "one slot (fill mode eager)" ]
      "214_lazy_map_that_can_fail_over_eager_map.blade", "w",
          WantApplied [ "one slot (fill mode lazy)" ]
      "211_eager_maps_over_values_built_by_their_statement.blade", "m1",
          WantApplied [ "one slot (fill mode eager)" ]
      "211_eager_maps_over_values_built_by_their_statement.blade", "m2",
          WantApplied [ "one slot (fill mode eager)" ]
      "211_eager_maps_over_values_built_by_their_statement.blade", "m3",
          WantApplied [ "one slot (fill mode eager)" ]
      "211_eager_maps_over_values_built_by_their_statement.blade", "m4",
          WantApplied [ "one slot (fill mode eager)" ]
      "211_eager_maps_over_values_built_by_their_statement.blade", "m5",
          WantApplied [ "one slot (fill mode eager)" ]
      // G413: folds of rows, and lengths only the run knows (OptimizeStorage.runTimeLengths)
      "225_eager_maps_folding_rows.blade", "t",
          WantApplied [ "one slot (fill mode eager)" ]
      "225_eager_maps_folding_rows.blade", "s",
          WantApplied [ "one slot (fill mode eager)" ]
      "226_eager_maps_over_an_array_of_run_time_length.blade", "t",
          WantApplied [ "one slot (fill mode eager)" ]
      "226_eager_maps_over_an_array_of_run_time_length.blade", "w",
          WantApplied [ "one slot (fill mode eager)" ]
      "226_eager_maps_over_an_array_of_run_time_length.blade", "v",
          WantApplied [ "one slot (fill mode eager)" ]
      "227_maps_over_run_time_lengths_that_may_differ_stay_lazy.blade", "t",
          WantApplied [ "one slot (fill mode lazy)" ]
      "227_maps_over_run_time_lengths_that_may_differ_stay_lazy.blade", "m",
          WantApplied [ "one slot (fill mode lazy)" ]
      "227_maps_over_run_time_lengths_that_may_differ_stay_lazy.blade", "e",
          WantApplied [ "one slot (fill mode lazy)" ]
      "224_packed_map_that_fails_aborts_at_its_fold.blade", "t",
          WantApplied [ "one slot (fill mode lazy)" ]
      // L19 (c): one admitted witness per class the never-written closure declined; the twins 014-016 are
      // refused BL4005 by the borrow judgment and never reach a plan
      "011_borrow_class_writes_other_storage.blade", "seen",
          WantApplied [ "x positional read in `run`"; "the borrow judgment accepted the program" ]
      "012_borrow_class_fresh_local_storage.blade", "g",
          WantApplied [ "positional read in `run`"; "the borrow judgment accepted the program" ]
      "013_borrow_class_closure_call.blade", "d",
          WantApplied [ "the borrow judgment accepted the program" ]
      // the lead's two forms of a code-carrying let: a block-let loop object, an `if`-selected callable
      // (their BL4005 twins 018 and 068 never reach a plan)
      "017_borrow_class_loop_object_block_let.blade", "g2",
          WantApplied [ "x positional read in `lambda in L`"; "the borrow judgment accepted the program" ]
      "019_borrow_class_if_selected_callable.blade", "g2",
          WantApplied [ "x positional read in `lambda in k`"; "the borrow judgment accepted the program" ]
      // L26: the storage gate -- a callable that may hand out storage it does not allocate, in a program that
      // writes, declines every map; a fresh-returning callable beside a write, or an aliasing one with no write,
      // leaves the memo standing
      // (the two programs whose write reaches the aliased storage, ledger G364, are the inline cases below)
      "070_storage_gate_declines_aliasing_callable_unrelated_write.blade", "g",
          WantDeclined ("callable storage independence is unproved and the program may mutate storage (`whole` may return array storage it does not allocate", [])
      "071_storage_gate_declines_passed_through_alias_unrelated_write.blade", "g",
          WantDeclined ("callable storage independence is unproved and the program may mutate storage (`pass` may return array storage it does not allocate", [])
      "072_storage_gate_fresh_return_with_write_applied.blade", "g",
          WantApplied [ "storage independence (L26): every callable that returns an array returns storage it allocates" ]
      "073_storage_gate_alias_return_without_write_applied.blade", "g",
          WantApplied [ "storage independence (L26): the program writes no array storage" ]
      "074_storage_gate_declines_tuple_member_alias.blade", "g",
          WantDeclined ("(`both` may return array storage it does not allocate", [])
      "075_storage_gate_declines_unproved_recursion.blade", "g",
          WantDeclined ("(`build` may return array storage it does not allocate", [])
      // review F1: a `<operand> |> compute` the borrow judgment took as detached without proof is the gate's
      // second half (the defect programs whose write reaches the aliased storage are the inline cases below)
      "077_if_selected_compute_is_a_copy.blade", "g",
          WantApplied [ "1 x positional read in `rd`" ]
      "078_block_compute_is_a_copy.blade", "g",
          WantApplied [ "1 x positional read in `rd`" ]
      "079_storage_gate_proved_fresh_compute_applied.blade", "g",
          WantApplied [ "and every computed operand is proved to allocate its result" ] ]

/// A total map read by a function a `cuda` kernel calls: declined (device-visible storage is not designed).
let private cudaSource =
    "type I = Idx<5>\n\
     let r1: Array<Float64 like I> = [1.0, 0.0, 2.0, 0.0, 1.0]\n\
     let g2 = method_for(r1) <@> lambda(v) -> v * 3.0 + 1.0\n\
     function h(q: Float64) -> Float64 = q + g2(1)\n\
     function dev(xs: Float64^1) -> Float64^1 = method_for(xs) <@> lambda(x) where cuda -> h(x) |> compute\n\
     let ys = dev(r1)\n"

/// The storage gate (lead ruling L26): `whole` returns `arr` and `pass` its parameter, and the program writes an
/// array, so the plan declines the memo. Since 2026-12-16 the caller's array is a copy (ledger G364), so the write
/// reaches nothing `g` reads and the gate costs speed only; src/CliSelfTests.fs runs both programs with the memo
/// on and off in the C++ and the LLVM lane (the same values: a = 10, b = 10).
let private gateWholeSource =
    "type I = Idx<4>\n\
     let arr: Array<Int64 like I> = [1, 2, 3, 4]\n\
     let g = method_for(arr) <@> lambda(v) -> v * 10\n\
     function whole() -> Array<Int64 like I> = arr\n\
     function rd(i: Nat<I>) -> Int64 = g(i)\n\
     let a = rd(0)\n\
     let mut w = whole() |> compute\n\
     w(0) = 100\n\
     let b = rd(0)\n\
     let c = arr(0)\n"

let private gatePassSource =
    "type I = Idx<4>\n\
     let mut arr: Array<Int64 like I> = [1, 2, 3, 4]\n\
     function pass(x: Array<Int64 like I>) -> Array<Int64 like I> = x\n\
     let u = pass(arr) |> compute\n\
     let g = method_for(u) <@> lambda(v) -> v * 10\n\
     function rd(i: Nat<I>) -> Int64 = g(i)\n\
     let a = rd(0)\n\
     arr(0) = 100\n\
     let b = rd(0)\n"

/// Review F1's four programs: `(if ..) |> compute` and a block under compute are copies of `x` (ledger G364; they
/// handed out `x` itself until 2026-12-16), so `w(0) = 7` reaches nothing the deferred map `g` reads and the memo
/// applies; src/CliSelfTests.fs runs the four with the memo on and off in the C++ and the LLVM lane.
let private f1IfMayFailSource =
    "type I = Idx<3>\n\
     let mut x: Array<Int64 like I> = [1, 2, 3]\n\
     let ys: Array<Int64 like I> = [10, 20, 30]\n\
     let c: Int64 = 1\n\
     let g = method_for(x) <@> lambda(v) -> 840 / v\n\
     function rd(q: Int64) -> Int64 = q + g(0)\n\
     let a = rd(1)\n\
     let mut w = (if c > 0 then x else ys) |> compute\n\
     w(0) = 7\n\
     let b = rd(1)\n\
     let x0 = x(0)\n"

let private f1BlockMayFailSource =
    "type I = Idx<3>\n\
     let mut x: Array<Int64 like I> = [1, 2, 3]\n\
     let g = method_for(x) <@> lambda(v) -> 840 / v\n\
     function rd(q: Int64) -> Int64 = q + g(0)\n\
     let a = rd(1)\n\
     let mut w = { let t = 1\n    x } |> compute\n\
     w(0) = 7\n\
     let b = rd(1)\n\
     let x0 = x(0)\n"

let private f1IfTotalSource =
    "type I = Idx<3>\n\
     type J = Idx<2>\n\
     let mut x: Array<Float64 like I> = [1.0, 2.0, 3.0]\n\
     let ys: Array<Float64 like I> = [10.0, 20.0, 30.0]\n\
     let mut x2: Array<Float64 like J, I> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n\
     let c: Int64 = 1\n\
     let g = method_for(x) <@> lambda(v) -> v * 10.0\n\
     let g2 = method_for(x2) <@> lambda(v) -> v * 10.0\n\
     function rd(q: Float64) -> Float64 = q + g(0) + g2(0, 0)\n\
     let a = rd(1.0)\n\
     let mut w = (if c > 0 then x else ys) |> compute\n\
     w(0) = 7.0\n\
     let b = rd(1.0)\n\
     let x0 = x(0) + x2(0, 0)\n"

let private f1BlockTotalSource =
    "type I = Idx<3>\n\
     type J = Idx<2>\n\
     let mut x: Array<Float64 like I> = [1.0, 2.0, 3.0]\n\
     let ys: Array<Float64 like I> = [10.0, 20.0, 30.0]\n\
     let mut x2: Array<Float64 like J, I> = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]\n\
     let c: Int64 = 1\n\
     let g = method_for(x) <@> lambda(v) -> v * 10.0\n\
     let g2 = method_for(x2) <@> lambda(v) -> v * 10.0\n\
     function rd(q: Float64) -> Float64 = q + g(0) + g2(0, 0)\n\
     let a = rd(1.0)\n\
     let mut w = { let t = 1\n    x } |> compute\n\
     w(0) = 7.0\n\
     let b = rd(1.0)\n\
     let x0 = x(0) + x2(0, 0)\n"

/// A use that RETURNS the map whole: admitted, the use an escaping one (the emitters hand out a copy).
let private escapeSource =
    "type I = Idx<5>\n\
     let r1: Array<Float64 like I> = [1.0, 0.0, 2.0, 0.0, 1.0]\n\
     let g2 = method_for(r1) <@> lambda(v) -> v * 3.0 + 1.0\n\
     function f(k: Nat<I>) -> Float64 = g2(k)\n\
     function e() -> Float64^1 = g2\n\
     let a = f(0) + f(1)\n\
     let b = reduce(e(), (+))\n"

/// The SLOT each memo behaviour is witnessed by, in each compiled lane's emitted text (reviewer L2: a total map
/// read one cell at a time declares no slot, so a witness over such a map proves nothing about the slot). Per
/// behaviour one witness whose producer may fail or is read whole: (corpus file, behaviour, the C++ slot is
/// emitted, the LLVM lane: Some true = a slot, Some false = no slot, None = the lane declines the program).
let private slotTable : (string * string * bool * bool option) list =
    [ "002_applied_lambda_call.blade", "lazy fill", true, Some true
      "060_kernel_cells_read_the_slot.blade", "lazy fill, a kernel over its cells", true, Some true
      "007_parallel_total_before_team.blade", "eager fill, read under an omp team (L30: both lanes fill the slot at the binding)", true, Some true
      "008_parallel_mayfail_locked.blade", "locked fill", true, Some true
      "023_locked_fill_omp_kernel.blade", "locked fill through a called function", true, Some true
      "025_copy_on_escape_returned_map.blade", "copy on escape", true, Some true
      "034_compact_slot_sym_total_argument_in_place.blade", "compact Sym slot", true, Some true
      "035_compact_slot_sym_mayfail_locked_fill.blade", "compact Sym slot, locked fill", true, Some true
      "036_compact_slot_antisym_signed_read.blade", "compact Antisym slot", true, Some true
      "038_compact_slot_copy_on_escape.blade", "compact copy on escape", true, Some true
      "085_compact_slot_hermitian_mayfail.blade", "compact Hermitian slot (the LLVM lane has no complex arrays)", true, None
      "003_applied_alias_class.blade", "one slot for an alias class", true, Some true
      "066_alias_class_one_slot.blade", "one slot for an alias class", true, Some true
      "079_storage_gate_proved_fresh_compute_applied.blade", "the storage gate applied beside a write", true, Some true
      "086_function_kernel_reads_mayfail_map_through_slot.blade", "a kernel in a function body", true, Some true
      "087_lazy_fill_kernel_reads_mayfail_map_per_cell.blade", "lazy fill, a lambda kernel per cell", true, Some true ]

/// The slot declarations of one lane's emitted text, or the lane's refusal.
let private slotsOf (lane: string) (src: string) : Result<bool, string> =
    match lower src with
    | Error e -> Error ($"lower: {e}")
    | Ok ir ->
        if lane = "cpp" then
            let (cpp, _) = CodeGen.genSelfContainedProgramFromIR ir "pm_slot"
            CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
            Ok (Text.RegularExpressions.Regex.IsMatch(cpp, @"(?m)^\s*static [^\n]*\b__blade_memo\d+\b"))
        else
            match IRValidate.validateIR ir with
            | Error errs -> Error ("IR validation: " + String.concat "; " errs)
            | Ok ir ->
                match (try EmitLlvm.tryEmitProgramNamed "pm_slot" ir with ex -> Error ("raised: " + ex.Message)) with
                | Error why -> Error ("declined: " + why)
                | Ok ll -> Ok (Text.RegularExpressions.Regex.IsMatch(ll, @"(?m)^@blade_memo_\d+ = "))

/// (corpus file, the subjects of its `one-cell-read v1` records in order, what each must say). The rule is the C++
/// emitter's (CodeGen.rewriteOneCellReads) and its values are the same with BLADE_ONE_CELL_READ=0, so only the
/// record can tell that it stopped applying.
let private oneCellTable : (string * (string * Want) list) list =
    [ "080_one_cell_offset_range_lambda.blade",
          [ "g", WantApplied [ "(a read in `h`) evaluates `g`'s kernel at the read cell" ]
            "gn", WantApplied [ "(a read in `hn`) evaluates `gn`'s kernel at the read cell" ] ]
      "081_one_cell_offset_range_kernel.blade",
          [ ("g0", WantDeclined ("the read can run repeatedly in one statement", [])) ]
      "082_one_cell_typed_ranges.blade",
          [ "g", WantApplied [ "evaluates `g`'s kernel at the read cell" ]
            "g3", WantApplied [ "evaluates `g3`'s kernel at the read cell" ] ]
      "083_one_cell_declined_range_forms.blade",
          [ "g", WantDeclined ("the map may fail (IRTotality)", [])
            "g2", WantDeclined ("a range over several slots", []) ] ]

/// The `one-cell-read v1` records the C++ emitter makes for `src`.
let private oneCellDecisions (src: string) : Result<Blade.Effects.Decision list, string> =
    match lower src with
    | Error e -> Error ($"lower: {e}")
    | Ok ir ->
        Blade.Effects.Decisions.start ()
        try
            try
                CodeGen.genSelfContainedProgramFromIR ir "one_cell" |> ignore
                CodeGen.takeUnhandledIRNodeDiagnostics () |> ignore
                Ok (Blade.Effects.Decisions.drain () |> List.filter (fun d -> d.Rule = "one-cell-read"))
            with ex when not (Blade.Failure.mustSurface ex) -> Error ($"emission raised: {ex.Message}")
        finally Blade.Effects.Decisions.drain () |> ignore

let runPrivateMemoTests () : BlockResult =
    let blockName = "Private Memo Plan"
    printHeader "Private memo v1: the plan's record per witness (decision-6 round, L13)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable names = []
    let mutable skipped = 0
    let check (name: string) (ok: bool) (detail: string) =
        if ok then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            names <- names @ [ name ]
            resultLine Fail name detail
    let mine (ds: Blade.Effects.Decision list) (subject: string) =
        ds |> List.filter (fun d -> d.Rule = "private-memo" && d.Subject.StartsWith subject)
    let seen (ds: Blade.Effects.Decision list) = ds |> List.map Blade.Effects.Decisions.render |> String.concat " | "
    let oneOf (name: string) (decisions: Result<Blade.Effects.Decision list, string>) (subject: string) (want: Want) =
        match decisions with
        | Error e -> check name false e
        | Ok ds ->
            match mine ds subject with
            | [ d ] when matches want d -> check name true (Blade.Effects.Decisions.render d)
            // L19: until the borrow judgment publishes its facts (Lowering, lane f's entry point), condition 5
            // fails closed for every map; a witness that needs the facts waits for them
            | [ d ] when (match d.Outcome with Blade.Effects.Declined why -> why.Contains "published no facts" | _ -> false) ->
                skipped <- skipped + 1
                resultLine Skip name "waits for the borrow judgment's facts (OptimizePlans.publishBorrowFacts from Lowering.judgeBorrows, L19)"
            | rs -> check name false ($"wanted one record of `{subject}` that {wantText want}; saw: {seen rs}")
    let one (name: string) (src: string) (subject: string) (want: Want) = oneOf name (decisionsOf src) subject want
    let dir = Path.Combine("tests", "corpus", "private-memo")
    let prior = Environment.GetEnvironmentVariable "BLADE_PRIVATE_MEMO"
    Environment.SetEnvironmentVariable("BLADE_PRIVATE_MEMO", null)
    try
        for (file, subject, want) in corpusTable do
            let path = Path.Combine(dir, file)
            let name = $"private_memo_plan: {file}"
            if not (File.Exists path) then check name false $"missing {path} (run from the repo root)"
            else one name (File.ReadAllText path) subject want
        for (sub, subject, want) in multifileTable do
            let path = Path.Combine("tests", "corpus", "multifile", sub)
            let name = $"private_memo_plan: multifile/{sub} ({subject})"
            if not (Directory.Exists path) then check name false $"missing {path} (run from the repo root)"
            else oneOf name (decisionsOfMultifile path) subject want
        one "private_memo_plan: a total map read under a cuda kernel is declined" cudaSource "g2"
            (WantDeclined ("is read privately inside a cuda kernel", []))
        one "private_memo_plan: a write through a returned module array (G364): the storage gate declines" gateWholeSource "g"
            (WantDeclined ("callable storage independence is unproved and the program may mutate storage (`whole` may return array storage it does not allocate", []))
        one "private_memo_plan: a map over a passed-through alias, then a write (G364): the storage gate declines" gatePassSource "g"
            (WantDeclined ("callable storage independence is unproved and the program may mutate storage (`pass` may return array storage it does not allocate", []))
        one "private_memo_plan: an if-selected compute of a may-fail map's input, then a write (review F1): a copy, so the memo applies" f1IfMayFailSource "g"
            (WantApplied [ "1 x positional read in `rd`" ])
        one "private_memo_plan: a block compute of a may-fail map's input, then a write (review F1): a copy, so the memo applies" f1BlockMayFailSource "g"
            (WantApplied [ "1 x positional read in `rd`" ])
        one "private_memo_plan: an if-selected compute of a total map's input, then a write (review F1): a copy, so the memo applies" f1IfTotalSource "g2"
            (WantApplied [ "1 x positional read in `rd`" ])
        one "private_memo_plan: a block compute of a total map's input, then a write (review F1): a copy, so the memo applies" f1BlockTotalSource "g2"
            (WantApplied [ "1 x positional read in `rd`" ])
        one "private_memo_plan: a use returning the map whole escapes (a copy of the slot)" escapeSource "g2"
            (WantApplied [ "1 x escaping use, a copy of the slot (returned whole) in `e`"; "1 use(s) hand out a copy of the slot" ])
        // L30 (the eager fill) over a PROVIDER-BACKED operand: a streamed read (`|> .stream`, or a Chunked axis
        // over one) is never materialized -- the store is read while the map is traversed, and a missing chunk /
        // missing value fails there (an untaken use never fails), so the fill stays lazy; a materialized read
        // (`|> .read`) is stored at its binding and fails there, memo or not, so the fill may be eager
        let providerCase (name: string) (src: string) (want: Want) =
            match decisionsOf src with
            | Error e when e.Contains "netcdf" || e.Contains "NetCDF" ->
                skipped <- skipped + 1
                resultLine Skip name ("the NetCDF library is not available: " + e)
            | r -> oneOf name r "g" want
        let cellMap (head: string) =
            head + "let g = method_for(A) <@> lambda(x: Float64) -> x * 2.0\nfunction rd(i: Int64) -> Float64 = g(i, 1)\nlet a = rd(0)\n"
        let streamedWhy = "not eager: the operand `A` is not proved stored: `A` is a streamed provider read (never materialized)"
        providerCase "private_memo_plan: a map over a streamed Zarr read is not filled eagerly"
            (cellMap "import zarr as z\nlet sd = z.load(\"tests/fixtures/zarr_stores/zarr_strm\")\nlet A = sd.vars.A |> z.stream\n")
            (WantApplied [ "one slot (fill mode lazy)"; streamedWhy ])
        providerCase "private_memo_plan: a map over an `if` between streamed Zarr reads is not filled eagerly (G415)"
            ("import zarr as z\nlet sd = z.load(\"tests/fixtures/zarr_stores/zarr_strm\")\nlet S = sd.vars.A |> z.stream\nlet n: Int64 = 3\n"
             + cellMap "let A = if n > 2 then S else S\n")
            (WantApplied [ "one slot (fill mode lazy)" ])
        providerCase "private_memo_plan: a map over a materialized Zarr read is filled eagerly"
            (cellMap "import zarr as z\nlet sd = z.load(\"tests/fixtures/zarr_stores/zarr_strm\")\nlet A = sd.vars.A |> z.read\n")
            (WantApplied [ "one slot (fill mode eager)" ])
        providerCase "private_memo_plan: a map over a streamed Chunked<.., store> axis is not filled eagerly"
            ("import zarr as z\nlet sample = z.load(\"tests/fixtures/zarr_stores/zarr_segments\")\ntype CX = Chunked<sample.index.x, store>\n"
             + "let A: Array<Float64 like CX> = sample.vars.A |> z.stream\nlet g = method_for(A) <@> lambda(v: Float64) -> v * 2.0\n"
             + "function rd(i: Int64) -> Float64 = g(i)\nlet a = rd(0)\n")
            (WantApplied [ "one slot (fill mode lazy)"; streamedWhy ])
        providerCase "private_memo_plan: a map over a streamed NetCDF read is not filled eagerly"
            ("import netcdf as nc\nlet m = nc.load(\"tests/fixtures/missing.nc\")\nlet A = m.vars.ok |> nc.stream\n"
             + "let g = method_for(A) <@> lambda(x: Array<Float64 like m.index.c>) -> x(0) * 2.0\nfunction rd(i: Int64) -> Float64 = g(i)\nlet a = rd(0)\n")
            (WantApplied [ "one slot (fill mode lazy)" ])
        providerCase "private_memo_plan: a map over a materialized NetCDF read is filled eagerly"
            (cellMap "import netcdf as nc\nlet m = nc.load(\"tests/fixtures/missing.nc\")\nlet A = m.vars.ok |> nc.read\n")
            (WantApplied [ "one slot (fill mode eager)" ])
        providerCase "private_memo_plan: a map over a CSV read (materialized; CSV has no stream) is filled eagerly"
            (cellMap "import csv as c\nlet m = c.load(\"tests/fixtures/csv_files/lw_grid.csv\")\nlet A = m.vars.data |> c.read\n")
            (WantApplied [ "one slot (fill mode eager)" ])
        for (file, wants) in oneCellTable do
            let path = Path.Combine(dir, file)
            let name = $"one_cell_read_plan: {file}"
            if not (File.Exists path) then check name false $"missing {path} (run from the repo root)"
            else
            match oneCellDecisions (File.ReadAllText path) with
            | Error e -> check name false e
            | Ok ds ->
                let ok =
                    ds.Length = wants.Length
                    && List.forall2 (fun (subject: string, want) (d: Blade.Effects.Decision) -> d.Subject.Split(' ')[0] = subject && matches want d) wants ds
                let wanted = wants |> List.map (fun (subject, want) -> $"`{subject}` {wantText want}") |> String.concat "; "
                check name ok (if ok then seen ds else $"wanted {wanted}; saw: {seen ds}")
        for (file, behaviour, wantCpp, wantLlvm) in slotTable do
            let path = Path.Combine(dir, file)
            let name = $"private_memo_slot: {file} ({behaviour})"
            if not (File.Exists path) then check name false $"missing {path} (run from the repo root)"
            else
            let src = File.ReadAllText path
            let cppVerdict =
                match slotsOf "cpp" src with
                | Ok has when has = wantCpp -> None
                | Ok has -> Some $"C++ lane: slot emitted = {has}, wanted {wantCpp}"
                | Error e -> Some ("C++ lane: " + e)
            let llvmVerdict =
                match slotsOf "llvm" src, wantLlvm with
                | Ok has, Some want when has = want -> None
                | Ok has, Some want -> Some $"LLVM lane: slot emitted = {has}, wanted {want}"
                | Ok _, None -> Some "LLVM lane: emitted the program, wanted it declined (update the table)"
                | Error e, None when e.StartsWith "declined" -> None
                | Error e, _ -> Some ("LLVM lane: " + e)
            match cppVerdict, llvmVerdict with
            | None, None ->
                check name true $"""C++ slot {wantCpp}; LLVM {(match wantLlvm with Some w -> $"slot {w}" | None -> "declines the program")}"""
            | a, b -> check name false (String.concat "; " (List.choose id [ a; b ]))
        let path = Path.Combine(dir, "001_applied_function_three_calls.blade")
        if File.Exists path then
            withGate "BLADE_PRIVATE_MEMO" "0" (fun () ->
                one "private_memo_plan: BLADE_PRIVATE_MEMO=0 declines (the gate, condition 1)" (File.ReadAllText path) "g2"
                    (WantDeclined ("disabled by BLADE_PRIVATE_MEMO", [])))
    finally
        Environment.SetEnvironmentVariable("BLADE_PRIVATE_MEMO", prior)
    printFooter blockName [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = blockName; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = names }
