// NULLNESS (K15): the few places where a .NET `null` meets the compiler's own types.
//
// The compiler is built with `<Nullable>enable</Nullable>` (F# `--checknulls+`): a value that can be null
// carries `| null` in its type from the .NET API that produces it to the one place that decides what null
// means there, and that place turns it into an F# value at once (an option, a default, a coded failure).
// Most such places are a `match ... with null -> ...` at the site. This file holds the ones that repeat:
//
// - F# has no flow analysis on `String.IsNullOrEmpty` / `IsNullOrWhiteSpace` (an `if` does not narrow a
//   `string | null`), so the two active patterns below are the test that narrows.
// - .NET annotates `Path.GetFileName` & co. [NotNullIfNotNull]: a non-null path gives a non-null result. F# 10
//   does not read that contract (F# 11 does), so the helpers say it once; their null arm is unreachable.
// - `Process.Start(ProcessStartInfo)` returns null only when it reuses a running process
//   (UseShellExecute = true); every start in this code base sets UseShellExecute = false.
// - `JsonElement.GetString` returns null only for a JSON null; on a String element it never does.
// - `box` returns `objnull`; a non-null value boxes to a non-null object (`boxed`, the one unchecked
//   assertion of the code base).
//
// Files compiled before Failure.fs (Runtime, Knobs, Platforms, Toolchain, PrintSelection, PrintForm, ...)
// cannot raise through the failure channel and write their match at the site.
module Blade.Nullness

open System
open System.Diagnostics
open System.IO
open System.Text.Json

/// A `string | null` that is null or empty, or its text.
let (|NullOrEmpty|NonEmpty|) (s: string | null) =
    match s with
    | null -> NullOrEmpty
    | s when s.Length = 0 -> NullOrEmpty
    | s -> NonEmpty s

/// A `string | null` that is null, empty or all white space, or its text (untrimmed).
let (|NullOrBlank|NonBlank|) (s: string | null) =
    match s with
    | null -> NullOrBlank
    | s when String.IsNullOrWhiteSpace s -> NullOrBlank
    | s -> NonBlank s

/// Start a process. `Process.Start` returns null only when it hands the start to a running process
/// (UseShellExecute = true), which no start here asks for.
///
/// Linux refuses to run a file some process holds open for writing (ETXTBSY,
/// errno 26). An executable this process has just copied can be in that state
/// for a moment after the copy is closed: another thread's start forks, and the
/// child holds the copy's descriptor until its own exec. So that one error is
/// retried, for at most a second.
let startProcess (psi: ProcessStartInfo) : Process =
    let rec start (retries: int) : Process | null =
        try Process.Start psi
        with :? System.ComponentModel.Win32Exception as ex
                when ex.NativeErrorCode = 26 && retries > 0 && not (OperatingSystem.IsWindows()) ->
            System.Threading.Thread.Sleep 10
            start (retries - 1)
    match start 100 with
    | null -> Blade.Failure.internalErrorWith "process start" "Process.Start started no process" "program" psi.FileName
    | p -> p

/// `Path.GetFileName` of a non-null path (never null: [NotNullIfNotNull]).
let fileName (path: string) : string =
    match Path.GetFileName path with
    | null -> Blade.Failure.unreachable "paths" $"Path.GetFileName of '{path}' returned null"
    | s -> s

/// `Path.GetFileNameWithoutExtension` of a non-null path (never null: [NotNullIfNotNull]).
let fileStem (path: string) : string =
    match Path.GetFileNameWithoutExtension path with
    | null -> Blade.Failure.unreachable "paths" $"Path.GetFileNameWithoutExtension of '{path}' returned null"
    | s -> s

/// `Path.ChangeExtension` of a non-null path (never null: [NotNullIfNotNull]).
let changeExtension (path: string) (extension: string | null) : string =
    match Path.ChangeExtension(path, extension) with
    | null -> Blade.Failure.unreachable "paths" $"Path.ChangeExtension of '{path}' returned null"
    | s -> s

/// `Path.GetDirectoryName`: `None` for a root (or a path with no directory information); the caller decides.
let directoryOf (path: string) : string option =
    Option.ofObj (Path.GetDirectoryName path)

/// The text of a JSON element whose kind is String (`GetString` is null only for a JSON null). Call it inside
/// the kind test: on any other kind `GetString` throws.
let jsonText (e: JsonElement) : string =
    match e.GetString() with
    | null -> Blade.Failure.unreachable "json" "GetString of a JSON String element returned null"
    | s -> s

/// `box x` typed `obj`. A non-null value boxes to a non-null object (a value type boxes to a fresh one), so
/// the `objnull` that `box` returns is not null here. THE one unchecked nullness assertion of the code base
/// (K15): the keys of the identity tables that hold IR nodes by reference.
let inline boxed<'T when 'T: not null> (x: 'T) : obj = Unchecked.nonNull (box x)
