// THE FAILURE CHANNEL (K17, deep review 2): one raising function per kind of failure.
//
// A failure in the compiler is one of three kinds (Diagnostics.FailureKind, read by Codes.kindOf):
//
//   (a) a USER diagnostic -- coded, spanned, about the program. Raised by exception through
//       `refuse` (any coded diagnostic) or `unsupported` (BL7001: a feature this back end or provider
//       does not support yet), or returned as a Result by the phases that do so.
//   (b) an INTERNAL failure -- "this cannot happen unless the compiler is wrong". `internalError` and its
//       variants: BL9001, the component in the header, a note inviting a report, the offending value
//       printed by the project's own printers (never `%A`). Recorded in StackGuard's ledger before it is
//       raised, so a catch-all that swallows it cannot let the compile go on: the enclosing compile unit
//       refuses with it. A probe that legitimately abstains uses `StackGuard.abstainOnInternal`.
//   (c) an ENVIRONMENT failure -- a store, a file, a library outside the compiler's control. `environment`:
//       BL2011 with the raise site's own message and a note naming the resource. Not recorded: a fallback
//       may handle it, and at a provider's load site the checker reports it as BL2008.
//
// All three travel as Diagnostics.BladeDiagnosticException (one carrier), so every driver arm that renders
// that exception renders each kind; its `Message` is the diagnostic's message. A catch-all that must not
// swallow an internal failure or a stack-guard trip reads `mustSurface`.
//
// No bare `failwith` / `invalidOp` / `invalidArg` in src: the source scan in tests/Test_Diagnostics.fs
// (the default suite's Diagnostics Core block) holds the remaining sites to a table that only shrinks.
module Blade.Failure

open Blade.Ast
open Blade.Diagnostics

/// Raise an internal failure from its record (recorded in the ledger first).
let raiseInternal (f: InternalFailureRecord) : 'a =
    let d = Codes.internalFailure f
    StackGuard.record d
    raise (BladeDiagnosticException d)

/// (b) The compiler contradicted itself in `where_` (`"zarr provider"`, `"ml point groups"`).
let internalError (where_: string) (message: string) : 'a =
    raiseInternal { Component = where_; Message = message; Subject = None; Span = noSpan }

/// (b) with a span the site knows.
let internalErrorAt (where_: string) (span: Span) (message: string) : 'a =
    raiseInternal { Component = where_; Message = message; Subject = None; Span = span }

/// (b) with the offending value: `what` names it ("spec", "partition"), `rendered` is its text by the
/// project's own printers.
let internalErrorWith (where_: string) (message: string) (what: string) (rendered: string) : 'a =
    raiseInternal { Component = where_; Message = message; Subject = Some (what, rendered); Span = noSpan }

/// (b) A case the code's own guards exclude was reached: `what` says which.
let unreachable (where_: string) (what: string) : 'a =
    internalError where_ $"unreachable: {what}"

/// (c) The program names `resource`, and it cannot be read as the compiler needs it.
let environment (resource: EnvironmentResource) (message: string) : 'a =
    raise (BladeDiagnosticException (Codes.environmentFailure { Resource = resource; Message = message; Span = noSpan }))

/// (a) A coded user diagnostic, raised.
let refuse (d: Diagnostic) : 'a = raise (BladeDiagnosticException d)

/// (a) BL7001: the program asks for something this back end or provider does not support yet. The message
/// says what, and what to write instead where there is an alternative.
let unsupported (message: string) : 'a = refuse (Codes.backendLimit noSpan message)

/// The stack guard's check, under a name a file compiled outside the compiler can also bind (src/StableKey.fs
/// and src/ml/compiler/MLSpec.fs are compiled into the ML oracle, whose stand-in, oracles/ml/CompilerStandIns.fs,
/// defines it as the runtime's own check). TAILCALLS-OFF: a recursion over user-sized structure calls it at its
/// head; a trip is BL7006 (StackGuard.check), with no span.
let checkStack (phase: string) : unit = StackGuard.check phase noSpan

/// The kind of failure `ex` carries: Some for the one carrier, None for any other exception.
let kindOfExn (ex: exn) : FailureKind option =
    match ex with
    | BladeDiagnosticException d -> Some (Codes.kindOf d)
    | _ -> None

/// Must a catch-all let `ex` through? An internal failure or a stack-guard trip: neither may be turned into
/// a fallback (`with ex when not (Failure.mustSurface ex) -> ...`).
let mustSurface (ex: exn) : bool = StackGuard.isInternal ex || StackGuard.isTooDeep ex
