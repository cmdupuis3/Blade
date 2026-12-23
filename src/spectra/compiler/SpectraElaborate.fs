/// Spectra-module elaboration: FFT and arity-polymorphic polyspectra as compile-time source synthesis (the MathElaborate mold).
///
/// Surface (reachable only through `import spectra [as <alias>]`). The ops read a STATIC shape and element type (this
/// pass runs before type inference, and the generated transform bakes in the per-axis radix choice plus the twiddle and
/// bit-reversal tables), which Blade.ElabShapes answers for every domain elaborator: a declared annotation, an array
/// literal / cast / static range, the result of an elaborated call (`sp.ifft(sp.fft(x))`, a math call's result), or an
/// alias, destructured component or projection of any of those.
///
///   sp.fft(x)             -- real x -> Array<Complex128 like Idx<n>> (unnormalized)
///   sp.ifft(X)            -- complex spectrum -> real signal (carries the 1/n)
///   sp.power(x)           -- |FFT(x)|^2 per bin (real)
///   sp.polyspec(x1,..,xk) -- order-k cross-polyspectrum, k = the CALL-SITE
///                            ARITY (2 cross-power, 3 bispectrum, 4 trispectrum):
///                            P(f_0..f_{k-2}) = X1(f_0)***X_{k-1}(f_{k-2}) * conj(Xk((Sum f) mod n))
///
/// For each distinct (op, resolved shape/order) the elaborator synthesizes ONE Blade function (`__spectra_1`, ...) via
/// Blade.Spectra.Decls; call sites rewrite to the generated names, deduped by fingerprint -- every op at one n shares a
/// single generated FFT.
///
/// Pipeline position: after ML/PPL/Math/Rand elaboration, BEFORE Grad expansion. The surface shapes are registered
/// (`registerShapes`) before ANY elaboration runs, so an earlier pass (math, ppl, sgs) can read a spectra call's result.
module Blade.Spectra.Elaborate

open Blade.Ast
open Blade.ElabShapes
open Blade.Spectra.Decls

/// Element-type classes the ops care about, with the width (formalism 2.4: an op works at its operands' width --
/// a Float32 signal has a Complex64 spectrum, a Float64 one a Complex128 spectrum).
type private ElemClass = ElemFloat of FloatWidth | ElemComplex of FloatWidth | ElemOther

let private classifyElem (ty: TypeExpr) : ElemClass =
    match ty with
    | TyFloat64 | TyNamed (("Float" | "Float64" | "Double"), []) -> ElemFloat W64
    | TyFloat32 | TyNamed ("Float32", []) -> ElemFloat W32
    | TyComplex128 | TyNamed ("Complex128", []) -> ElemComplex W64
    | TyComplex64 | TyNamed ("Complex64", []) -> ElemComplex W32
    | _ -> ElemOther

/// The steer appended to every "no static shape here" rejection: the ops need (elem, extents) at compile time.
let private steer =
    "spectra ops bake the extents into the generated transform (the per-axis radix choice and the twiddle tables), so annotate the binding (`let x: Array<Float64 like Idx<n>> = ...`) or ascribe the argument (`(e : Array<Float64 like Idx<n>>)`)"

/// An op's array argument: what messages call it, its element class, its static extents, and -- when the element is a
/// literal's DEFAULT width -- the note a wrong-element message appends.
type private Arg = { Label: string; Elem: ElemClass; Dims: int list; Note: string }

let private argOf (env: Env) (scope: Scope) (what: string) (e: Expr) : Result<Arg, string> =
    arrayShape env scope what steer e |> Result.bind (fun (label, s) ->
        staticExtents what label s |> Result.bind (fun dims ->
            match s.Elem with
            | ElemDeclared t -> Ok { Label = label; Elem = classifyElem (resolveTop env.Aliases t); Dims = dims; Note = "" }
            | ElemDefault (t, note) ->
                Ok { Label = label; Elem = classifyElem t; Dims = dims
                     Note = $" -- {note}; annotate it (`let x: Array<Float64 like Idx<n>> = ...`)" }
            | ElemUnknown why | ElemComputed why ->
                Error $"{what}: the element type of {label} is not statically known ({why}); annotate it (`let x: Array<Float64 like Idx<n>> = ...`)"))

/// A real rank-1 signal of static length, and its width.
let private realSignal (env: Env) (scope: Scope) (what: string) (e: Expr) : Result<int * FloatWidth, string> =
    argOf env scope what e |> Result.bind (fun a ->
        match a.Elem, a.Dims with
        | ElemFloat w, [n] -> Ok (n, w)
        | ElemFloat _, _ -> Error $"{what}: {a.Label} must be rank-1 (Array<Float64 like Idx<n>>, or Float32)"
        | _, _ -> Error $"{what}: {a.Label} must have Float32 or Float64 elements (a real signal){a.Note}")

/// The width part of a generated routine's fingerprint.
let private widthKey (p: Blade.Math.Decls.Prec) = widthName p.Width

let private ensureFft (st: GenState) (p: Blade.Math.Decls.Prec) (n: int) : string =
    ensureT st (fingerprint "fft" (box (n, widthKey p))) "fft" (fun nm -> fftDecl p nm n)

// Op elaboration

let private opList = "fft, ifft, fft2, ifft2, power, polyspec"

/// Cap on the polyspectrum output (the zeros literal and the C++ initializer both scale with n^(k-1); steer before g++
/// meets a million-element initializer).
let private maxOutCells = 65536

/// The width an op computes at: the agreed width of its array operands (a real signal's, or a spectrum's component
/// width), two widths refused (BL3020, nothing converts implicitly). An inline float-literal operand takes the others'
/// width, as a literal takes its partner's; operands that are all literals take their default (Float32).
let private opWidth (env: Env) (scope: Scope) (what: string) (args: Expr list) : Result<FloatWidth, string> =
    let widthOf (e: Expr) =
        match shapeOf env scope e with
        | Ok (VArray s) ->
            (match s.Elem with
             | ElemDeclared t | ElemDefault (t, _) ->
                 (match classifyElem (resolveTop env.Aliases t) with
                  | ElemFloat w | ElemComplex w -> Some (labelOf env e, w)
                  | ElemOther -> None)
             | _ -> None)
        | _ -> None
    let agree (ws: (string * FloatWidth) list) =
        match ws with
        | (l0, w0) :: rest ->
            match rest |> List.tryFind (fun (_, w) -> w <> w0) with
            | Some (l1, w1) ->
                Error (codedRefusal "BL3020"
                         $"implicit numeric conversion: {what}: {l0} has {widthName w0} elements and {l1} has {widthName w1} elements, and Blade converts nothing implicitly. Convert one of them with the type in call position -- {widthName w0}(x) or {widthName w1}(x)")
            | None -> Ok (Some w0)
        | [] -> Ok None
    let (lits, others) = args |> List.partition isFloatArrayLiteral
    agree (others |> List.choose widthOf) |> Result.bind (fun w ->
        match w with
        | Some w -> Ok w
        | None -> agree (lits |> List.choose widthOf) |> Result.map (fun w -> defaultArg w W64))

let private elabOp (st: GenState) (env: Env) (scope: Scope) (op: string) (args: Expr list) : Result<Expr, string> =
    match opWidth env scope op args with
    | Error e -> Error e
    | Ok w ->
    let p = Blade.Math.Decls.precOf w
    // A generated routine takes arrays of the op's width: an inline float-literal argument takes that width.
    let args = args |> List.map (ascribeFloatLiteralNamed (widthName w))
    let cplxName = complexWidthName w
    match op, args with
    | "fft", [xE] ->
        realSignal env scope "fft" xE |> Result.bind (fun (n, _) ->
            Ok (ensureFft st p n) |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), [xE]))))
    | "fft", _ -> Error "fft: expected fft(X) -- the unnormalized forward DFT of a real signal"
    | "ifft", [xE] ->
        argOf env scope "ifft" xE |> Result.bind (fun a ->
            match a.Elem, a.Dims with
            | ElemComplex _, [n] ->
                ensure st (fingerprint "ifft" (box (n, widthKey p))) "ifft" (fun nm -> Ok (ifftDecl p nm n))
                |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), [xE])))
            | ElemComplex _, _ -> Error $"ifft: {a.Label} must be rank-1 (Array<{cplxName} like Idx<n>>)"
            | _, _ -> Error $"ifft: {a.Label} must have Complex64 or Complex128 elements (ifft takes a complex spectrum, such as the result of fft){a.Note}")
    | "ifft", _ -> Error "ifft: expected ifft(X) -- real inverse synthesis of a complex spectrum (carries the 1/n)"
    | "fft2", [xE] ->
        argOf env scope "fft2" xE |> Result.bind (fun a ->
            match a.Elem, a.Dims with
            | ElemFloat _, [r; c] ->
                if r * c > maxOutCells then
                    Error $"fft2: the {r}x{c} field has {r * c} cells; spectra outputs are capped at {maxOutCells} (the generated initializers scale with it) -- reduce the grid"
                else
                    ensure st (fingerprint "fft2" (box (r, c, widthKey p))) "fft2" (fun nm -> Ok (fft2Decl p nm r c))
                    |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), [xE])))
            | ElemFloat _, _ -> Error $"fft2: {a.Label} must be rank-2 (Array<Float64 like Idx<r>, Idx<c>>, or Float32)"
            | _, _ -> Error $"fft2: {a.Label} must have Float32 or Float64 elements (a real 2-D field){a.Note}")
    | "fft2", _ -> Error "fft2: expected fft2(X) -- the unnormalized forward 2-D DFT of a real rank-2 field"
    | "ifft2", [xE] ->
        argOf env scope "ifft2" xE |> Result.bind (fun a ->
            match a.Elem, a.Dims with
            | ElemComplex _, [r; c] ->
                if r * c > maxOutCells then
                    Error $"ifft2: the {r}x{c} spectrum has {r * c} cells; spectra outputs are capped at {maxOutCells} (the generated initializers scale with it) -- reduce the grid"
                else
                    ensure st (fingerprint "ifft2" (box (r, c, widthKey p))) "ifft2" (fun nm -> Ok (ifft2Decl p nm r c))
                    |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), [xE])))
            | ElemComplex _, _ -> Error $"ifft2: {a.Label} must be rank-2 (Array<{cplxName} like Idx<r>, Idx<c>>)"
            | _, _ -> Error $"ifft2: {a.Label} must have Complex64 or Complex128 elements (ifft2 takes a complex spectrum, such as the result of fft2){a.Note}")
    | "ifft2", _ -> Error "ifft2: expected ifft2(X) -- real inverse synthesis of a rank-2 complex spectrum (carries the 1/(r*c))"
    | "power", [xE] ->
        realSignal env scope "power" xE |> Result.bind (fun (n, _) ->
            let fftName = ensureFft st p n
            ensure st (fingerprint "power" (box (n, widthKey p))) "power" (fun nm -> Ok (powerDecl p nm n fftName))
            |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), [xE]))))
    | "power", _ -> Error "power: expected power(X) -- |FFT(X)|^2 per bin"
    | "polyspec", args when args.Length >= 2 && args.Length <= 4 ->
        let k = args.Length
        args
        |> List.fold (fun acc a ->
            acc |> Result.bind (fun ns ->
                realSignal env scope "polyspec" a |> Result.map (fun (n, _) -> ns @ [n]))) (Ok [])
        |> Result.bind (fun ns ->
            match List.distinct ns with
            | [n] ->
                let cells = pown n (k - 1)
                if cells > maxOutCells then
                    Error $"polyspec: the order-{k} output at n={n} has {cells} cells; the output is capped at {maxOutCells} (the generated initializers scale with it) -- reduce n or the order"
                else
                    let fftName = ensureFft st p n
                    ensure st (fingerprint "polyspec" (box (n, k, widthKey p))) "polyspec" (fun nm -> Ok (polyspecDecl p nm n k fftName))
                    |> Result.map (fun nm -> syn (ExprApp (syn (ExprVar nm), args)))
            | _ ->
                Error ($"""polyspec: all signals must share one static length (got {(ns |> List.map string |> String.concat ", ")})"""))
    | "polyspec", args ->
        Error $"polyspec: the argument count IS the polyspectrum order and must be 2..4 (got {args.Length}) -- k=2 cross-power, k=3 bispectrum, k=4 trispectrum; the generator is order-generic, raise the cap when needed"
    | _ -> Error $"spectra: unknown op '{op}' (available: {opList})"
/// Register the spectra surface ops with the shared shape oracle (their result shapes are their generated routines'
/// signatures, read off a scratch elaboration). Idempotent; TypeCheck runs it before the FIRST elaboration pass.
let registerShapes () =
    registerDomain "spectra" (scratchShape "__spectra_scratch_" elabOp)

/// Entry point: elaborate spectra ops across a program (after ML/PPL/Math/Rand elaboration, before Grad expansion). The
/// boundary turns a string-errored internal into one coded BL5400 diagnostic at the offending declaration.
let expand (program: Program) : Result<Program, Blade.Diagnostics.Diagnostic list> =
    registerShapes ()
    expandDomain "spectra" "__spectra_" "BL5400" elabOp program
