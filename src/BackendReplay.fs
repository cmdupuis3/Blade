// Validate a whole C++ computation against the optimized IR. Project
// eligibility from IR and the emission mode. A discrepancy in the generated body is
// a verification failure and cannot turn into an unsupported program.
module Blade.BackendReplay

open System
open System.IO
open Blade.IR
open Blade.Types
open Blade.BackendProjection

type Outcome =
    | Outside of string
    | Verified of statements: int * cells: int64 * symbolic: bool
    | Failed of string

let private layout = layoutUpTo 128L

let private projectModule (m: IRModule) =
    let mutable refs : Map<IRId, Layout> = Map.empty
    let mutable names = Set.empty
    let mutable count = 0
    let mutable slots = 0
    let definitions = ResizeArray<string>()
    let statements = ResizeArray<string>()
    let atom kind init value =
        constant kind init value |> Option.map (fun token ->
            slots <- slots + 1
            $"⟨{slots},\"{token}\"⟩")
    let declare (b: IRBinding) l =
        let name = CodeGenState.sanitizeCppName b.Name
        let generated = [name; name + "_extents"; name + "_n"; name + "__init"]
        let size = List.fold (*) 1 l.Dims
        if b.Id < 0 || refs.ContainsKey b.Id || not (simpleName name) ||
           List.exists (fun n -> Set.contains n names) generated || count + size > 128 then false
        else
            count <- count + size
            refs <- refs.Add (b.Id, l)
            names <- Set.union names (Set.ofList generated)
            definitions.Add (definition b name l)
            true
    let source id ty =
        refs.TryFind id |> Option.filter (fun l -> not l.Dims.IsEmpty && layout ty = Some l)
    let element v indices =
        match v with
        | IRVar (src, ty) ->
            source src ty |> Option.bind (fun l ->
                index l.Dims indices |> Option.map (fun (i,j) -> l.Kind, $"v{src} {i} {j}"))
        | _ -> None
    let projectBinding (b: IRBinding) =
        let dst = $"v{b.Id}"
        match b.Value, layout b.Type with
        | IRArrayLit (data, _), Some l when not l.Dims.IsEmpty && declare b l ->
            cells l.Dims data |> Option.bind (fun values ->
                let atoms = List.choose (atom l.Kind true) values
                if atoms.Length <> values.Length then None
                else Some (".literal " + dst + " [" + String.concat "," atoms + "]"))
        | IRVar (id, ty), Some l when source id ty = Some l && declare b l ->
            let share = (OptimizePlans.plans ()).AliasElide.Contains b.Id
            let flag = if share then "true" else "false"
            Some $".copy {dst} v{id} {flag}"
        | IRTranspose (IRVar (id, ty), i, j), Some l when
              ((i = 0 && j = 1) || (i = 1 && j = 0)) && l.Dims.Length = 2 &&
              source id ty = Some { l with Dims = List.rev l.Dims } && declare b l ->
            let direct = if l.Dims[1] >= 8 && OptimizeGates.directRowsEnabled () then "true" else "false"
            Some $".transpose {dst} v{id} {direct}"
        | IRAssign (IRIndex (v, idx, _), value), _ ->
            element v idx |> Option.bind (fun (kind, loc) ->
                atom kind false value |> Option.map (fun a -> $".store {loc} {a}"))
        | IRIndex (v, idx, _), Some l when l.Dims.IsEmpty ->
            element v idx |> Option.bind (fun (kind, loc) ->
                if l.Kind = kind && declare b l then Some $".load {dst} {loc}" else None)
        | value, Some l when l.Dims.IsEmpty && declare b l ->
            atom l.Kind false value |> Option.map (fun a -> $".literal {dst} [{a}]")
        | _ -> None
    // A static value read off a type can have an earlier ID than the
    // binding it describes. Only closed scalar literals may move to ID
    // order. No admitted operation takes a scalar binding as an input.
    let fixedOrder bindings =
        bindings |> List.choose (fun (b: IRBinding) ->
            match layout b.Type with
            | Some l when l.Dims.IsEmpty && (constant l.Kind false b.Value).IsSome -> None
            | _ -> Some b.Id)
    let ordered = List.sortBy (fun (b: IRBinding) -> b.Id) m.Bindings
    let complete = ordered |> List.forall (fun b ->
        match projectBinding b with
        | Some op -> statements.Add op; true
        | None -> false)
    if fixedOrder ordered <> fixedOrder m.Bindings then Error "nonliteral statements differ from binding ID order"
    elif complete then
        Ok { Definitions = List.ofSeq definitions; Statements = List.ofSeq statements; Cells = int64 count; Fragment = Dense }
    else Error $"unsupported dense operation, name or size at statement {statements.Count + 1}"

let private dense (ir: IRProgram) =
    match ir.Modules with
    | _ when CodeGenState.splitTimingModeEnabled () || CodeGenState.mpiEmitModeEnabled () ||
             CodeGenState.cudaEmitModeEnabled () -> Error "requires the standard CPU C++ wrapper"
    | [m] when m.Functions.IsEmpty && m.Types.IsEmpty && m.ProviderReads.IsEmpty && m.ProviderWrites.IsEmpty &&
               m.RandomInits.IsEmpty && m.CompoundInits.IsEmpty && m.SparseInits.IsEmpty &&
               m.DerivedFuncOrigins.IsEmpty && m.StaticTables.IsEmpty &&
               not m.Bindings.IsEmpty && m.Bindings.Length <= 24 -> projectModule m
    | _ -> Error "requires one straight-line module with 1 to 24 statements and no external inputs"

// Choose the model from IR alone. Once an input is admitted, no error
// extracting or checking its body may fall through to a weaker model.
let internal project ir =
    match dense ir with
    | Ok p -> Ok p
    | Error _ -> KernelReplay.project ir

// Only the executable part of main is in scope. Anchor both boundaries
// uniquely and keep every non-comment line. Reject continuations before
// removing comments. No quotes, escapes or control bytes enter Lean terms.
let internal computation (cpp: string) =
    let lines = cpp.Replace("\r\n", "\n").Split('\n') |> Array.map (fun line -> line.Trim(' ', '\t'))
    let positions text = lines |> Array.indexed |> Array.choose (fun (i,s) -> if s = text then Some i else None)
    let start = [| "int main() {"; "cout << std::setprecision(15);"; "cout << std::boolalpha;"
                   "blade_rt::typed_float_print(cout);"; "auto __blade_t0 = TIME;" |]
    match positions start[0], positions "auto __blade_t1 = TIME;" with
    | [| i |], [| j |] when j > i + start.Length && lines[i .. i + start.Length - 1] = start ->
        let region = lines[i + start.Length .. j - 1] |> Array.filter (fun line -> line <> "")
        let printable (c: char) = c >= ' ' && c <= '~' && c <> '\\' && c <> '"'
        if region.Length < 2 || region[0] <> "try {" || region.Length > 300 ||
           region |> Array.exists (fun line -> line.Length > 8192 || not (Seq.forall printable line)) then
            Error "unexpected C++ computation boundary or token"
        else
            let code = region[1..] |> Array.filter (fun line -> not (line.StartsWith("//", StringComparison.Ordinal)))
            Ok (Array.toList code)
    | _ -> Error "missing or ambiguous C++ main body"

let private marker = "blade-backend-v1 complete"

let internal replayFile p cpp =
    computation cpp |> Result.map (fun lines ->
        let statements = String.concat ",\n" p.Statements
        let body = lines |> List.map (fun line -> "\"" + line + "\"") |> String.concat ",\n"
        let model, step =
            match p.Fragment with
            | Dense -> "BackendReplay", "Stmt"
            | Symbolic -> "KernelReplay", "Step"
        String.concat "\n" [
            $"import BladeProofs.{model}"
            "open Blade.BackendReplay"
            if p.Fragment = Symbolic then "open Blade.KernelReplay"
            "set_option maxRecDepth 4096"
            "set_option maxHeartbeats 4000000"
            yield! p.Definitions
            $"def program : List {step} := [{statements}]"
            $"def emitted : List String := [{body}]"
            $"theorem validated : Blade.{model}.Correct program emitted :="
            $"  Blade.{model}.checked_body program emitted (by decide +kernel) (by decide +kernel)"
            $"#eval IO.println \"{marker}\""
            "" ])

let internal acceptResult (code, stdout: string, stderr: string) =
    let seen = stdout.Split('\n') |> Array.map _.Trim() |> Array.filter (fun s -> s.StartsWith "blade-backend-")
    if code <> 0 then
        let why = (stdout + stderr).Trim()
        Error ("Lean rejected the emitted computation: " + why.Substring(0, min 640 why.Length))
    elif seen <> [| marker |] then Error "missing, duplicate or unexpected Lean backend result"
    else Ok ()

let private check (source: string) =
    LeanLayer.replayRunner () |> Result.bind (fun run ->
        let dir = Directory.CreateTempSubdirectory("blade_backend_")
        let file = Path.Combine(dir.FullName, "BackendChecks.lean")
        try
            File.WriteAllText(file, source)
            run file |> Result.bind acceptResult
        finally
            if File.Exists file then File.Delete file
            dir.Delete())

let verify ir cpp =
    try
        match project ir with
        | Error reason -> Outside reason
        | Ok p ->
            match replayFile p cpp |> Result.bind check with
            | Error reason -> Failed reason
            | Ok () -> Verified (p.Statements.Length, p.Cells, p.Fragment = Symbolic)
    with ex when not (Blade.Failure.mustSurface ex) -> Failed ex.Message
