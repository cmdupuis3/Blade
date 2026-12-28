// Where the Lean proof layer is on this machine (docs/proofs.md "The Lean
// layer"): the `lake` program, the project `proofs/lean`, Mathlib's prebuilt
// objects and the built library. `blade doctor` reports it and `blade test
// proof-bridge` and the verification flags run Lean through it.
module Blade.LeanLayer

open System
open System.IO
open System.Diagnostics

/// A Lean that can check a file against the built library.
type Layer =
    { /// The `lake` program: on PATH, or elan's copy under the home directory.
      Lake: string
      /// `proofs/lean`. Every command runs there: elan picks the toolchain by
      /// the `lean-toolchain` file of the working directory, and may have no
      /// default one for any other folder.
      Project: string
      /// First line of `lean --version`.
      Version: string
      /// Built modules of the library `BladeProofs`.
      Modules: int }

let private elanBin () : string =
    Path.Combine(Environment.GetFolderPath(Environment.SpecialFolder.UserProfile), ".elan", "bin")

/// The directory that holds `proofs/lean/lakefile.toml`, searched upward from
/// the binary and then from the working directory.
let private projectDir () : string option =
    let rec up (dir: string) : string option =
        let candidate = Path.Combine(dir, "proofs", "lean")
        if File.Exists(Path.Combine(candidate, "lakefile.toml")) then Some candidate
        else
            match Blade.Nullness.directoryOf dir with
            | Some parent when parent <> dir -> up parent
            | _ -> None
    [ AppContext.BaseDirectory.TrimEnd(Path.DirectorySeparatorChar, '/'); Directory.GetCurrentDirectory() ]
    |> List.tryPick up

/// Run `lake <args>` in `project`, with elan's folder on the child's PATH
/// (`lake env lean` starts `lean` by name): Ok (exit code, stdout, stderr), or
/// Error when it did not start or did not end within `timeoutMs`.
let private runIn (lake: string) (project: string) (args: string list) (timeoutMs: int) : Result<int * string * string, string> =
    try
        let psi = ProcessStartInfo(lake)
        for a in args do psi.ArgumentList.Add a
        psi.WorkingDirectory <- project
        psi.RedirectStandardOutput <- true
        psi.RedirectStandardError <- true
        psi.UseShellExecute <- false
        psi.CreateNoWindow <- true
        let current = match psi.Environment.TryGetValue "PATH" with | true, v -> v |> Option.ofObj |> Option.defaultValue "" | _ -> ""
        psi.Environment["PATH"] <- current + string Path.PathSeparator + elanBin ()
        use proc = Blade.Nullness.startProcess psi
        let out = Blade.Runtime.readToEndOffPool proc.StandardOutput
        let err = Blade.Runtime.readToEndOffPool proc.StandardError
        if not (proc.WaitForExit timeoutMs) then
            (try proc.Kill true with _ -> ())
            let command = String.concat " " args
            Error $"`lake {command}` did not end within {timeoutMs / 1000} s"
        else
            Ok (proc.ExitCode, out.Result, err.Result)
    with ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message

/// Run `lake <args>` in the layer's project.
let run (layer: Layer) (args: string list) (timeoutMs: int) : Result<int * string * string, string> =
    runIn layer.Lake layer.Project args timeoutMs

/// (modules of the library with a built object, modules). An object can be
/// older than its source; `lake build --no-build` tells, in several seconds.
let private modules (project: string) : int * int =
    let sources = Path.Combine(project, "BladeProofs")
    let objects = Path.Combine(project, ".lake", "build", "lib", "lean", "BladeProofs")
    let files = if Directory.Exists sources then Directory.GetFiles(sources, "*.lean", SearchOption.AllDirectories) else [||]
    let built = files |> Array.filter (fun f -> File.Exists(Path.ChangeExtension(Path.Combine(objects, Path.GetRelativePath(sources, f)), ".olean")))
    built.Length, files.Length

/// Finding the tool must not start elan (it may download a toolchain).
let private locate () =
    match Blade.Build.resolveTool "lake" |> Option.orElse (Blade.Build.resolveTool (Path.Combine(elanBin (), "lake"))) with
    | None -> Error "`lake` is neither on PATH nor in ~/.elan/bin"
    | Some lake ->
        match projectDir () with
        | None -> Error "no proofs/lean above the working directory or the program"
        | Some project -> Ok (lake, project)

/// The small replay project builds the same replay modules as the full
/// library. Run from the directory with the version pin. `lake lean` checks
/// import freshness and builds missing objects without fetching Mathlib.
let replayRunner () =
    locate ()
    |> Result.bind (fun (lake, project) ->
        if File.Exists(Path.Combine(project, "replay", "lakefile.toml")) then
            Ok (fun file -> runIn lake project [ "-d"; "replay"; "lean"; file ] 600000)
        else Error "no proofs/lean/replay/lakefile.toml for transpose replay")

/// The full library, or the first thing it lacks. Check the files before
/// starting Lake so a health report cannot install a toolchain.
let find () : Result<Layer, string> =
    match locate () with
    | Error why -> Error why
    | Ok (lake, project) ->
        let mathlib = Path.Combine(project, ".lake", "packages", "mathlib", ".lake", "build", "lib", "lean", "Mathlib", "Init.olean")
        let built, sources = modules project
        if not (File.Exists mathlib) then
            Error "Mathlib's prebuilt objects are absent (`lake exe cache get` in proofs/lean fetches them)"
        elif built < sources || sources = 0 then
            Error $"the library is not built: {built} of {sources} modules (`lake build` in proofs/lean)"
        else
            match runIn lake project [ "env"; "lean"; "--version" ] 60000 with
            | Ok (0, out, _) ->
                Ok { Lake = lake; Project = project; Version = (out.Split('\n')[0]).Trim(); Modules = built }
            | Ok (code, out, err) ->
                Error $"`lake env lean --version` ended with exit code {code} in proofs/lean: {(out + err).Trim()}"
            | Error why -> Error $"`lake env lean --version` did not run in proofs/lean: {why}"

/// The full bridge also needs up-to-date objects for the Mathlib proofs.
let current () : Result<Layer, string> =
    find ()
    |> Result.bind (fun layer ->
        match run layer [ "build"; "--no-build" ] 600000 with
        | Ok (0, _, _) -> Ok layer
        | Ok _ -> Error "the built library is older than its sources or incomplete (`lake build` in proofs/lean)"
        | Error why -> Error why)

// Only integers from checked IR enter the Lean source. Subject names, tags,
// source text and paths are never interpolated into a command or term.
let private numbers (xs: int list) = "[" + (xs |> List.map string |> String.concat ",") + "]"

let private leanSide (side: TransposeReplay.Side) =
    let swaps =
        side.Steps |> List.map (function
            | TransposeReplay.Exchange (i, j) -> $"Blade.StructuralCalls.op.Swap {i} {j}"
            | TransposeReplay.Negate -> "Blade.StructuralCalls.op.Neg"
            | TransposeReplay.Conjugate -> "Blade.StructuralCalls.op.Conj") |> String.concat ","
    $"(⟨{side.Root}, {numbers side.Axes}, {numbers side.ResultAxes}, [{swaps}]⟩ : Blade.TransposeReplay.Side)"

let internal replayTerm (w: TransposeReplay.Witness) =
    $"Blade.TransposeReplay.accepts {leanSide w.Source} {leanSide w.Replacement}"

open Blade.ProofObligations

let private marker i = $"blade-transpose-v4 {i}"

let private leanGraph (g: Graph) =
    let flag b = if b then "true" else "false"
    let render (r: Row) =
        $"⟨{r.Key},{numbers r.Refs},{numbers r.Calls},{flag r.Carries},{flag r.Callable},{flag r.Direct}⟩"
    let rows = g.Rows |> List.map render |> String.concat ",\n"
    let pairs = g.Aliases |> List.map (fun (a, b) -> $"({a},{b})") |> String.concat ","
    $"⟨[{rows}],{numbers g.Assigned},{numbers g.Foreign},[{pairs}]⟩"

let internal aliasTerm (s: Stability) (src: int) (dst: int) =
    $"Blade.StorageReplay.aliasSite ({leanGraph s.Graph} : Blade.StorageReplay.Graph) {numbers s.Seeds} ({src}) ({dst})"

let internal storageTerm (s: Stability) =
    $"Blade.StorageReplay.accepts ({leanGraph s.Graph} : Blade.StorageReplay.Graph) {numbers s.Seeds}"

let private pair (w: TransposeReplay.Witness) = $"{leanSide w.Source} {leanSide w.Replacement}"
let private copyArgs (c: Copy) = $"{pair c.Chain} ({c.Binding.Destination})"

let private encoding (c: Copy) =
    match c.Chain.Encoding with
    | TransposeReplay.Dense -> None
    | TransposeReplay.Anti64 -> Some ".anti64"
    | TransposeReplay.Hermitian128 -> Some ".hermitian128"
    | TransposeReplay.Complex128 -> Some ".complex128"

let private flag b = if b then "true" else "false"
let private domain ((a, b): Domain) = $"⟨⟨{a.Key},{a.Size}⟩,⟨{b.Key},{b.Size}⟩⟩"
let private access (a: Access) = $"⟨{a.Root},{flag a.Swapped}⟩"
let private walk (w: Walk) =
    $"(⟨{w.BaseId},{domain w.Base},{domain w.Loops},{access w.Read}⟩ : Blade.IndexDomain.Walk)"
let private opName = function Other -> "other" | AddI64 -> "addI64" | AddF64 -> "addF64" | MulF64 -> "mulF64"
let private facts (f: Fold) =
    $"(⟨.{opName f.Op},{flag f.Stored},{flag f.Writes},{flag f.ForeignRead},{flag f.Repro},{flag f.Total},{flag f.Mapped},{flag f.MapTotal}⟩ : Blade.ComputationReplay.Facts)"
let private point (p: Point) =
    let inputs = p.Inputs |> List.map (fun (d, a) -> $"⟨{domain d},{access a}⟩") |> String.concat ","
    let reads = p.Reads |> List.map access |> String.concat ","
    $"(⟨{domain p.Output},{domain p.Loops},[{inputs}],[{reads}]⟩ : Blade.ComputationReplay.Point)"

/// Named theorems make every dependency an actual Lean proof argument.
let internal replayFile (nodes: Node list) =
    if not (validBatch nodes) then invalidArg "nodes" "invalid proof dependency graph"
    let batch = Array.ofList nodes
    let graphs = System.Collections.Generic.Dictionary<Graph, int>()
    let lines = ResizeArray<string>()
    lines.Add "import BladeProofs.ComputationReplay"
    lines.Add "import BladeProofs.PayloadReplay"
    lines.Add "open Blade.IndexDomain Blade.ComputationReplay Blade.PayloadReplay"
    lines.Add "open Blade.TransposeReplay Blade.StorageReplay"
    let graphName (s: Stability) =
        match graphs.TryGetValue s.Graph with
        | true, id -> $"graph{id}"
        | _ ->
            let id = graphs.Count
            graphs.Add(s.Graph, id)
            lines.Add $"def graph{id} : Blade.StorageReplay.Graph := {leanGraph s.Graph}"
            $"graph{id}"
    for n in nodes do
        let prove conclusion term = lines.Add $"theorem step{n.Id} : {conclusion} := {term}"
        let decide = "(by decide +kernel)"
        match n.Claim, n.Dependencies with
        | WalkCheck w, [] ->
            prove $"Corresponds {walk w}" $"accepted_walk {walk w} {decide}"
        | Rewrite (FoldAbsorption f), [ dep ] ->
            let prop, thm =
                match f.Rule with
                | Strict -> "Strict", "strict_fold"
                | WrapAdd -> "Wrapped", "wrap_add"
                | LicensedFloat -> "Licensed", "licensed_fold"
            let args = $"{walk f.Walk} {facts f}"
            prove $"{prop} {args}" $"{thm} {args} step{dep} {decide}"
        | Rewrite (Pointwise (p, s)), [ stable ] ->
            let args = $"{point p} {graphName s}"
            prove $"Pointwise {args}" $"accepted_point {args} {numbers s.Seeds} step{stable} {decide}"
        | StabilityCheck s, [] ->
            let args = $"{graphName s} {numbers s.Seeds}"
            prove $"Stable {args}" $"accepted_stability {args} {decide}"
        | Rewrite (TransposeNormalization w), [] ->
            prove $"Normalization {pair w}" $"accepted_normalization {pair w} {decide}"
        | Rewrite (BindingCopy c), [] ->
            match encoding c with
            | None -> prove $"CopyAt {copyArgs c}" $"accepted_copy {copyArgs c} {decide}"
            | Some enc -> prove $"PayloadCopy {enc} {copyArgs c}" $"accepted_payload {enc} {copyArgs c} {decide}"
        | Rewrite (NamedSplice sp), [ stable; identity ] ->
            let g = graphName sp.Storage
            let args = $"{leanSide sp.Inner} {leanSide sp.Outer} {leanSide sp.Copy.Chain.Replacement} ({sp.Copy.Binding.Destination}) {g}"
            let prop, thm = if (encoding sp.Copy).IsSome then "PayloadSplice", "accepted_payload_splice" else "Splice", "accepted_splice"
            prove $"{prop} {args}" $"{thm} {args} {numbers sp.Storage.Seeds} step{stable} step{identity} {decide}"
        | Rewrite (ReadOnlyAlias (b, s)), stable :: prior ->
            let g = graphName s
            let ids = $"({b.Source}) ({b.Destination})"
            let alias = $"accepted_alias {g} {numbers s.Seeds} {ids} step{stable} {decide}"
            match prior with
            | [] -> prove $"AliasSafe {g} {ids}" alias
            | [ i ] ->
                let c, proof =
                    match batch[i].Claim with
                    | Rewrite (BindingCopy c) -> c, $"step{i}"
                    | Rewrite (NamedSplice sp) -> sp.Copy, $"step{i}.1"
                    | _ -> invalidArg "nodes" "invalid alias dependency"
                let args = $"{copyArgs c} {g}"
                match encoding c with
                | None -> prove $"AliasAfter {args}" $"alias_after_copy {args} {proof} ({alias})"
                | Some enc -> prove $"PayloadAlias {enc} {args}" $"alias_after_payload {enc} {args} {proof} ({alias})"
            | _ -> invalidArg "nodes" "invalid alias dependencies"
        | _ -> invalidArg "nodes" "invalid proof dependencies"
        lines.Add $"#eval IO.println \"{marker n.Id}\""
    String.concat "\n" lines + "\n"

let internal replayResult count (code: int, stdout: string, stderr: string) =
    let seen =
        stdout.Split('\n') |> Array.map _.Trim() |> Array.filter (fun s -> s.StartsWith "blade-transpose-")
        |> Array.toList
    if code <> 0 then Error $"Lean exited with {code}: {(stdout + stderr).Trim()}"
    elif count = 0 || seen <> List.init count marker then Error "missing, duplicate or unexpected Lean replay results"
    else Ok ()

let private verifyTransposes (ws: Node list) : Result<unit, string> =
    if ws.IsEmpty then Error "no eligible transpose rewrites to check"
    else
        replayRunner ()
        |> Result.bind (fun checkFile ->
            let dir = Directory.CreateTempSubdirectory("blade_transpose_")
            let file = Path.Combine(dir.FullName, "TransposeChecks.lean")
            try
                File.WriteAllText(file, replayFile ws)
                checkFile file |> Result.bind (replayResult ws.Length)
            finally
                if File.Exists file then File.Delete file
                dir.Delete())

/// The optimizer prepends entries. Freeze one ordered batch per compilation
/// before choosing a backend, starting code generation or consulting a cache.
let review mode =
    let sites = (OptimizePlans.plans ()).ProofSites |> List.rev
    let check ws =
        try verifyTransposes ws
        with ex when not (Blade.Failure.mustSurface ex) -> Error ex.Message
    ProofObligations.assess check mode sites

let summary (report: ProofObligations.Report) =
    let eligible, unsupported, rejected = ProofObligations.counts report
    let result =
        match report.Outcome with
        | ProofObligations.Disabled -> $"{eligible} IR-checked"
        | ProofObligations.NoObligations -> "no eligible rewrites"
        | ProofObligations.Checked ->
            let exact, licensed = guaranteeCounts report
            $"{eligible} kernel-checked ({exact} exact, {licensed} licensed)"
        | ProofObligations.Failed _ -> "verification failed"
    $"transpose-normal-form: {result}, {unsupported} unsupported, {rejected} rejected by the IR guard"

/// Every applied site is either an eligible witness or an explicit exclusion.
/// A guard rejection did not alter the IR. A failed batch certifies no sites.
let coverageJson (report: ProofObligations.Report) =
    let eligible, unsupported, rejected = ProofObligations.counts report
    let exact, licensed = guaranteeCounts report
    let state, checkedCount =
        match report.Outcome with
        | ProofObligations.Disabled -> "off", 0
        | ProofObligations.NoObligations -> "no-obligations", 0
        | ProofObligations.Checked -> "kernel-checked", eligible
        | ProofObligations.Failed _ -> "failed", 0
    let quote = Blade.Effects.Decisions.jsonString
    let exclusions =
        report.Sites |> List.choose (fun site ->
            let entry (status: string) why =
                Some $"""{{"subject":{quote site.Subject},"status":"{status}","reason":{quote why}}}"""
            match site.Evidence with
            | ProofObligations.Supported _ -> None
            | ProofObligations.Unsupported why -> entry "unsupported" why
            | ProofObligations.Rejected why -> entry "rejected" why)
        |> String.concat ","
    $"""{{"scope":"transpose-normal-form","status":"{state}","applied":{eligible + unsupported},"eligible":{eligible},"kernel_checked":{checkedCount},"kernel_exact":{exact},"kernel_licensed":{licensed},"unsupported":{unsupported},"rejected":{rejected},"exclusions":[{exclusions}]}}"""

/// A node without a site number is a supporting proof. Site numbers count
/// applications, while node IDs count all proofs (including shared ones).
let transposeJson (report: Report) =
    let quote = Blade.Effects.Decisions.jsonString
    let sideJson (s: TransposeReplay.Side) =
        let swaps = s.Swaps |> List.map (fun (i, j) -> $"[{i},{j}]") |> String.concat ","
        let steps = s.Steps |> List.map (function
                        | TransposeReplay.Exchange (i, j) -> $"[{i},{j}]"
                        | TransposeReplay.Negate -> quote "negate"
                        | TransposeReplay.Conjugate -> quote "conjugate") |> String.concat ","
        $"""{{"root":{s.Root},"axes":{numbers s.Axes},"result_axes":{numbers s.ResultAxes},"swaps":[{swaps}],"steps":[{steps}]}}"""
    let chain (w: TransposeReplay.Witness) =
        let elem = quote (Blade.IRPrint.ppIRType w.ElementType)
        $""","element_type":{elem},"encoding":"{w.Encoding}","source":{sideJson w.Source},"replacement":{sideJson w.Replacement}"""
    let binding (b: Binding) =
        $""","module":{quote b.Scope},"source_id":{b.Source},"destination_id":{b.Destination}"""
    let status =
        match report.Outcome with
        | Checked -> "kernel-checked"
        | Failed _ -> "failed"
        | _ -> "ir-checked"
    let indices ((a, b): Domain) = $"[[{a.Key},{a.Size}],[{b.Key},{b.Size}]]"
    let read (a: Access) = $"""{{"root":{a.Root},"swapped":{flag a.Swapped}}}"""
    let batch = Array.ofList report.Nodes
    let entry (n: Node) =
        let guarantee = match n.Guarantee with Exact -> "exact" | Licensed -> "licensed"
        let kind, theoremName, property, details =
            match n.Claim with
            | WalkCheck w ->
                "index-domain", "IndexDomain.accepted_walk", "same source coordinates with multiplicity",
                $""","root":{w.BaseId},"base":{indices w.Base},"loops":{indices w.Loops},"read":{read w.Read}"""
            | Rewrite (Pointwise (p, _)) ->
                let inputs = p.Inputs |> List.map (fun (d, a) -> $"""{{"base":{indices d},"read":{read a}}}""") |> String.concat ","
                let reads = p.Reads |> List.map read |> String.concat ","
                "pointwise", "ComputationReplay.accepted_point", "ordered kernel inputs and stable snapshot reads",
                $""","output":{indices p.Output},"loops":{indices p.Loops},"inputs":[{inputs}],"reads":[{reads}]"""
            | Rewrite (FoldAbsorption f) ->
                let name, thm, prop =
                    match f.Rule with
                    | Strict -> "strict-fold", "strict_fold", "same seeded left fold including failure order"
                    | WrapAdd -> "wrapping-fold", "wrap_add", "same seeded sum modulo 2^64"
                    | LicensedFloat -> "licensed-fold", "licensed_fold", "permitted Float64 operand permutation with the same seed, no result equality"
                name, "ComputationReplay." + thm, prop,
                $""","operator":"{opName f.Op}","stored":{flag f.Stored},"writes":{flag f.Writes},"foreign_read":{flag f.ForeignRead},"repro":{flag f.Repro},"total":{flag f.Total},"mapped":{flag f.Mapped},"map_total":{flag f.MapTotal}"""
            | StabilityCheck s ->
                "storage-stability", "StorageReplay.accepted_stability", "no reachable writes to the protected storage",
                $""","seeds":{numbers s.Seeds},"rows":{s.Graph.Rows.Length}"""
            | Rewrite (TransposeNormalization w) ->
                "normalization", "TransposeReplay.accepted_normalization", "named axes, structural reads and fresh logical copies", chain w
            | Rewrite (BindingCopy c) ->
                let thm = if (encoding c).IsSome then "PayloadReplay.accepted_payload" else "TransposeReplay.accepted_copy"
                "binding-copy", thm, "equal reads and fresh copy on bind", binding c.Binding + chain c.Chain
            | Rewrite (NamedSplice sp) ->
                let thm = if (encoding sp.Copy).IsSome then "PayloadReplay.accepted_payload_splice" else "TransposeReplay.accepted_splice"
                "named-splice", thm, "stable intermediate and equal composed reads",
                binding sp.Copy.Binding + chain sp.Copy.Chain + $""","inner":{sideJson sp.Inner},"outer":{sideJson sp.Outer}"""
            | Rewrite (ReadOnlyAlias (b, _)) ->
                let thm =
                    match n.Dependencies with
                    | [ _; i ] ->
                        match batch[i].Claim with
                        | Rewrite (BindingCopy c) | Rewrite (NamedSplice { Copy = c }) when (encoding c).IsSome ->
                            "PayloadReplay.alias_after_payload"
                        | _ -> "TransposeReplay.alias_after_copy"
                    | _ -> "StorageReplay.accepted_alias"
                "read-only-alias", thm, "same observations for all covered writes", binding b
        let site = n.Site |> Option.map string |> Option.defaultValue "null"
        $"""{{"node":{n.Id},"site":{site},"schema":4,"guarantee":"{guarantee}","kind":"{kind}","depends_on":{numbers n.Dependencies},"subject":{quote n.Subject},"status":"{status}","theorem":"Blade.{theoremName}","property":{quote property},"trusted":"IR projection, binding and type identity, allocation policy, write coverage, totality and reproducibility facts"{details}}}"""
    "[" + (report.Nodes |> List.map entry |> String.concat ",") + "]"
