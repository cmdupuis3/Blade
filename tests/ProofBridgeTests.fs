// The bridge between the compiler and the Lean proof layer (docs/proofs.md "The
// Lean layer", docs/testing.md).
//
// "Proof Links" needs no Lean. It checks the table of src/ProofLinks.fs against
// the source comments that cite it, the ledgers of proofs/lean, and
// `proofs/lean/compiler-links.tsv`.
//
// "Proof Bridge" needs Lean and the built library; without them it SKIPS, with
// the reason. It calls the compiler's own functions, writes one Lean file of
//     example : ([model terms] : List T) = [observed values] := by decide +kernel
// and has Lean check it against the library. The models are the definitions the
// theorems are about, never a copy written here. It also runs the audit of the
// proof layer (`proofs/lean/scripts/Audit.lean`).
//
// `blade test proof-links --write` rewrites `proofs/lean/compiler-links.tsv`.
module Blade.Tests.ProofBridgeTests

open System
open System.IO
open System.Text.RegularExpressions
open Blade
open Blade.Tests.TestHarness

/// A row group could not be built: the compiler did not answer as the group
/// expects (its own failure, reported as the group's).
exception BridgeError of string

let private bridgeFail (message: string) : 'a = raise (BridgeError message)

// ============================================================================
// Proof Links
// ============================================================================

let private linksFile (root: string) = Path.Combine(root, "proofs", "lean", "compiler-links.tsv")

let private ledgerStem (rocqFile: string) : string =
    rocqFile.Replace("/", "__").Substring(0, rocqFile.Replace("/", "__").Length - 2)

/// The rows of one ledger: rocq_name -> (status, lean_ref).
let private readLedger (root: string) (rocqFile: string) : Map<string, string * string> option =
    let path = Path.Combine(root, "proofs", "lean", "ledger", ledgerStem rocqFile + ".tsv")
    if not (File.Exists path) then None else
    File.ReadAllLines path
    |> Array.skip 1
    |> Array.filter (fun l -> l.Trim() <> "")
    |> Array.map (fun l ->
        let c = l.Split('\t')
        let at i = if i < c.Length then c[i].Trim() else ""
        at 0, (at 1, at 2))
    |> Map.ofArray
    |> Some

let private sourceFiles (root: string) : (string * string) list =
    Directory.GetFiles(Path.Combine(root, "src"), "*.fs", SearchOption.AllDirectories)
    |> Array.sort
    |> Array.map (fun p -> Path.GetRelativePath(root, p).Replace('\\', '/'), File.ReadAllText p)
    |> List.ofArray

let private runLinks (write: bool) : BlockResult =
    let block = "Proof Links"
    printHeader "Proof Links (the compiler's citations of theorems, src/ProofLinks.fs)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable failedNames = []
    let check name (problems: string list) =
        if problems.IsEmpty then
            passed <- passed + 1
            resultLine Pass name ""
        else
            failed <- failed + 1
            failedNames <- failedNames @ [ name ]
            resultLine Fail name (String.concat "; " problems)
    let links = ProofLinks.all
    check "every link has an id of its own, a seam, a sentence and a theorem"
        [ for (id, n) in links |> List.countBy (fun l -> l.Id) do
            if n > 1 then yield $"`{id}` names {n} links"
          for l in links do
            if not (Regex.IsMatch(l.Id, "^[a-z0-9]+(-[a-z0-9]+)*$")) then yield $"`{l.Id}` is not lower-case words joined by `-`"
            if l.Seams.IsEmpty then yield $"`{l.Id}` has no seam"
            if l.Theorems.IsEmpty then yield $"`{l.Id}` names no theorem"
            if l.Licenses.Trim() = "" || l.Licenses.Contains "\t" || l.Licenses.Contains "\n" then
                yield $"`{l.Id}` needs one sentence on one line" ]
    match Blade.Tests.TestMap.repoRoot () with
    | None ->
        printfn "  (sources, ledgers and compiler-links.tsv not checked: not inside a checkout)"
    | Some root ->
        let sources = sourceFiles root
        let cited =
            [ for (file, text) in sources do
                for m in Regex.Matches(text, @"proof link ([a-z0-9]+(?:-[a-z0-9]+)*)") do
                    yield file, m.Groups[1].Value ]
        check "every `proof link <id>` in src/ names a link"
            [ for (file, id) in cited |> List.distinct do
                if (ProofLinks.find id).IsNone then yield $"{file} cites `{id}`" ]
        check "the files that cite a link are the files it names, and they have the functions it names"
            [ for l in links do
                for (file, fn) in l.Seams do
                    match sources |> List.tryFind (fun (f, _) -> f = file) with
                    | None -> yield $"`{l.Id}`: no file {file}"
                    | Some (_, text) ->
                        if not (cited |> List.contains (file, l.Id)) then yield $"{file} does not say `proof link {l.Id}`"
                        if not (Regex.IsMatch(text, @"\b" + Regex.Escape fn + @"\b")) then yield $"{file} has no `{fn}`"
              for (file, id) in cited |> List.distinct do
                match ProofLinks.find id with
                | Some l when not (l.Seams |> List.exists (fun (f, _) -> f = file)) -> yield $"{file} cites `{id}`, whose seams do not name it"
                | _ -> () ]
        // (comments only: a type may share a file's name, as ZarrProvider's `BladeLayout` does)
        let proofFiles =
            [ "."; "reals"; "floats" ]
            |> List.collect (fun d -> Directory.GetFiles(Path.Combine(root, "proofs", d), "*.v") |> List.ofArray)
            |> List.map Path.GetFileNameWithoutExtension
            |> Set.ofList
        check "no source comment names a proof file"
            [ for (file, text) in sources do
                if file <> "src/ProofLinks.fs" then
                    for comment in Regex.Matches(text, @"//.*") do
                        for m in Regex.Matches(comment.Value, @"\bBlade[A-Z][A-Za-z0-9]*\b") do
                            if proofFiles.Contains m.Value then
                                yield $"{file}: `{m.Value}` (cite a link of src/ProofLinks.fs instead)" ]
        // What Lean has checked, read off the ledgers. The audit
        // (proofs/lean/scripts/Audit.lean) makes the same check against the
        // built library; this one runs where there is no Lean.
        check "every link agrees with the ledgers about what Lean has checked"
            [ for l in links do
                for t in l.Theorems do
                    match readLedger root t.RocqFile with
                    | None -> yield $"`{l.Id}`: no ledger for {t.RocqFile}"
                    | Some rows ->
                        match Map.tryFind t.RocqName rows with
                        | None -> yield $"`{l.Id}`: {t.RocqFile} has no result `{t.RocqName}`"
                        | Some (status, leanRef) ->
                            let checkedInLean = List.contains status [ "ported"; "subsumed"; "mathlib" ]
                            if t.Lean = "" && checkedInLean then
                                yield $"`{l.Id}`: `{t.RocqName}` is {status} in the ledger as `{leanRef}`; name it in src/ProofLinks.fs"
                            elif t.Lean <> "" && not checkedInLean then
                                yield $"`{l.Id}`: names `{t.Lean}`, but `{t.RocqName}` is {status} in the ledger"
                            elif t.Lean <> "" && leanRef <> t.Lean then
                                yield $"`{l.Id}`: names `{t.Lean}`, the ledger says `{leanRef}`" ]
        let path = linksFile root
        let want = ProofLinks.renderTsv ()
        if write then
            File.WriteAllText(path, want)
            printfn "  wrote %s (%d rows)" (Path.GetRelativePath(root, path)) (want.Split('\n').Length - 2)
        let have = if File.Exists path then File.ReadAllText(path).Replace("\r\n", "\n") else ""
        check "proofs/lean/compiler-links.tsv is the table of src/ProofLinks.fs"
            [ if have <> want then
                yield "it is not; run `blade test proof-links --write` and commit the file" ]
    printFooter block [ $"{passed} passed"; $"{failed} failed" ]
    { Block = block; Passed = passed; Failed = failed; Skipped = 0; FailedNames = failedNames }

let runProofLinksTests () : BlockResult = runLinks false
let runProofLinksWrite () : BlockResult = runLinks true

// ============================================================================
// Proof Bridge: the rows
// ============================================================================

/// What the value side of a group is.
type private Observed =
    /// An answer of the compiler's own functions.
    | Compiler
    /// A decision pinned here for the model's answer on a kernel the compiler lowered.
    | Pinned
    /// Plain arithmetic done here. No compiler function is in it: the group checks that
    /// the model computes what it is said to.
    | Arithmetic

/// One group of rows of one Lean type: (model term, observed value) pairs.
type private Group =
    { Name: string
      /// The link of src/ProofLinks.fs whose theorems are about the group's model;
      /// "" for a model no compiler code rests on.
      Link: string
      Observed: Observed
      /// The Lean type of both sides of a row.
      LeanType: string
      Rows: (string * string) list }

let private leanBool (b: bool) = if b then "true" else "false"
let private leanList (items: string seq) = "[" + String.concat ", " items + "]"
let private leanInt (v: bigint) = if v.Sign < 0 then $"({v})" else string v

let rec private words (alphabet: 'a list) (n: int) : 'a list list =
    if n = 0 then [ [] ]
    else [ for tail in words alphabet (n - 1) do for x in alphabet do yield x :: tail ]

open Blade.Types
open Blade.StructuralTransform

let private leanOp (op: TnfOp) : string =
    match op with
    | TnfSwap (x, y) -> $"op.Swap {x} {y}"
    | TnfNeg -> "op.Neg"
    | TnfConj -> "op.Conj"

let private leanOps (ops: TnfOp list) = leanList (List.map leanOp ops)

let private leanAction (a: Action) : string =
    $"RelativeAction.action.Action {leanBool a.Negated} {leanBool a.Conjugated}"

// ---- Types.sameIdentity against `strip` (BladeStructuralCalls) -------------

let private identities () : Group =
    let ids =
        [ AIDVariable "a", "identity.Base (root.VariableRoot 0)"
          AIDVariable "b", "identity.Base (root.VariableRoot 1)"
          AIDLiteral 0, "identity.Base (root.LiteralRoot 0)"
          AIDParameter ("a", 0), "identity.Base (root.ParameterRoot 0 0)"
          AIDParameter ("a", 1), "identity.Base (root.ParameterRoot 0 1)"
          AIDParameter ("b", 0), "identity.Base (root.ParameterRoot 1 0)"
          AIDAlias (AIDVariable "a", "b"), "identity.Alias (identity.Base (root.VariableRoot 0)) 1"
          AIDAlias (AIDAlias (AIDVariable "a", "b"), "c"), "identity.Alias (identity.Alias (identity.Base (root.VariableRoot 0)) 1) 2" ]
    { Name = "identities"; Link = "sharing-partition"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for (a, x) in ids do
            for (b, y) in ids do
                yield $"decide (strip ({x}) = strip ({y}))", leanBool (sameIdentity a b) ] }

// ---- StructuralTransform.normal against `normal`, `perm`, `same_perm` ------

let private normalForms () : Group =
    { Name = "normalForms"; Link = "transpose-normal-form"; Observed = Compiler; LeanType = "List Nat × List op × Bool"
      Rows =
        [ for rank in [ 2; 3; 4 ] do
            let alphabet =
                [ yield TnfNeg
                  yield TnfConj
                  for i in 0 .. rank - 1 do
                    for j in i + 1 .. rank - 1 do yield TnfSwap (i, j) ]
            for depth in 0 .. 3 do
                for ops in words alphabet depth do
                    let (perm, nf, ok) = normal rank ops
                    if not ok then bridgeFail $"StructuralTransform.normal rejected its own normal form at rank {rank}: {leanOps ops}"
                    let source = leanOps ops
                    let candidates = nf |> List.filter (function TnfSwap _ -> true | _ -> false) |> leanOps
                    yield $"((axes {rank}).map (perm {source}), normal {source} {candidates}, same_perm {rank} {source} {candidates})",
                          $"({leanList (perm |> Array.map string)}, {leanOps nf}, {leanBool ok})" ] }

// ---- StructuralTransform.relative against `relative_test` ------------------

let private relativeActions () : Group =
    let alphabet = [ TnfNeg; TnfConj; TnfSwap (0, 1); TnfSwap (1, 2) ]
    let forms = [ 0 .. 2 ] |> List.collect (words alphabet)
    { Name = "relativeActions"; Link = "relative-action"; Observed = Compiler; LeanType = "Option RelativeAction.action"
      Rows =
        [ for l in forms do
            for r in forms do
                let answer =
                    match relative 3 l r with
                    | Some a -> $"some ({leanAction a})"
                    | None -> "none"
                yield $"SharedTransform.relative_test 3 {leanOps l} {leanOps r}", answer ] }

// ---- StructuralTransform.signRoute against `typedDispatch` -----------------

let private signRoutes () : Group =
    let cls b = if b then SymAntisymmetric else SymSymmetric
    let operators =
        [ Blade.Ast.OpAdd, "Plus"; Blade.Ast.OpSub, "Minus"; Blade.Ast.OpMul, "Times"
          Blade.Ast.OpDiv, "Divide"; Blade.Ast.OpMod, "Other" ]
    { Name = "signRoutes"; Link = "sign-routes"; Observed = Compiler; LeanType = "SharedTransform.route"
      Rows =
        [ for x in [ false; true ] do
            for y in [ false; true ] do
                for (op, name) in operators do
                    for allow in (if op = Blade.Ast.OpDiv then [ false; true ] else [ false ]) do
                        let route =
                            match signRoute op (cls x) (cls y) allow with
                            | Reuse -> "SharedTransform.route.Reuse"
                            | Full -> "SharedTransform.route.Full"
                            | Gather b -> $"SharedTransform.route.Gather {leanBool b}"
                        yield $"SharedTransform.typedDispatch SharedTransform.bin.{name} {leanBool x} {leanBool y} {leanBool allow}", route ] }

// ---- IRStorage's per-class signatures against `mirror`, `strict` -----------

let private simpleClasses = [ SymSymmetric, "Sym"; SymAntisymmetric, "Anti"; SymHermitian, "Herm" ]
let private leanSimple (c: SymmetryClass) : string =
    match simpleClasses |> List.tryFind (fun (k, _) -> k = c) with
    | Some (_, name) -> $"SharedTransform.simple.{name}"
    | None -> bridgeFail $"{c} is not one of the three simple exchange classes"

let private storageClasses () : Group =
    { Name = "storageClasses"; Link = "storage-mirrors"; Observed = Compiler; LeanType = "RelativeAction.action × Bool"
      Rows =
        [ for (c, _) in simpleClasses do
            let beh = Blade.IRStorage.behaviorFor c
            if beh.Symmetry <> c then bridgeFail $"IRStorage.behaviorFor {c} answers for {beh.Symmetry}"
            let t =
                match beh.TransposeWithin () with
                | Blade.IRStorage.TIdentity -> Preserve
                | Blade.IRStorage.TNegatedCopy -> Negate
                | Blade.IRStorage.TConjugatedCopy -> Conjugate
                | other -> bridgeFail $"{c}: unexpected transpose behaviour {other}"
            let r =
                match beh.ReadTransform () with
                | Blade.IRStorage.TfIdentity -> Preserve
                | Blade.IRStorage.TfNegateOnSwap -> Negate
                | Blade.IRStorage.TfConjugateOnSwap -> Conjugate
            let strict =
                match beh.Canonicalize () with
                | Blade.IRStorage.CanonSortStrict -> true
                | Blade.IRStorage.CanonSort -> false
                | other -> bridgeFail $"{c}: unexpected canonicalization {other}"
            if mirrorOf c <> Some r || t <> r || inheritedMirror c [] <> r then
                bridgeFail $"{c}: transpose, read transform and mirror disagree"
            yield $"(SharedTransform.mirror {leanSimple c}, SharedTransform.strict {leanSimple c})",
                  $"({leanAction (action t)}, {leanBool strict})" ] }

let private gramClasses () : Group =
    { Name = "gramClasses"; Link = "storage-mirrors"; Observed = Compiler; LeanType = "SharedTransform.simple"
      Rows = [ for c in [ true; false ] do yield $"SharedTransform.gram {leanBool c}", leanSimple (classOf (gramMirror c)) ] }

let private wreathActions () : Group =
    { Name = "wreathActions"; Link = "storage-mirrors"; Observed = Compiler; LeanType = "RelativeAction.action"
      Rows =
        [ for bits in [ 2 .. 4 ] |> List.collect (words [ true; false ]) do
            let levels = bits |> List.map (fun b -> 2, b)
            yield $"SharedTransform.wreath {leanList (List.map leanBool bits)}",
                  leanAction (action (inheritedMirror SymWreath levels)) ] }

// ---- Lowered scalar kernels against `detect` (BladeKernelMirror) -----------

open Blade.IR

let private oneModule (source: string) : IRModule =
    match Blade.Lowering.lower source with
    | Ok p ->
        (match p.Modules with
         | [ m ] -> m
         | ms -> bridgeFail $"expected one module, got {ms.Length}")
    | Error message -> bridgeFail message

/// The decisions are regression pins for the detector over real lowered
/// kernels. They are not compiler observations.
let private kernelCases =
    [ "a + b", "Upper", "StrictUpper"
      "a - b", "StrictUpper", "Upper"
      "a * b", "Upper", "Upper"
      "a + b + a * b", "Upper", "KeepDense"
      "(a + b) * (a - b)", "StrictUpper", "StrictUpper"
      "a * a + b * b", "Upper", "Upper"
      "a + a * b", "KeepDense", "KeepDense"
      "a * b * a", "KeepDense", "KeepDense" ]

let private kernelTree (source: string) : string =
    let m = oneModule ("let x = [1, 2]\nlet y = [3, 4]\nlet r = method_for(x, y) <@> lambda(a, b) -> " + source + " |> compute")
    let f =
        match m.Functions with
        | [ f ] -> f
        | fs -> bridgeFail $"`{source}`: expected one lowered kernel, got {fs.Length}"
    let rec toLean (e: IRExpr) : string =
        match e with
        | IRVar (id, _) when id = f.Params[0].VarId -> "KernelMirror.expr.X"
        | IRVar (id, _) when id = f.Params[1].VarId -> "KernelMirror.expr.Y"
        | IRBinOp (IRElementwise, op, l, r, _) ->
            let name =
                match op with
                | IRAdd -> "Add"
                | IRSub -> "Sub"
                | IRMul -> "Mul"
                | _ -> bridgeFail $"`{source}`: an operator outside + - *"
            $"(KernelMirror.expr.{name} {toLean l} {toLean r})"
        | _ -> bridgeFail $"`{source}`: a kernel outside the scalar fragment"
    toLean f.Body

let private kernelPins () : Group =
    { Name = "kernelPins"; Link = "relative-action"; Observed = Pinned; LeanType = "KernelMirror.decision"
      Rows =
        [ for (source, plain, negative) in kernelCases do
            let tree = kernelTree source
            yield $"KernelMirror.detect false {tree}", $"KernelMirror.decision.{plain}"
            yield $"KernelMirror.detect true {tree}", $"KernelMirror.decision.{negative}" ] }

// ---- The sign rules of `+ - * /` on two packed integer operands, from the types of ----
// ---- the results: strict, inclusive or dense ---------------------------------

let private compilerCharacters () : Group =
    let source =
        "let v = [1, 2, 3]\n"
        + "let a = method_for(v, v) <@> lambda(x, y) where anticomm(x, y) -> x - y |> compute\n"
        + "let s = method_for(v, v) <@> lambda(x, y) where comm(x, y) -> x * y |> compute\n"
    { Name = "compilerCharacters"; Link = "sign-routes"; Observed = Compiler; LeanType = "Option Bool"
      Rows =
        [ for l in [ "a"; "s" ] do
            for r in [ "a"; "s" ] do
                for (op, bin) in [ "+", "Plus"; "-", "Minus"; "*", "Times"; "/", "Divide" ] do
                    let m = oneModule $"{source}let z = {l} {op} {r}\n"
                    let result =
                        match m.Bindings |> List.tryFind (fun b -> b.Name = "z") with
                        | Some b -> b
                        | None -> bridgeFail "no binding `z`"
                    let actual =
                        match stripUnits result.Type with
                        | ArrayElem a ->
                            (match a.IndexTypes |> List.map _.Symmetry with
                             | [ SymSymmetric ] -> "some false"
                             | [ SymAntisymmetric ] -> "some true"
                             | [ SymNone; SymNone ] -> "none"
                             | other -> bridgeFail $"`{l} {op} {r}`: unexpected index types {other}")
                        | other -> bridgeFail $"`{l} {op} {r}`: unexpected type {Blade.IRPrint.ppIRType other}"
                    let x, y = leanBool (l = "a"), leanBool (r = "a")
                    yield $"SharedTransform.result_sign (SharedTransform.typedDispatch SharedTransform.bin.{bin} {x} {y} false) {x}", actual ] }

// ---- Three models against plain arithmetic. No compiler function is in these ---
// ---- rows: indexed actions and the packed stream they fill are not built, and ---
// ---- the wrapping mirror is the arithmetic the generated code does. ------------

let private actionOracles () : Group list =
    let start = [| 2; -7; 11 |]
    let swap (a: int[]) = [| a[1]; a[0]; a[2] |]
    let sign = Array.mapi (fun i x -> if i % 2 = 1 then -x else x)
    let shift = Array.mapi (+)
    let ops =
        [ "IndexedAction.operation.Reindex IndexedAction.exchange01", swap
          "IndexedAction.operation.Sign (fun n => Nat.testBit n 0)", sign
          "IndexedAction.operation.Offset (fun n => (n : ℤ))", shift ]
    let chains = [ 0 .. 2 ] |> List.collect (words ops)
    let encode (c: (string * (int[] -> int[])) list) = leanList (List.map fst c)
    let run (c: (string * (int[] -> int[])) list) = List.fold (fun a (_, f) -> f a) start c
    let ints (xs: int seq) = leanList (xs |> Seq.map (fun v -> leanInt (bigint v)))
    let q = $"(fun k => ({ints start} : List ℤ).getD k 0)"
    let indexed =
        { Name = "indexedWords"; Link = ""; Observed = Arithmetic; LeanType = "List ℤ"
          Rows =
            [ for l in chains do
                for r in chains do
                    yield $"[0, 1, 2].map (IndexedAction.apply_frame (IndexedAction.delta {encode l} {encode r}) (IndexedAction.execute {encode l} {q}))",
                          ints (run r) ] }
    let packed =
        { Name = "packedReads"; Link = ""; Observed = Arithmetic; LeanType = "List ℤ"
          Rows =
            [ for l in chains do
                for r in chains do
                    if List.forall (fun (name: string, _) -> not (name.Contains "Sign")) (l @ r) then
                        let a, b = run l, run r
                        let expected = [ for x in a do for y in b do yield x + y ]
                        yield $"(let f := IndexedAction.delta {encode l} {encode r}; let buf := OrbitEmission.generate 3 f (IndexedAction.execute {encode l} {q}); [0, 1, 2].flatMap (fun i => [0, 1, 2].map (OrbitEmission.access 3 f buf i)))",
                              ints expected ] }
    let wrapped =
        { Name = "wrappedReads"; Link = "wrapping-triangle"; Observed = Arithmetic; LeanType = "List ℤ"
          Rows =
            [ for width in [ 32; 64 ] do
                let m = bigint.One <<< width
                let edges = [ -m / 2I; -1I; 0I; 1I; m / 2I - 1I ]
                let table = $"(fun k => ({leanList (List.map leanInt edges)} : List ℤ).getD k 0)"
                for neg in [ false; true ] do
                    for (expr, op) in [ "Add", (fun (x: bigint) (y: bigint) -> x + y); "Sub", (fun x y -> x - y); "Mul", (fun x y -> x * y) ] do
                        let expected = [ for x in edges do for y in edges do yield ((op x (if neg then -y else y)) % m + m) % m ]
                        yield $"(List.range 5).flatMap (fun i => (List.range 5).map (WrapMirror.chosen ({m} : ℤ) {leanBool neg} (KernelMirror.expr.{expr} KernelMirror.expr.X KernelMirror.expr.Y) {table} i))",
                              leanList (List.map leanInt expected) ] }
    [ indexed; packed; wrapped ]

// ---- The float pair law, view aliases, erased views and typed provenance ---
// ---- (the row groups of check-view-float.fsx) -------------------------------

open Blade.Ast
open Blade.TypedAst

let private bindings (source: string) : Map<string, TypedBinding> =
    let raw =
        match Blade.Parser.parseProgram source with
        | Ok p -> p
        | Error e -> bridgeFail $"parse error {e}\n{source}"
    match Blade.TypeCheck.typeCheck raw with
    | Error es -> bridgeFail (String.concat "\n" (List.map Blade.TypeEnv.formatCompileError es) + "\n" + source)
    | Ok (p, _, _) ->
        p.Modules
        |> List.collect _.Decls
        |> List.choose (function TDeclLet b -> Some (b.Name, b) | _ -> None)
        |> Map.ofList

let private binding (bs: Map<string, TypedBinding>) (name: string) : TypedBinding =
    match Map.tryFind name bs with
    | Some b -> b
    | None -> bridgeFail $"no binding `{name}`"

let private shape (b: TypedBinding) : string =
    match stripUnits b.Type with
    | ArrayElem t ->
        (match t.IndexTypes |> List.map _.Symmetry with
         | [ SymSymmetric ] -> "upper"
         | [ SymWreath ] -> "orbit"
         | [ SymSymmetric; SymSymmetric ] -> "product"
         | [ SymAntisymmetric ] -> "strict"
         | [ SymNone; SymNone ] -> "dense"
         | other -> bridgeFail $"`{b.Name}`: unexpected index types {other}")
    | t -> bridgeFail $"`{b.Name}`: expected a pair layout, got {Blade.IRPrint.ppIRType t}"

/// Project the typed body of a kernel onto `FloatDecision.tree`. Literal
/// equality and variable equality keep distinct namespaces. A divisor's token
/// includes its unary signs. Wrappers and local substitution are handled here,
/// independently of the compiler's own judgment.
let private projectKernel (f: TypedLambdaInfo) : string =
    let tokens = System.Collections.Generic.Dictionary<string, int>()
    let token (key: string) =
        if not (tokens.ContainsKey key) then tokens.Add(key, tokens.Count)
        tokens[key]
    let rec strip (e: TypedExpr) =
        match e.Kind with
        | TExprCompute u | TExprPure u | TExprBlock ([], Some u) -> strip u
        | _ -> e
    let rec divisor (env: Map<IRId, string * (string * bool) option>) (e: TypedExpr) : (string * bool) option =
        match (strip e).Kind with
        | TExprLit (LitFloat n) -> Some (string (BitConverter.DoubleToInt64Bits n), float32 n <> 0.0f)
        | TExprUnaryOp (OpNeg, u) -> divisor env u |> Option.map (fun (k, b) -> "neg(" + k + ")", b)
        | TExprVar (_, id, _) -> Map.tryFind id env |> Option.bind snd
        | TExprLet (_, id, v, t) -> divisor (Map.add id ("", divisor env v) env) t
        | TExprBlock (stmts, Some t) ->
            let bind names stmt =
                match stmt with
                | TStmtLet b -> Map.add b.VarId ("", divisor names b.Value) names
                | _ -> bridgeFail "a divisor block with a statement that is no `let`"
            divisor (List.fold bind env stmts) t
        | _ -> None
    let rec tree (env: Map<IRId, string * (string * bool) option>) (e: TypedExpr) : string =
        let child = tree env
        let binary (op: string) l r = $"(tree.{op} {child l} {child r})"
        match (strip e).Kind with
        | TExprVar (_, id, _) when id = f.Params[0].VarId -> "tree.A"
        | TExprVar (_, id, _) when id = f.Params[1].VarId -> "tree.B"
        | TExprVar (_, id, _) ->
            (match Map.tryFind id env with
             | Some (v, _) -> v
             | None ->
                 let slot = token ("v" + string id)
                 $"(tree.Capture {slot})")
        | TExprLit (LitFloat n) -> $"(tree.Lit {token (string (BitConverter.DoubleToInt64Bits n))})"
        | TExprLet (_, id, v, t) -> tree (Map.add id (child v, divisor env v) env) t
        | TExprBlock (stmts, Some t) ->
            let bind names stmt =
                match stmt with
                | TStmtLet b -> Map.add b.VarId (tree names b.Value, divisor names b.Value) names
                | _ -> bridgeFail "a kernel block with a statement that is no `let`"
            tree (List.fold bind env stmts) t
        | TExprUnaryOp (OpNeg, u) -> $"(tree.Opp {child u})"
        | TExprUnaryOp (OpMath "abs", u) -> $"(tree.Magnitude {child u})"
        | TExprBinOp (Elementwise, OpAdd, l, r) -> binary "Plus" l r
        | TExprBinOp (Elementwise, OpSub, l, r) -> binary "Minus" l r
        | TExprBinOp (Elementwise, OpMul, l, r) -> binary "Times" l r
        | TExprBinOp (Elementwise, OpDiv, l, r) ->
            (match divisor env r with
             | Some (k, b) -> $"(tree.Quot {child l} {token k} {leanBool b})"
             | None -> "tree.Outside")
        | _ -> bridgeFail "a kernel node the projection does not know"
    tree Map.empty f.Body

let private floatGroups () : Group list =
    let law = ResizeArray<string * string>()
    let local = ResizeArray<string * string>()
    let repeatedRows = ResizeArray<string * string>()
    let layout = ResizeArray<string * string>()
    let operands = [ "a"; "b"; "-a"; "abs(b)"; "a+b"; "b+a"; "a-b"; "a*b"; "a/2.0"; "h"; "0.5" ]
    let kernels =
        [ for x in operands do
            for y in operands do
                for op in [ "+"; "-"; "*" ] do yield $"({x}) {op} ({y})"
          yield! [ "a + -(-a)"; "a - (-a)"; "(a+b) + (b+a)"; "(a+b) - (b+a)"
                   "a / b"; "(a+b) / h"; "(a+b) / -2.0"; "(a+b) / 0.0"
                   "(a+b) * (a*b)"; "(a+b) * (a/b)"; "(a+b) * abs(a*b)"
                   "(a+b) * (1.0 + 2.0)"; "(a+b) * (1.0 + h)"
                   "(a+b) / 1.0e-50"; "(a+b) / 1.0e-20"; "(a+b) * (a*b + b*a)"
                   "(a+b) * (a / 2.0 * (b / 2.0))"; "(a+b) * (a / 2.0 * (b / 3.0))"
                   "(a+b) * (abs(a) * abs(b))"; "(-a + -b)"; "abs(a-b) * (a+b)"
                   "{ let c = a + b\n c * h }" ] ]
    // These also pass through the layout decision, with `comm` and a stable
    // stored root: accepted and refused trees.
    let layouts =
        [ "a+b"; "(a+b)*h"; "(a+b)*abs(a*b)"; "(a+b)/2.0"; "a*a+b*b"
          "a*a*a+b*b*b"; "(a+b)+(b+a)"; "a*b"; "a+b+h"
          "((a+1.0)+b)-1.0"; "(a+b)/h"; "-(-(a*h)) + -(-(b*h))"
          "(a*h)*1.0 + (b*h)*1.0"; "(a-(-(a*h))) + (b-(-(b*h)))" ]
    for width in [ 32; 64 ] do
        let prefix = $"type I = Idx<3>\nlet x: Array<Float{width} like I> = [1.0, 2.0, 4.0]\nlet h: Float{width} = 0.5\n"
        let locals =
            [ for (rhs, term) in
                [ "2.0", "(rhs.Literal 1 true)"; "0.0", "(rhs.Literal 2 false)"
                  "h", "rhs.Other"; "a", "rhs.Other"; "a+b", "rhs.Other" ] do
                for (useSite, ref) in [ "d", "(rhs.Local 0)"; "-d", "(rhs.Negative (rhs.Local 0))"; "s", "(rhs.Local 1)" ] do
                    let body = $"{{ let d: Float{width} = {rhs}\n let s = -d\n (a+b) / {useSite} }}"
                    let env = $"(LiteralDivisor.bind (LiteralDivisor.bind LiteralDivisor.empty 0 {term}) 1 (rhs.Negative (rhs.Local 0)))"
                    yield body, $"(LiteralDivisor.project Nat.add {env} (tree.Plus tree.A tree.B) {ref})" ]
            |> Map.ofList
        let repeated =
            [ for depth in [ 0; 1; 2; 3; 4; 8; 16 ] do
                let nest (f: string -> string) (seed: string) = List.fold (fun x _ -> f x) seed [ 1 .. depth ]
                let value = nest (fun s -> $"-({s})") "2.0"
                let rhs = nest (fun s -> $"(rhs.Negative {s})") "(rhs.Literal 1 true)"
                for viaAlias in [ false; true ] do
                    let alias, ref, links =
                        if viaAlias then "\n let t = -d", "t", ", (1, rhs.Negative (rhs.Local 0))"
                        else "", "d", ""
                    let body = $"{{ let d: Float{width} = {value}{alias}\n (a+b)*{ref}/{ref} }}"
                    let spec = $"BridgeDefs.reuse [(0, {rhs}){links}] {(if viaAlias then 1 else 0)}"
                    yield body, spec ]
            |> Map.ofList
        let extra =
            [ $"{{ let d: Float{width} = 2.0\n (a+b) / d }}"
              $"{{ let d: Float{width} = 2.0\n (a+b)*(a/d*(b/2.0)) }}"
              $"{{ let d: Float{width} = 2.0\n (a+b)*(a/d*(b/3.0)) }}"
              $"{{ let d: Float{width} = 2.0\n (a+b)*(a/d*(b/ -(-d))) }}" ]
        let typedKernels =
            kernels @ extra @ (locals |> Map.toList |> List.map fst)
            |> List.filter (fun k -> width = 64 || not (k.Contains "1.0e-50"))
        // A parameter as divisor contradicts `comm`: that case goes through
        // the law query only, before a `comm` declaration would be refused.
        let localLayouts = locals |> Map.toList |> List.map fst |> List.filter (fun k -> not (k.Contains " = a\n"))
        for (withComm, bodies) in
            [ false, typedKernels
              true, layouts @ [ extra.Head ] @ localLayouts @ (repeated |> Map.toList |> List.map fst) ] do
            let clause = if withComm then " where comm(a,b)" else ""
            for batch in List.chunkBySize 32 bodies do
                let source =
                    batch
                    |> List.mapi (fun i e -> $"let r{i} = method_for(x,-x) <@> lambda(a,b){clause} -> {e} |> compute\n")
                    |> String.concat ""
                let bs = bindings (prefix + source)
                for (i, e) in List.indexed batch do
                    let b = binding bs $"r{i}"
                    let f =
                        match b.Value.Kind with
                        | TExprCompute { Kind = TExprApply { Kernel = { Kind = TExprLambda f } } } -> f
                        | _ -> bridgeFail $"no kernel in `{e}`"
                    let expr = projectKernel f
                    let arg (id: IRId) = f.Params |> List.tryFind (fun p -> p.VarId = id) |> Option.map _.Type
                    let actual =
                        match Blade.Deduce.floatPairLaw id arg f.Params[0].VarId f.Params[1].VarId f.Body with
                        | None -> "none"
                        | Some v ->
                            let parity =
                                match v.JointSign with
                                | Blade.Deduce.SOdd -> "some true"
                                | Blade.Deduce.SEven -> "some false"
                                | Blade.Deduce.SUnknown -> "none"
                            $"some ({leanBool v.Commutes}, {parity}, {leanBool v.DiagonalZero})"
                    law.Add($"FloatDecision.inspect {expr}", actual)
                    match Map.tryFind e locals with
                    | Some projected when not withComm -> local.Add($"FloatDecision.inspect {projected}", actual)
                    | _ -> ()
                    match Map.tryFind e repeated with
                    | Some spec -> repeatedRows.Add($"FloatDecision.inspect ({spec})", actual)
                    | None -> ()
                    if withComm then layout.Add($"FloatDecision.strict {expr}", leanBool (shape b = "strict"))
    let inspected = "Option (Bool × Option Bool × Bool)"
    [ { Name = "floatLaw"; Link = "float-pair-law"; Observed = Compiler; LeanType = inspected; Rows = List.ofSeq law }
      { Name = "localDivisor"; Link = "literal-prefix"; Observed = Compiler; LeanType = inspected; Rows = List.ofSeq local }
      { Name = "repeatedLiteral"; Link = "literal-prefix"; Observed = Compiler; LeanType = inspected; Rows = List.ofSeq repeatedRows }
      { Name = "floatLayout"; Link = "float-pair-law"; Observed = Compiler; LeanType = "Bool"; Rows = List.ofSeq layout } ]

let private aliasGroups () : Group list =
    let header =
        "type I = Idx<2>\n"
        + "let Q: Array<Float64 like I,I> = [[1.0,2.0],[3.0,4.0]]\n"
        + "function f(x: T^2, y: T^2) where comm(x,y) =\n"
        + "    method_for(x,y) <@> lambda(a,b) where comm(a,b) -> prodsum(a,b) |> compute\n"
    let call = ResizeArray<string * string>()
    let forms =
        [ "-(-Q)", "[op.Neg, op.Neg]", "Q"
          "-Q", "[op.Neg]", "-Q"
          "transpose(Q,[0,1])", "[op.Swap 0 1]", "transpose(Q,[0,1])"
          "-transpose(Q,[0,1])", "[op.Swap 0 1, op.Neg]", "-transpose(Q,[0,1])" ]
    for (view, word, original) in forms do
        for depth in [ 0; 1; 2; 4 ] do
            let lets = [ for i in 1 .. depth -> $"let v{i} = v{i - 1}\n" ] |> String.concat ""
            let v = $"v{depth}"
            let tests =
                [ original, v, "[]"
                  original, "-(-" + v + ")", "[op.Neg, op.Neg]"
                  original, "transpose(transpose(" + v + ",[0,1]),[0,1])", "[op.Swap 0 1, op.Swap 0 1]"
                  original, "transpose(" + v + ",[0,1])", "[op.Swap 0 1]" ]
            let src = tests |> List.mapi (fun i (l, r, _) -> $"let p{i} = f({l},{r})\n") |> String.concat ""
            let bs = bindings (header + "let v0 = " + view + "\n" + lets + src)
            let links = [ for i in 1 .. depth -> $"ViewAlias.link.Link {i} true []" ] |> leanList
            for (i, (_, _, suffix)) in List.indexed tests do
                call.Add($"BridgeDefs.shares {word} {links} {suffix}", leanBool (shape (binding bs $"p{i}") = "upper"))
    // Copies alternating with real swaps and a negation, compared with another
    // spelling of the same view and with the untransformed root.
    let mixedSource =
        "let v0 = transpose(Q,[0,1])\nlet v1 = v0\nlet v2 = -v1\nlet v3 = v2\n"
        + "let v4 = transpose(v3,[0,1])\nlet v5 = v4\nlet p = f(-Q,v5)\nlet q = f(Q,v5)\n"
    let mixed = bindings (header + mixedSource)
    let mixedLinks =
        "[ViewAlias.link.Link 1 true [op.Swap 0 1], ViewAlias.link.Link 2 true [], ViewAlias.link.Link 3 true [op.Neg], "
        + "ViewAlias.link.Link 4 true [], ViewAlias.link.Link 5 true [op.Swap 0 1], ViewAlias.link.Link 6 true []]"
    let mixedRows =
        [ for (name, word) in [ "p", "[op.Neg]"; "q", "[]" ] do
            yield $"BridgeDefs.compareViews {word} [] {mixedLinks} []", leanBool (shape (binding mixed name) = "upper") ]
    let guardRows =
        [ for (decl, tail) in
            [ "let mut B = C", ""; "let B: Array<Float64 like I,I> = C", ""; "let B = C", "B(0,0) = 7.0\n" ] do
            let bs = bindings (header + "let C = -(-Q)\n" + decl + "\nlet p = f(Q,B)\n" + tail)
            yield "BridgeDefs.shares [op.Neg, op.Neg] [ViewAlias.link.Link 1 false []] []", leanBool (shape (binding bs "p") = "upper") ]
    [ { Name = "aliasCall"; Link = "view-alias"; Observed = Compiler; LeanType = "Bool"; Rows = List.ofSeq call }
      { Name = "aliasMixed"; Link = "view-alias"; Observed = Compiler; LeanType = "Bool"; Rows = mixedRows }
      { Name = "aliasGuard"; Link = "view-alias"; Observed = Compiler; LeanType = "Bool"; Rows = guardRows } ]

let private retypedHeader =
    "let static tree = [2,0,0]\n"
    + "type Tree = TreeIdx<tree>\n"
    + "let T: Array<Float64 like Tree> = [1.0,2.0]\n"
    + "let P = leaves(T)\n"

let private erasedGroups () : Group list =
    let header =
        "type S = SymIdx<2,3>\n"
        + "let Q: Array<Int64 like S> = [[2,5,9],[3,7],[11]]\n"
        + "let C = Q\n"
        + "let static one = 1\n"
        + "let K = lambda(a,b) where comm(a,b) -> a*b\n"
    let sym = "ErasedViews.exchange SharedTransform.simple.Sym"
    let forms =
        [ "C", "[]"
          "transpose(C,[0,1])", $"[{sym}]"
          "replicate(one,C)", "[ErasedViews.replicate 1]"
          "replicate(2-1,transpose(replicate(1,C),[0,1]))", $"[ErasedViews.replicate 1, {sym}, ErasedViews.replicate 1]" ]
    let views =
        [ for (form, steps) in forms do
            for (decl, tail, stable) in
                [ "let T", "", true; "let mut T", "", false; "let T: Array<Int64 like S>", "", false
                  "let T", "T(0,1) = 42\n", false ] do
                let src = $"{header}{decl} = {form}\nlet p = method_for(C,{form}) <@> K |> compute\nlet q = method_for(C,T) <@> K |> compute\n{tail}"
                let bs = bindings src
                for (name, admit) in [ "p", true; "q", stable ] do
                    yield $"BridgeDefs.shares [] [ErasedViews.checked_link 1 {leanBool admit} {steps}] []",
                          leanBool (shape (binding bs name) = "orbit") ]
    // `leaves(T)` returns a variable with another index type. Wrapping it in
    // an identity cannot turn that retyping into a bare variable.
    let retyped =
        bindings
            (retypedHeader
             + "let K = lambda(a,b) where comm(a,b) -> a*b\n"
             + "function f(x: T^1, y: T^1) where comm(x,y) =\n"
             + "    method_for(x,y) <@> lambda(a,b) where comm(a,b) -> a*b |> compute\n"
             + "let direct = method_for(leaves(T),replicate(1,leaves(T))) <@> K |> compute\n"
             + "let named = method_for(P,replicate(1,P)) <@> K |> compute\n"
             + "let packed = method_for((leaves(T),replicate(1,leaves(T)))) <@> K |> compute\n"
             + "let called = f(leaves(T),replicate(1,leaves(T)))\n"
             + "let namedPack = method_for((P,replicate(1,P))) <@> K |> compute\n"
             + "let namedCall = f(P,replicate(1,P))\n"
             + "let neg = method_for(-leaves(T),-leaves(T)) <@> K |> compute\n"
             + "let v: Array<Float64 like Idx<2>> = [1.0,2.0]\n"
             + "let negNamed = method_for(-v,-replicate(1,v)) <@> K |> compute\n")
    let boundary =
        [ for (name, steps) in
            [ "direct", "[ErasedViews.stage.Boundary, ErasedViews.replicate 1]"; "named", "[ErasedViews.replicate 1]" ] do
            yield $"BridgeDefs.shares [] [ErasedViews.checked_link 1 true {steps}] []", leanBool (shape (binding retyped name) = "upper") ]
    let provenance =
        [ for name in [ "direct"; "packed"; "called"; "named"; "namedPack"; "namedCall"; "neg"; "negNamed" ] do
            let start = if name.StartsWith "named" || name = "negNamed" then "[]" else "[ErasedViews.stage.Boundary]"
            let suffix = if name.StartsWith "neg" then "[ErasedViews.stage.Keep op.Neg]" else "[ErasedViews.stage.Pass]"
            yield $"BridgeDefs.pair {start} {suffix}", leanBool (shape (binding retyped name) = "upper") ]
    [ { Name = "erasedView"; Link = "view-alias"; Observed = Compiler; LeanType = "Bool"; Rows = views }
      { Name = "erasedBoundary"; Link = "view-alias"; Observed = Compiler; LeanType = "Bool"; Rows = boundary }
      { Name = "provenance"; Link = "sharing-partition"; Observed = Compiler; LeanType = "Bool"; Rows = provenance } ]

/// Four positions, each a named retyping (`P`) or an unnamed one (`leaves(T)`),
/// plain or under an identity step. Two unnamed retypings stay distinct, also
/// beside two positions that do share.
let private fourPatterns = [ "nnrr"; "rrnn"; "nrnr"; "nnnn" ]
let private fourArguments (pattern: string) =
    pattern
    |> Seq.mapi (fun i c ->
        let a = if c = 'n' then "P" else "leaves(T)"
        if i % 2 = 0 then a else $"replicate(1,{a})")
    |> String.concat ","
let private fourLabels (pattern: string) =
    pattern
    |> Seq.map (fun c -> if c = 'n' then "BridgeDefs.plain" else "BridgeDefs.retyped")
    |> String.concat " "
    |> sprintf "BridgeDefs.fourLabels %s"

/// The classes of a loop's operands, written out or as one tuple.
let private loopClasses () : Group =
    { Name = "loopClasses"; Link = "sharing-partition"; Observed = Compiler; LeanType = "List ℕ"
      Rows =
        [ for pattern in fourPatterns do
            for pack in [ false; true ] do
                let operands = if pack then "(" + fourArguments pattern + ")" else fourArguments pattern
                let src = $"let q = method_for({operands}) <@> lambda(a,b,c,d) where comm(a,b,c,d) -> a*b*c*d |> compute\n"
                let bs = bindings (retypedHeader + src)
                match (binding bs "q").Value.Kind with
                | TExprCompute { Kind = TExprApply info } ->
                    let reps = ResizeArray<ArrayIdentity>()
                    let number (id: ArrayIdentity) =
                        match Seq.tryFindIndex (sameIdentity id) reps with
                        | Some i -> string i
                        | None ->
                            reps.Add id
                            string (reps.Count - 1)
                    yield fourLabels pattern, leanList (info.Identities |> List.map number)
                | _ -> bridgeFail $"no loop in `{src}`" ] }

/// The optimization decisions recorded while `run` runs.
let private decisionsOf (run: unit -> 'a) : Blade.Effects.Decision list =
    Blade.Effects.Decisions.start ()
    try
        run () |> ignore
        Blade.Effects.Decisions.drain ()
    finally Blade.Effects.Decisions.drain () |> ignore

// ---- The storage class of a pair of operands: a call's two arguments, and --
// ---- two views of one stable array ------------------------------------------

let private corpusFile (area: string) (id: string) : string =
    match Blade.Tests.TestMap.repoRoot () with
    | None -> bridgeFail "not inside a checkout, so there are no corpus files"
    | Some root ->
        match Directory.GetFiles(Path.Combine(root, "tests", "corpus", area), id + "_*.blade") with
        | [| file |] -> File.ReadAllText file
        | files -> bridgeFail $"tests/corpus/{area}/{id}: {files.Length} files"

// Exercise the real optimizer, then independently try corrupt replacements
// against the production guard. Case 554 must retain its writable snapshot.
let private transposeReplays () : Group list =
    let m = oneModule (corpusFile "index-types" "546")
    let sites = (OptimizePlans.plans ()).ProofSites |> List.rev
    let ws = ProofObligations.transposes sites
    let expected =
        [ "T3", [0,1; 0,1; 0,1], [(0,1)]
          "R", [0,1; 1,2; 0,1], [(0,2)]
          "t", [0,1; 1,2; 0,1], [(0,2)] ]
    if (ws |> List.map (fun w -> w.Subject, w.Source.Swaps, w.Replacement.Swaps)) <> expected then
        bridgeFail "index-types/546: missing, extra or incorrect transpose witnesses"
    let mutable batches = []
    let checkBatch batch =
        batches <- batch :: batches
        Ok ()
    let unsupported : ProofObligations.Site = { Subject = "copy"; Evidence = ProofObligations.Unsupported "last copy" }
    let rejected = { unsupported with Evidence = ProofObligations.Rejected "inconsistent IR" }
    let assess = ProofObligations.assess checkBatch
    if (assess ProofObligations.Off sites).Outcome <> ProofObligations.Disabled
       || (assess ProofObligations.On []).Outcome <> ProofObligations.NoObligations
       || (assess ProofObligations.On [ unsupported ]).Outcome <> ProofObligations.NoObligations then
        bridgeFail "off or empty batches reported a proof"
    match (assess ProofObligations.On (sites @ [ rejected ])).Outcome with
    | ProofObligations.Failed _ when batches.IsEmpty -> ()
    | _ -> bridgeFail "a guard rejection or disabled batch reached Lean"
    let mixed = assess ProofObligations.On (sites @ [ unsupported; sites.Head ])
    if mixed.Outcome <> ProofObligations.Checked || ProofObligations.counts mixed <> (4, 1, 0)
       || batches <> [ mixed.Nodes ] || (mixed.Nodes |> List.map _.Site) <> [Some 0; Some 1; Some 2; Some 3] then
        bridgeFail "replay lost an occurrence or silently dropped an unsupported site"
    let failed = ProofObligations.assess (fun _ -> Error "failure") ProofObligations.On sites
    if failed.Outcome <> ProofObligations.Failed "failure" || not ((LeanLayer.coverageJson failed).Contains "\"kernel_checked\":0") then
        bridgeFail "a failed batch credited one or more sites"
    let a = m.Bindings |> List.find (fun b -> b.Name = "A")
    let root = IRVar (a.Id, a.Type)
    let chain steps = steps |> List.fold (fun node (i, j) -> IRTranspose (node, i, j)) root
    let reflected = chain [0,1; 1,2; 0,1]
    if Result.isOk (TransposeReplay.check "R" reflected (chain [(0,1)])) then
        bridgeFail "accepted (0,1) in place of (0,2)"
    let cycle = chain [0,1; 1,2; 0,1; 0,1]
    let check = TransposeReplay.check "cycle" cycle
    let valid =
        match check (chain [0,1; 1,2]) with
        | Error why -> bridgeFail $"valid cycle rejected: {why}"
        | Ok w -> w
    let wrong =
        [ "reversed swaps", chain [1,2; 0,1]
          "another root", IRTranspose (IRTranspose (IRVar (a.Id + 1, a.Type), 0, 1), 1, 2)
          "another occurrence", IRTranspose (IRTranspose (IRVar (a.Id, a.Type), 0, 1), 1, 2)
          "high axis", chain [(0,3)]
          "negative axis", chain [(-1,1)]
          "payload", IRArrayNegate root
          "same length", cycle ]
    for (label, candidate) in wrong do
        if Result.isOk (check candidate) then bridgeFail $"accepted {label}"
    if Result.isOk (TransposeReplay.check "empty" (chain [0,1; 0,1]) root) then
        bridgeFail "accepted removal of the final copy"
    oneModule (corpusFile "index-types" "554") |> ignore
    if not (OptimizePlans.plans ()).ProofSites.IsEmpty then
        bridgeFail "another compilation's replay leaked, or a writable identity was certified"
    // Repeated sites are distinct, even if their evidence text would coalesce.
    let complete = "blade-transpose-v5 0\nblade-transpose-v5 1\n"
    if Result.isError (LeanLayer.replayResult 2 (0, complete, ""))
       || Result.isOk (LeanLayer.replayResult 2 (1, complete, ""))
       || Result.isOk (LeanLayer.replayResult 2 (0, "blade-transpose-v5 0\n", ""))
       || Result.isOk (LeanLayer.replayResult 2 (0, complete + "blade-transpose-v1 2\n", ""))
       || Result.isOk (LeanLayer.replayResult 2 (0, complete.Replace("v5 1", "v5 0"), "")) then
        bridgeFail "incorrect Lean replay completion check"
    let r = valid.Replacement
    let invalid =
        [ { r with Root = r.Root + 1 }
          { r with Axes = List.rev r.Axes }
          { r with Steps = List.rev r.Steps }
          { r with Steps = [TransposeReplay.Exchange (0,3)] }
          { r with ResultAxes = [] }
          { r with Steps = [] } ]
    [ { Name = "transposeReplays"; Link = "transpose-normal-form"; Observed = Compiler; LeanType = "Bool"
        Rows = [ for w in valid :: ws -> LeanLayer.replayTerm w, "true" ] }
      { Name = "transposeRefusals"; Link = "transpose-normal-form"; Observed = Pinned; LeanType = "Bool"
        Rows =
          [ let actual = ws[1]
            // A shared lie used to pass both equal-summary and equal-result checks.
            let badAxes (s: TransposeReplay.Side) = { s with Axes = [4;5;6]; ResultAxes = [4;5;6] }
            yield LeanLayer.replayTerm { actual with Source = badAxes actual.Source; Replacement = badAxes actual.Replacement }, "false"
            let altered = { actual.Replacement with Steps = [TransposeReplay.Exchange (0,1)] }
            yield LeanLayer.replayTerm { actual with Replacement = altered }, "false"
            for bad in invalid do yield LeanLayer.replayTerm { valid with Replacement = bad }, "false" ] } ]

// Every exact root must keep its proof dependencies exact. A licensed
// root can use an exact walk, and contributes only licensed credit.
let private computationReplays capture =
    let roots nodes = nodes |> List.filter (fun (n: ProofObligations.Node) -> n.Site.IsSome)
    for id, count, theorem in
        [ "551", 2, "alias_after_payload"; "558", 4, "accepted_payload_splice"
          "559", 6, "accepted_payload"; "561", 3, "strict_fold"
          "562", 3, "accepted_point"; "568", 2, "strict_fold" ] do
        let nodes = capture id
        let sites = roots nodes
        if sites.Length <> count || (sites |> List.exists (fun n -> n.Guarantee <> ProofObligations.Exact)) ||
           not ((LeanLayer.replayFile nodes).Contains (theorem: string)) then
            bridgeFail $"{id}: lost an exact proof or dependency"
    let batch = capture "560"
    let sites = roots batch
    let repro = Blade.Toolchain.fpReproEnabled ()
    let expected = if repro then 4, 0 else 1, 4
    let report outcome : ProofObligations.Report = { Sites = []; Identities = []; Nodes = batch; Outcome = outcome }
    let counts = report >> ProofObligations.guaranteeCounts
    if counts ProofObligations.Checked <> expected || counts ProofObligations.Disabled <> (0, 0) ||
       counts (ProofObligations.Failed "partial replay") <> (0, 0) ||
       not (sites |> List.forall (fun n ->
            match n.Dependencies, n.Claim with
            | [ dep ], ProofObligations.Rewrite (ProofObligations.FoldAbsorption f) ->
                batch[dep].Claim = ProofObligations.WalkCheck f.Walk &&
                (not repro || (f.Repro && f.Rule = ProofObligations.Strict))
            | _ -> false)) then
        bridgeFail "560: incorrect order proof or guarantee counts"
    let exact = sites |> List.find (fun n -> n.Subject = "si")
    let relabel i guarantee =
        batch |> List.map (fun n -> if n.Id = i then { n with Guarantee = guarantee } else n)
    let weakened = relabel exact.Dependencies.Head ProofObligations.Licensed
    if ProofObligations.guaranteesValid weakened || ProofObligations.validBatch weakened then
        bridgeFail "exact result accepted a licensed premise"
    if not repro then
        let generated = LeanLayer.replayFile batch
        if not (generated.Contains "wrap_add" && generated.Contains "licensed_fold") ||
           ProofObligations.validBatch (relabel sites.Head.Id ProofObligations.Exact) then
            bridgeFail "licensed Float64 replay upgraded to equality"

// Real typed decisions and optimizer roots must share a proof, but the
// read and the separate allocator decision still need their own premises.
let private structuralReplays () =
    let capture id =
        oneModule (corpusFile "structural-identity" id) |> ignore
        LeanLayer.review ProofObligations.Off
    let direct = capture "001"
    let batch = direct.Nodes
    let useNode = batch |> List.find (fun n -> n.Site.IsSome)
    let key = batch[useNode.Dependencies.Head]
    let p, graph =
        match key.Claim with
        | ProofObligations.Rewrite (ProofObligations.TypedIdentity (p, s)) -> p, s
        | _ -> bridgeFail "001: expected a typed premise"
    let u =
        match useNode.Claim with
        | ProofObligations.Rewrite (ProofObligations.StructuralUse u) -> u
        | _ -> bridgeFail "001: expected an observed read"
    if direct.Identities.Length <> 2 || useNode.Dependencies <> [key.Id; key.Dependencies.Head] ||
       u.Destination.IsSome || u.Storage <> Some graph || u.Key <> p.Certificate ||
       not ((LeanLayer.replayFile batch).Contains $"step{key.Id}.1") then
        bridgeFail "001: the read lost its typed or storage prerequisite"
    let change (node: ProofObligations.Node) =
        batch |> List.map (fun n -> if n.Id = node.Id then node else n)
    let replace useInfo =
        change { useNode with Claim = ProofObligations.Rewrite (ProofObligations.StructuralUse useInfo) }
    let wrong = { p with Selected = StructuralReplay.Named (u.Key.Version, [TnfSwap (0,1)]) }
    let corrupt =
        [ change { key with Guarantee = ProofObligations.Licensed }
          change { key with Claim = ProofObligations.Rewrite (ProofObligations.TypedIdentity (wrong, graph)) }
          change { useNode with Dependencies = [key.Id] }
          change { useNode with Dependencies = List.rev useNode.Dependencies }
          replace { u with Storage = None }
          replace { u with Tail = [] }
          replace { u with Key = { u.Key with Version = u.Key.Version + 1 } }
          replace { u with Key = { u.Key with Scope = "Other" } }
          replace { u with Key = { u.Key with Negative = true } }
          replace { u with Key = { u.Key with Permutation = [1;0] } } ]
    if not (ProofObligations.validBatch batch) || List.exists ProofObligations.validBatch corrupt then
        bridgeFail "001: accepted a mismatched identity, storage premise or action"
    // Rebuilding the DAG with a different module must mint a local key
    // even when the IDs and all projected operations happen to coincide.
    let other = { u with Key = { u.Key with Scope = "Other" } }
    let independent = ProofObligations.build (direct.Identities @
        [ { Subject = useNode.Subject; Evidence = ProofObligations.Supported (ProofObligations.StructuralUse other) } ])
    let dep = (List.last independent).Dependencies.Head
    match independent[dep].Claim with
    | ProofObligations.KeyCheck k when k = other.Key -> ()
    | _ -> bridgeFail "001: value proof escaped its module"

    // Re-read the actual IR. A structurally equal but separately built
    // root, or a path that points to the wrong binder, must be refused.
    let m = oneModule (corpusFile "structural-identity" "001")
    let q = m.Bindings |> List.find (fun b -> b.Name = "Q")
    let leaf = IRVar (q.Id, q.Type)
    let swap x = IRTranspose (x, 0, 1)
    let project = StructuralReplay.check m.Name
    let inner = swap leaf
    let outer = swap (IRVar (q.Id + 1, typeOf inner))
    let wrongLeaf = IRVar (q.Id, q.Type)
    if Result.isError (project [(q.Id + 1, inner)] outer leaf) ||
       Result.isOk (project [(q.Id + 2, inner)] outer leaf) ||
       Result.isOk (project [] (swap inner) wrongLeaf) ||
       Result.isOk (project [] (swap inner) (IRArrayNegate leaf)) then
        bridgeFail "001: structural IR projection did not preserve the path, leaf and action"
    let named = capture "018"
    let paths = named.Nodes |> List.choose (fun n ->
        match n.Claim with
        | ProofObligations.Rewrite (ProofObligations.StructuralUse u) ->
            match named.Nodes[n.Dependencies.Head].Claim with
            | ProofObligations.Rewrite (ProofObligations.TypedIdentity (p, _)) ->
                Some (List.map fst u.Path, Option.toList p.Through)
            | _ -> None
        | _ -> None)
    if paths.Length <> 2 || paths |> List.exists (fun (a,b) -> a.IsEmpty || a <> b) then
        bridgeFail "018: a named transpose or negation lost its snapshot"
    let copies = capture "057"
    let aliases = copies.Nodes |> List.choose (fun n ->
        match n.Claim with
        | ProofObligations.Rewrite (ProofObligations.ReadOnlyAlias _) -> Some n.Subject
        | _ -> None)
    if List.contains "C" aliases || not (List.contains "D" aliases) ||
       not ((LeanLayer.replayFile copies.Nodes).Contains "after_materialization") then
        bridgeFail "057: an integer value identity was confused with storage aliasing"
    let typedOnly = capture "012"
    if not typedOnly.Sites.IsEmpty || typedOnly.Identities.Length <> 2 ||
       not (ProofObligations.validBatch typedOnly.Nodes) then
        bridgeFail "012: standalone type-checker coverage changed"
    oneModule "let plain = 1" |> ignore
    if not (LeanLayer.review ProofObligations.Off).Nodes.IsEmpty then
        bridgeFail "a certificate escaped its compilation"

// Probe both stages of the production optimizer. A protected mutable
// snapshot may lose its swaps but must still get a separate pool.
let private storageReplays () : Group list =
    let capture id =
        oneModule (corpusFile "index-types" id) |> ignore
        (OptimizePlans.plans ()).ProofSites |> List.rev |> ProofObligations.build
    structuralReplays ()
    computationReplays capture
    let retained = capture "547"
    if retained.Length <> 2 || not (retained |> List.forall (fun n ->
        match n.Claim with
        | ProofObligations.Rewrite (ProofObligations.BindingCopy _) -> true
        | _ -> false)) then bridgeFail "547: two independent copies required"
    let protectedBlock = capture "553"
    if protectedBlock.Length <> 1 || protectedBlock.Head.Subject <> "result2" then
        bridgeFail "553: a mutable block alias lost its snapshot"
    for id in [ "554"; "555" ] do
        if not (capture id).IsEmpty then bridgeFail $"{id}: certified a writable view or writing pipeline"
    let batch = capture "556"
    let roots = batch |> List.filter (fun n -> n.Site.IsSome)
    let splices = roots |> List.filter (fun n ->
        match n.Claim with ProofObligations.Rewrite (ProofObligations.NamedSplice _) -> true | _ -> false)
    let aliases = roots |> List.filter (fun n ->
        match n.Claim with ProofObligations.Rewrite (ProofObligations.ReadOnlyAlias _) -> true | _ -> false)
    if roots.Length <> 6 || splices.Length <> 2 || aliases.Length <> 3 ||
       splices[0].Dependencies.Head <> splices[1].Dependencies.Head ||
       not (aliases |> List.forall (fun n ->
           n.Dependencies.Length = 2 && batch[n.Dependencies[1]].Subject = n.Subject)) then
        bridgeFail "556: wrong shared stability, copy or alias prerequisites"
    let replace (target: ProofObligations.Node) deps =
        batch |> List.map (fun n -> if n.Id = target.Id then { n with Dependencies = deps } else n)
    let corrupted =
        [ replace aliases[0] []
          replace aliases[0] [ aliases[0].Id ]
          replace aliases[0] aliases[1].Dependencies
          replace splices[0] [ -1; batch.Length ]
          List.rev batch ]
    if not (ProofObligations.validBatch batch) || List.exists ProofObligations.validBatch corrupted then
        bridgeFail "accepted a missing, cyclic, stale or cross-site proof"
    let rendered = LeanLayer.replayFile batch
    if not (rendered.Contains "alias_after_copy") || not (rendered.Contains "accepted_splice") then
        bridgeFail "the generated file dropped a dependency"
    let actual =
        batch |> List.choose (fun n ->
            match n.Claim with
            | ProofObligations.StabilityCheck s -> Some (LeanLayer.storageTerm s, "true")
            | _ -> None)
    let row id refs calls : ProofObligations.Row =
        { Key = id; Refs = refs; Calls = calls; Carries = true; Callable = false; Direct = false }
    let a = row 1 [] []
    let b = row 2 [1] []
    let c = row 3 [2] []
    let d = row 4 [3] [5]
    let cb = { row 5 [] [6] with Callable = true }
    let write = { row 6 [] [] with Direct = true }
    let probe rows assigned foreign =
        LeanLayer.storageTerm { Graph = { Rows = rows; Assigned = assigned; Foreign = foreign; Aliases = [] }; Seeds = [1;2] }
    let links : ProofObligations.Stability =
        { Graph = { Rows = [a;b;c]; Assigned = []; Foreign = []; Aliases = [(1,2)] }; Seeds = [1;2] }
    [ { Name = "storageReplays"; Link = "transpose-normal-form"; Observed = Compiler; LeanType = "Bool"
        Rows = actual }
      { Name = "storageRefusals"; Link = "transpose-normal-form"; Observed = Pinned; LeanType = "Bool"
        Rows =
          [ LeanLayer.aliasTerm links 1 2, "true"
            LeanLayer.aliasTerm links 2 1, "false"
            LeanLayer.aliasTerm { links with Seeds = [1] } 1 2, "false"
            LeanLayer.aliasTerm { links with Graph = { links.Graph with Aliases = [] } } 1 2, "false"
            probe [a;b;c;write] [] [], "true"
            probe [a;b;c] [3] [], "false"
            probe [a;b;c] [] [3], "false"
            probe [a;b;c;d;cb;write] [] [], "false"
            probe [a;b;c;{ cb with Refs = [3] };write] [] [], "false"
            probe [a;b;{ d with Refs = [1]; Direct = true }] [] [], "false" ] } ]

let private pairLayout (b: TypedBinding) : string =
    match shape b with
    | "upper" -> "StructuralIdentity.pair_layout.SymmetricPair"
    | "dense" -> "StructuralIdentity.pair_layout.DensePair"
    | other -> bridgeFail $"`{b.Name}`: an unexpected layout ({other})"

let private pairLayouts () : Group =
    let root i = $"some (root.VariableRoot {i})"
    let extension (ops: string) = $"RelativeAction.identity_extension 2 (root.VariableRoot 0) {ops}"
    let cases (source: string) (rows: (string * string * string) list) =
        let bs = bindings source
        [ for (name, l, r) in rows ->
            $"StructuralCalls.call_layout true ({l}) ({r})", pairLayout (binding bs name) ]
    let matrix = corpusFile "index-types" "563" + "\nlet Twice = f(Q, transpose(transpose(Q, [0, 1]), [0, 1]))\n"
    // The cancelled pair of transposes also copies nothing.
    let elided = decisionsOf (fun () -> oneModule matrix) |> List.exists (fun d -> d.Evidence |> List.exists (fun e -> e.Contains "2 copies -> 0"))
    if not elided then bridgeFail "the two transposes of `Twice` were not both elided"
    { Name = "pairLayouts"; Link = "structural-identity"; Observed = Compiler; LeanType = "StructuralIdentity.pair_layout"
      Rows =
        cases (corpusFile "symmetry" "161")
            [ "PAA", root 0, root 0
              "PAB", root 0, root 1
              "PAC", root 0, "some (strip (identity.Alias (identity.Base (root.VariableRoot 0)) 2))"
              "PED", root 3, root 4 ]
        @ cases matrix
            [ "PQQ", root 0, root 0
              "PQT", root 0, extension "[op.Swap 0 1]"
              "Twice", root 0, extension "[op.Swap 0 1, op.Swap 0 1]" ] }

/// The same decision against the key of a view: root, version, permutation and
/// action. Equal views share; a residual action or a new version does not.
let private viewLayouts () : Group =
    let onRoot (spelling: string) (version: int) (ops: string) = $"StructuralAB.input.Input ({spelling}) {version} [{ops}]"
    let q = onRoot "identity.Base (root.VariableRoot 0)"
    let viaAlias = onRoot "identity.Alias (identity.Base (root.VariableRoot 0)) 1" 0
    let t, n = "op.Swap 0 1", "op.Neg"
    let cases (source: string) (rows: (string * string * string) list) =
        let bs = bindings source
        [ for (name, l, r) in rows ->
            $"StructuralAB.layoutA 2 true ({l}) ({r})", pairLayout (binding bs name) ]
    let views =
        corpusFile "index-types" "563"
        + "\nlet V1 = f(transpose(Q, [0, 1]), transpose(Q, [0, 1]))"
        + "\nlet V2 = f(Q, -(-Q))\nlet V3 = f(Q, -Q)\nlet V4 = f(-Q, -Q)"
        + "\nlet V5 = f(transpose(-Q, [0, 1]), -transpose(Q, [0, 1]))"
        + "\nlet V6 = f(-transpose(Q, [0, 1]), transpose(Q, [0, 1]))\n"
    { Name = "viewLayouts"; Link = "structural-identity"; Observed = Compiler; LeanType = "StructuralIdentity.pair_layout"
      Rows =
        cases views
            [ "PQQ", q 0 "", q 0 ""
              "PQT", q 0 "", q 0 t
              "V1", q 0 t, q 0 t
              "V2", q 0 "", q 0 $"{n}, {n}"
              "V3", q 0 "", q 0 n
              "V4", q 0 n, q 0 n
              "V5", q 0 $"{n}, {t}", q 0 $"{t}, {n}"
              "V6", q 0 $"{t}, {n}", q 0 t ]
        // A written root: each read is a version of its own.
        @ cases (corpusFile "structural-identity" "006")
            [ "P1", q 0 "", q 1 $"{t}, {t}"
              "P2", q 2 "", q 3 $"{t}, {t}" ]
        // A named view is its chain (`let C = transpose(Q, [0, 1])`, `let N = -Q`).
        @ cases (corpusFile "structural-identity" "017")
            [ "P1", q 0 t, q 0 t
              "P5", q 0 t, q 0 "" ]
        @ cases (corpusFile "structural-identity" "018")
            [ "P2", q 0 "", q 0 $"{t}, {t}"
              "P9", q 0 $"{n}, {n}", q 0 ""
              "P8", q 0 n, q 0 n ]
        // The key strips an alias of the root, named view or not.
        @ cases (corpusFile "structural-identity" "021")
            [ "before", q 0 n, viaAlias n
              "after", q 0 n, viaAlias n
              "named", q 0 n, viaAlias n ] }

// ---- The sharing partition of a call, as `blade plan` records it -----------

/// The partition of the one shared call in `source`: `[0, 0, 1]`.
let private partitionOf (source: string) : string =
    let recorded =
        [ for d in decisionsOf (fun () -> bindings source) do
            if d.Rule = Blade.TypeCheckSupport.sharingRule && d.Outcome = Blade.Effects.Applied then
                for e in d.Evidence do
                    let m = Regex.Match(e, @"^partition \[([0-9,]+)\] of ")
                    if m.Success then yield "[" + m.Groups[1].Value.Replace(",", ", ") + "]" ]
    match recorded with
    | [ one ] -> one
    | many -> bridgeFail $"expected one recorded partition, got {many.Length}\n{source}"

let private threeOperands () : Group =
    let prelude =
        "type I = Idx<2>\nlet A: Array<Float64 like I> = [1.0, 2.0]\nlet B: Array<Float64 like I> = [3.0, 5.0]\n"
        + "function t(x: T^1, y: T^1, z: T^1) where comm(x, y, z) =\n"
        + "    method_for(x, y, z) <@> lambda(a, b, c) where comm(a, b, c) -> a * b * c |> compute\n"
    { Name = "threeOperands"; Link = "sharing-partition"; Observed = Compiler; LeanType = "List ℕ"
      Rows =
        [ for args in [ [ 0; 0; 0 ]; [ 0; 0; 1 ]; [ 0; 1; 0 ]; [ 0; 1; 1 ] ] ->
            let names = args |> List.map (fun i -> if i = 0 then "A" else "B") |> String.concat ", "
            let roots = args |> List.map (fun i -> $"some (root.VariableRoot {i})") |> leanList
            $"StructuralCalls.partition {roots}", partitionOf $"{prelude}let R = t({names})\n" ] }

// ---- The two-triangle decisions against the scalar detector -----------------

/// The compiler's own decision (rule relative-action v1) on the pinned kernels
/// over one stable array and its negation: wherever it stores a triangle, the
/// detector for a negated second operand chooses the same one. It may decline
/// more than the detector. A kernel the detector finds commutative carries the
/// `comm` clause the rule requires; the others are written without it, since a
/// false claim is refused before any deduction.
let private relativeDecisions () : Group =
    { Name = "relativeDecisions"; Link = "relative-action"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for (source, plain, _) in kernelCases ->
            let clause = if plain = "Upper" then " where comm(a, b)" else ""
            let bs =
                bindings
                    ("type I = Idx<3>\nlet w: Array<Int64 like I> = [1, -2, 3]\n"
                     + $"let r = method_for(w, -w) <@> lambda(a, b){clause} -> {source} |> compute\n")
            let inferred = shape (binding bs "r")
            // Not vacuous: the product and the sum of squares pack, and the
            // sum stores the strict triangle.
            let wanted =
                match source with
                | "a * b" | "a * a + b * b" -> Some "upper"
                | "a + b" -> Some "strict"
                | _ -> None
            match wanted with
            | Some w when w <> inferred -> bridgeFail $"`{source}` over an array and its negation is stored {inferred}, not {w}"
            | _ -> ()
            let agrees (layout: string) = leanBool (inferred = "dense" || inferred = layout)
            let upper, strict, dense = agrees "upper", agrees "strict", agrees "dense"
            $"(match KernelMirror.detect true {kernelTree source} with | .Upper => {upper} | .StrictUpper => {strict} | .KeepDense => {dense})",
            "true" ] }

/// The private mirror (rule private-mirror v1): row kernels under a declared
/// dense layout, over one stable matrix twice and beside its negation. Each has
/// a scalar analog (`prodsum(u, v)` as `u * v`: the same exchange and sign
/// structure), and wherever the compiler lowers the private twin the detector
/// chooses the inclusive triangle for that analog.
let private mirrorDecisions () : Group =
    let cases =
        [ "prodsum(a, b)", "a * b"
          "prodsum(a, a) + prodsum(b, b)", "a * a + b * b"
          "prodsum(a, b) + prodsum(a, b)", "a * b + a * b" ]
    let prelude =
        "type I = Idx<3>\ntype J = Idx<128>\n"
        + "let Q: Array<Int64 like I, J> = method_for(range<I>, range<J>) <@> lambda(i, j) -> Int64(i) + 1 + Int64(j % 2) |> compute\n"
    { Name = "mirrorDecisions"; Link = "private-mirror"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for (kernel, analog) in cases do
            for (second, negated) in [ "Q", false; "-Q", true ] do
                let m = oneModule $"{prelude}let G: Array<Int64 like I, I> = method_for(Q, {second}) <@> lambda(a, b) where comm(a, b) -> {kernel} |> compute\n"
                let g =
                    match m.Bindings |> List.tryFind (fun b -> b.Name = "G") with
                    | Some g -> g
                    | None -> bridgeFail "no binding `G`"
                let stored = Blade.IRPrint.ppIRType g.Type
                if stored <> "Array<Int64 like I, I>" then bridgeFail $"the declared dense type of `{kernel}` became {stored}"
                let mirrored = g.Value |> existsIRExpr (function Blade.OptimizePrivateMirror.PrivateTwin _ -> true | _ -> false)
                if kernel = "prodsum(a, b)" && not mirrored then bridgeFail $"the private mirror was not selected for `{kernel}` over (Q, {second})"
                yield $"(match KernelMirror.detect {leanBool negated} {kernelTree analog} with | .Upper => true | _ => {leanBool (not mirrored)})", "true" ] }

// ---- The borrow walk (Lowering.judgeBorrowsTables) ---------------------------

/// The transfers of the walk for one borrower that reads one root: bind, write
/// and join, from each of the three states. A write to the unknown root is a
/// write to every root.
let private borrowTransitions () : Group =
    let borrower = 0
    let unknown = Blade.Lowering.borrowUnknownRoot
    let span = Blade.Ast.noSpan
    let site : Blade.Lowering.BorrowSite = { Span = span; Store = fun _ -> None }
    let status (n: int) = [| "status.Off"; "status.Clean"; "status.Dirty" |][n]
    let empty : Blade.Lowering.BorrowState = { AllLive = false; Live = Set.empty; Dirty = Map.empty }
    let cases (root: IRId) =
        let dictionary (pairs: (IRId * 'v) list) = System.Collections.Generic.Dictionary<IRId, 'v>(dict pairs)
        let ctx : Blade.Lowering.BorrowCtx =
            { Wj = Unchecked.defaultof<Blade.Lowering.WriteJudgment> // read by none of the four functions used here
              Borrowers = Set.singleton borrower
              Deferred = Set.singleton borrower
              Funcs = Map.empty
              Reads = dictionary [ (borrower, Set.singleton root) ]
              ReadersOf = dictionary [ (root, ResizeArray [ borrower ]) ]
              ReadsAnything = System.Collections.Generic.HashSet<IRId>(if root = unknown then [ borrower ] else [])
              Mentions = dictionary []
              ExtWrites = dictionary []
              StorageCache = System.Collections.Generic.Dictionary<IRId * IRId, Set<IRId>>()
              Hits = ResizeArray()
              HitKeys = System.Collections.Generic.HashSet<IRId * Blade.Ast.Span>()
              ReadsOfExpr = ref (fun _ _ -> Set.empty)
              Splices = { Producers = System.Collections.Generic.Dictionary(); ZipMembers = System.Collections.Generic.Dictionary(); NamedZips = System.Collections.Generic.HashSet(); Copies = System.Collections.Generic.Dictionary() }
              Origins = Map.empty }
        let write s r = Blade.Lowering.borrowWrite ctx s (Set.singleton r) site "probe"
        let bind s = Blade.Lowering.borrowBind s borrower
        let states = [ empty; bind empty; write (bind empty) root ]
        // Dirty is what a use reports, not what the state's table says.
        let observe (s: Blade.Lowering.BorrowState) =
            ctx.Hits.Clear()
            ctx.HitKeys.Clear()
            Blade.Lowering.borrowUse ctx s (Set.singleton borrower) span
            let hit, live = ctx.Hits.Count > 0, s.Live.Contains borrower
            if hit && not live then bridgeFail "a dirty borrower that is not live"
            status (if hit then 2 elif live then 1 else 0)
        let footprint = if root = unknown then "footprint.AllRoots" else $"(footprint.Roots [{root}])"
        [ for (i, s) in List.indexed states do
            let d = $"(fun _ : ℕ => {status i})"
            yield $"BorrowExecution.update {d} 0 status.Clean 0", observe (bind s)
            for r in [ 0; 1; unknown ] do
                let target = if r = unknown then "none" else $"(some {r})"
                yield $"BorrowExecution.mark (fun _ => {footprint}) {d} {target} 0", observe (write s r)
            for (j, t) in List.indexed states do
                yield $"BorrowExecution.join_one {status i} {status j}", observe (Blade.Lowering.borrowJoin s t) ]
    { Name = "borrowTransitions"; Link = "deferred-borrow"; Observed = Compiler; LeanType = "BorrowExecution.status"
      Rows = List.collect cases [ 0; 1; unknown ] }

/// Corpus programs against hand-written traces of what they bind, use and write.
let private borrowCorpus () : Group =
    let w, read, g = "code.Write false 0 5", "code.Use 0 ()", "code.Bind 0"
    let traces =
        [ "001", [ w; g; read; read ]
          "002", [ g; read; read; w; read ] // (the last use is the implicit print)
          "003", [ g; read; w; read ]
          "004", [ g; "code.Snapshot 0"; w; "code.Saved 0 ()" ]
          "006", [ g; read; w; read ] // (a view of root 0)
          "007", [ g; read; w; read ] // (an alias of borrower 0)
          "016", [ g; read; $"code.Branch false ({w}) code.Skip"; read ]
          "017", [ g; read; $"code.Branch true code.Skip ({w})"; read ]
          "047", [ g; read; w ] // (folded only, so it does not print)
          "050", [ g; "code.Bind 1"; "code.Snapshot 1"; w; read ]
          "052", [ g; "code.Bind 1"; "code.Snapshot 1"; w; "code.Saved 1 ()" ] ]
    let chain (events: string list) = List.foldBack (fun e rest -> $"code.Seq ({e}) ({rest})") events "code.Skip"
    { Name = "borrowCorpus"; Link = "deferred-borrow"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for (id, events) in traces ->
            let refused =
                match fst (Blade.Lowering.lowerDiag None (corpusFile "deferred-borrow" id)) with
                | Ok _ -> false
                | Error ds when ds |> List.exists (fun d -> d.Code = "BL4005") -> true
                | Error ds ->
                    let codes = ds |> List.map _.Code |> String.concat ", "
                    bridgeFail $"tests/corpus/deferred-borrow/{id} is refused with {codes}, not BL4005"
            $"(BorrowExecution.check BorrowExecution.demo_reads ({chain events} : BorrowExecution.code ℕ Unit) BorrowExecution.empty).isSome",
            leanBool (not refused) ] }

/// A lowered module whose bindings the next two groups rearrange. It stays in
/// the model's fragment: rank-one maps, their aliases, detached copies, scalar
/// reads and writes; no named fold, view, provider or mutating kernel.
let private borrowSample () : IRModule =
    oneModule
        ("let mut x: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]\n"
         + "let mut y: Array<Float64 like Idx<3>> = [4.0, 5.0, 6.0]\n"
         + "let g = method_for(x) <@> lambda(v) -> v * 2.0\n"
         + "let h = method_for(g) <@> lambda(v) -> v + y(0)\n"
         + "let a = h\nlet z = a |> compute\nlet t = z(0)\n")

let private named (m: IRModule) (name: string) : IRBinding =
    match m.Bindings |> List.tryFind (fun b -> b.Name = name) with
    | Some b -> b
    | None -> bridgeFail $"no binding `{name}` in the sample"

let private varOf (b: IRBinding) = IRVar (b.Id, b.Type)
let private firstCell (b: IRBinding) = IRIndex (varOf b, [ IRLit (IRLitInt 0L) ], None)
let private assignTo (b: IRBinding) = IRAssign (firstCell b, IRLit (IRLitFloat 5.0))
let private statement (like: IRBinding) (id: IRId) (e: IRExpr) : IRBinding =
    { like with Id = id; Name = $"probe{id}"; Value = e; Type = typeOf e }

/// The walk over one module, nothing refused: what prints, the facts it
/// publishes, and whether it accepts.
let private walkBorrows (m: IRModule) : Set<IRId> * Blade.OptimizePlans.BorrowJudgmentFacts * bool =
    let setup = Blade.Lowering.writeRulesSetup (IRBuilder()) ignore [ m ]
    Blade.Lowering.wjRunFixpoint setup.Judgment setup.Sites
    let ctx : Blade.Lowering.IfRuleCtx =
        { Funcs = setup.Funcs; Lets = setup.Lets; Deferred = setup.Deferred; View = setup.View; BindingById = setup.BindingById
          AliasClasses = Blade.IRLift.deferredAliasClasses m.Bindings (Blade.IRLift.computeDeferredIds m.Bindings) }
    let printing = Blade.Lowering.borrowPrintingClasses ctx m.Bindings
    let splices : Blade.Lowering.SpliceTable = { Producers = System.Collections.Generic.Dictionary(); ZipMembers = System.Collections.Generic.Dictionary(); NamedZips = System.Collections.Generic.HashSet(); Copies = System.Collections.Generic.Dictionary() }
    let bodies = setup.Sites |> List.choose (fun (span, owner, _) -> owner |> Option.map (fun f -> f, span))
    let hits = Blade.Lowering.judgeBorrowsTables ignore splices (fun () -> printing) setup.Judgment [ m ] m.Functions bodies setup.Deferred
    match (Blade.OptimizePlans.plans ()).BorrowFacts with
    | Some facts when facts.Judged && facts.UnprovedDetached.IsEmpty -> printing, facts, hits.IsEmpty
    | _ -> bridgeFail "the module is outside the fragment the walk judges"

let private numbers (ids: IRId seq) = leanList (ids |> Seq.map string)

/// A module as the model reads it: references and direct writes, no summaries.
let private projectModule (m: IRModule) : string =
    let variable (e: IRExpr) = match e with IRVar (id, _) -> id | _ -> bridgeFail "an operand that is no name"
    let form (b: IRBinding) =
        match b.Value with
        | IRArrayLit (xs, _) when xs |> List.forall (function IRLit _ -> true | _ -> false) -> "form.Stored"
        | IRApplyCombinator info -> $"form.ApplyMap {numbers (List.map variable info.Arrays)} {variable info.Kernel}"
        | IRVar (x, _) -> $"form.AliasOf {x}"
        | IRCompute (IRVar (x, _)) -> $"form.Compute {x}"
        | IRIndex (IRVar (x, _), [ IRLit _ ], _) -> $"form.Index {x}"
        | IRAssign (IRIndex (IRVar (x, _), [ IRLit _ ], _), IRLit _) -> $"form.Assign {x}"
        | _ -> bridgeFail $"the binding `{b.Name}` is outside the model's fragment"
    leanList
        [ for f in m.Functions do
            let refs = Set.union (collectVarRefsIR f.Body) (f.Captures |> List.map _.Id |> Set.ofList)
            yield $"({f.Id}, form.Callable {numbers refs})"
          for b in m.Bindings do yield $"({b.Id}, {form b})" ]

/// The kind of use, the captured root, the target of the write and its place
/// vary. The write is put into the lowered module, so the walk also judges
/// modules that lowering would refuse.
let private irModules () : Group =
    let sample = borrowSample ()
    let find = named sample
    let x, y, g, h, a = find "x", find "y", find "g", find "h", find "a"
    let ids = [ x.Id; y.Id; g.Id; h.Id; a.Id ]
    let at = statement (find "t")
    { Name = "irModules"; Link = "deferred-borrow"; Observed = Compiler
      LeanType = "Bool × List Bool × List (List Bool) × List Bool × Bool"
      Rows =
        [ for operand in [ g; h; a ] do
            for consume in [ firstCell operand; IRCompute (varOf operand) ] do
                for target in [ x; y ] do
                    for pos in [ 2; 3; 5; 6 ] do
                        let bs = [ x; y; g; h; a; at 101 consume ] |> List.insertAt pos (at 102 (assignTo target))
                        let m = { sample with Bindings = bs }
                        let printing, facts, accepted = walkBorrows m
                        let mask (s: Set<IRId>) = leanList (ids |> List.map (fun i -> leanBool (s.Contains i)))
                        let mentions = ids |> List.map (fun i -> facts.Mentions |> Map.tryFind i |> Option.defaultValue Set.empty |> mask)
                        yield
                            $"(let p : BorrowIR.program := {projectModule m}; let keys := {numbers ids}; let mask := fun xs => keys.map (fun k => BorrowIR.member k xs); (BorrowIR.complete p, keys.map (BorrowIR.deferred p), keys.map (fun i => mask (BorrowIR.mentions p i)), mask (BorrowIR.prints p), BorrowIR.accepts p))",
                            $"(true, {mask facts.Borrowers}, {leanList mentions}, {mask printing}, {leanBool accepted})" ] }

/// A loop body with a local map, a use and a write in each order, over the
/// outer map or the local one, with and without a use after the loop. The body
/// is walked twice, and a local binding does not outlive a pass.
let private rangeWalks () : Group =
    let sample = borrowSample ()
    let find = named sample
    let x, y, g = find "x", find "y", find "g"
    let at = statement (find "t")
    let local = { g with Id = 300; Name = "local" }
    let trace (commands: (IRId * IRExpr) list) =
        List.foldBack (fun (id, e) rest ->
            let command =
                match e with
                | IRApplyCombinator _ when id = local.Id -> $"code.Bind {id}"
                | IRCompute (IRVar (b, _)) -> $"code.Use {b} ()"
                | IRAssign (IRIndex (IRVar (b, _), _, _), _) -> $"code.Write false {b} 1"
                | _ -> bridgeFail "a loop command outside the model's fragment"
            $"code.Seq ({command}) ({rest})") commands "code.Skip"
    { Name = "rangeWalks"; Link = "deferred-borrow"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for used in [ g; local ] do
            for target in [ x; y ] do
                for pos in 0 .. 2 do
                    for tail in [ false; true ] do
                        let commands =
                            [ local.Id, local.Value; 301, IRCompute (varOf used) ]
                            |> List.insertAt pos (302, assignTo target)
                        let body = List.foldBack (fun (id, e) rest -> IRLet (id, e, rest)) commands (IRLit IRLitUnit)
                        let loop = IRForRange (303, IRLit (IRLitInt 0L), IRLit (IRLitInt 4L), body)
                        let after = if tail then [ at 305 (IRCompute (varOf g)) ] else []
                        let printing, facts, accepted = walkBorrows { sample with Bindings = [ x; y; g; at 304 loop ] @ after }
                        if not printing.IsEmpty || facts.Borrowers <> set [ g.Id; local.Id ] then
                            bridgeFail "a loop module prints, or has other borrowers than the outer and the local map"
                        let afterTrace = if tail then $"code.Use {g.Id} ()" else "code.Skip"
                        yield
                            $"(let p : BorrowExecution.code ℕ Unit := {trace commands}; let d := BorrowExecution.update BorrowExecution.empty {g.Id} status.Clean; let r := fun _ : ℕ => footprint.Roots [{x.Id}]; match BorrowScope.decide_range r [{g.Id}, {local.Id}] p d with | none => false | some e => (BorrowExecution.check r ({afterTrace} : BorrowExecution.code ℕ Unit) e).isSome)",
                            leanBool accepted ] }

// ---- The identity of a name (TypeCheckSupport.loopOperandIdentity) -----------

/// Every guard on or off: stale and foreign entries, both tables, a sharing
/// instance's parameter, a dense ascription's fresh identity. No structural view
/// is registered: that branch is not in the model (viewLayouts compares it).
let private operandGuards () : Group =
    let ty = (named (borrowSample ()) "x").Type
    let opt present (term: string) = if present then $"(some ({term}))" else "none"
    { Name = "operandGuards"; Link = "name-identity"; Observed = Compiler; LeanType = "identity"
      Rows =
        [ for (deferred, stored) in [ false, false; true, false; false, true; true, true ] do
            for shadowed in [ false; true ] do
                for inBody in [ false; true ] do
                    for foreign in [ false; true ] do
                        for dotted in [ false; true ] do
                            for mode in [ "plain"; "shared"; "staleShared"; "dense" ] do
                                let rootBinder = if shadowed then 77 else 11
                                let binder = if mode = "staleShared" then 78 else 12
                                let spelling = if dotted then "M.z" else "z"
                                let env =
                                    { Blade.TypeEnv.emptyEnv () with InCallableBody = inBody; DenseAscription = (mode = "dense"); ModuleQualifier = Some "M" }
                                    |> Blade.TypeEnv.bindVarSimple "x" rootBinder ty
                                    |> Blade.TypeEnv.bindVarSimple "y" 13 ty
                                    |> Blade.TypeEnv.bindVarSimple spelling binder ty
                                if deferred then env.Shared.DeferredAliasRoots[12] <- ("x", 11, Some (if foreign then "N" else "M"))
                                if stored then env.Shared.StoredAliasRoots[12] <- ("y", 13, Some "M")
                                if mode <> "plain" then env.Shared.SharingParamIdentities[12] <- AIDParameter ("slot", 0)
                                let answer =
                                    match Blade.TypeCheckSupport.loopOperandIdentity env spelling 12 with
                                    | AIDVariable n when n = spelling -> "identity.Base (root.VariableRoot 2)"
                                    | AIDAlias (AIDVariable "x", n) when n = spelling -> "identity.Alias (identity.Base (root.VariableRoot 0)) 2"
                                    | AIDAlias (AIDVariable "y", n) when n = spelling -> "identity.Alias (identity.Base (root.VariableRoot 1)) 2"
                                    | AIDAlias (AIDLiteral _, n) when n = spelling -> "identity.Alias (identity.Base (root.LiteralRoot 9)) 2"
                                    | AIDParameter ("slot", 0) -> "identity.Base (root.ParameterRoot 3 0)"
                                    | other -> bridgeFail $"an identity the model has no name for: {identityText other}"
                                let fresh = opt (mode = "dense") "9"
                                let shared = opt (mode <> "plain") "identity.Base (root.ParameterRoot 3 0)"
                                let deferredEntry = opt deferred $"RelativeAction.entry.Entry 0 11 {(if foreign then 1 else 0)}"
                                let storedEntry = opt stored "RelativeAction.entry.Entry 1 13 0"
                                yield
                                    $"RelativeAction.operand_id (RelativeAction.site.Site (fun n => match n with | 0 => some {rootBinder} | 1 => some 13 | _ => some {binder}) 0 {leanBool inBody} {leanBool dotted} {fresh} {shared} {deferredEntry} {storedEntry}) 2 12",
                                    answer ] }

// ---- The never-written proof (TypeCheck.storedAliasWriteProof) ----------------

/// One module without imports: names in a chain of copies, one of them written
/// or none. References and direct writes are read off the syntax tree, before
/// the closures the proof takes.
let private storedAliases () : Group =
    let judge (source: string) (root: string) (imported: bool) : string * string =
        let m =
            match Blade.Parser.parseProgram source with
            | Ok p ->
                (match p.Modules with
                 | [ m ] -> m
                 | ms -> bridgeFail $"expected one module, got {ms.Length}")
            | Error e -> bridgeFail $"line {e.Line}: {e.Message}"
        let seeds = [ root; "b" ]
        // (what another module's names are is asked only of a module that imports)
        let noModule _ _ : bool = bridgeFail "the proof asked about another module"
        let proof = Blade.TypeCheck.storedAliasWriteProof m [ m ] noModule noModule (if imported then Some "imported" else None)
        let rows =
            [ for d in m.Decls do
                match d.Value with
                | DeclLet { Pattern = { Kind = PatVar name }; Value = value } ->
                    let writes =
                        match value.Kind with
                        | ExprAssign _ -> true
                        | ExprVar _ | ExprArrayLit _ -> false
                        | _ -> bridgeFail $"`{name}`: a value outside the group's fragment"
                    yield name, Blade.TypeCheckSupport.collectFreeVars Set.empty value, writes
                | _ -> bridgeFail "a declaration that is no `let` of one name" ]
        let idOf name = rows |> List.findIndex (fun (n, _, _) -> n = name)
        let dependencies =
            rows |> List.mapi (fun i (_, free, _) -> $"| {i} => {numbers (free |> Set.toList |> List.map idOf)}") |> String.concat " "
        let hazards = rows |> List.indexed |> List.choose (fun (i, (_, _, writes)) -> if writes then Some i else None)
        $"StoredAlias.accepts_alias {numbers [ 0 .. rows.Length - 1 ]} (fun i => match i with {dependencies} | _ => []) (fun i => BorrowIR.member i {numbers hazards}) {idOf root} false {numbers (List.map idOf seeds)} {leanBool imported}",
        leanBool (Result.isOk (proof root false seeds))
    { Name = "storedAliases"; Link = "stored-alias"; Observed = Compiler; LeanType = "Bool"
      Rows =
        [ for root in [ "a"; "other" ] do
            for source in [ "a"; "b"; "other" ] do
                for target in [ Some "a"; Some "b"; Some "c"; Some "other"; None ] do
                    for imported in [ true; false ] do
                        let write = match target with Some t -> $"\n{t}(0) = 5.0" | None -> ""
                        yield judge $"let a = [1.0, 2.0]\nlet other = [3.0, 4.0]\nlet b = {root}\nlet c = {source}{write}" root imported ] }

/// The classes of the same operands as a call's arguments.
let private callClasses () : Group =
    let header =
        retypedHeader
        + "function four(w: T^1, x: T^1, y: T^1, z: T^1) where comm(w,x,y,z) =\n"
        + "    method_for(w,x,y,z) <@> lambda(a,b,c,d) where comm(a,b,c,d) -> a*b*c*d |> compute\n"
    { Name = "callClasses"; Link = "sharing-partition"; Observed = Compiler; LeanType = "List ℕ"
      Rows = [ for pattern in fourPatterns -> fourLabels pattern, partitionOf $"{header}let p = four({fourArguments pattern})\n" ] }

/// Every group, each built on its own: one that cannot be built is a failure
/// of that group and does not hide the others.
let private groupBuilders : (string * (unit -> Group list)) list =
    let one (name: string) (build: unit -> Group) = name, (fun () -> [ build () ])
    [ one "identities" identities
      one "normalForms" normalForms
      "transposeReplays, transposeRefusals", transposeReplays
      "storageReplays, storageRefusals", storageReplays
      one "relativeActions" relativeActions
      one "signRoutes" signRoutes
      one "storageClasses" storageClasses
      one "gramClasses" gramClasses
      one "wreathActions" wreathActions
      one "kernelPins" kernelPins
      one "relativeDecisions" relativeDecisions
      one "mirrorDecisions" mirrorDecisions
      one "compilerCharacters" compilerCharacters
      "indexedWords, packedReads, wrappedReads", actionOracles
      one "pairLayouts" pairLayouts
      one "viewLayouts" viewLayouts
      one "threeOperands" threeOperands
      one "operandGuards" operandGuards
      one "storedAliases" storedAliases
      one "borrowTransitions" borrowTransitions
      one "borrowCorpus" borrowCorpus
      one "irModules" irModules
      one "rangeWalks" rangeWalks
      "floatLaw, localDivisor, repeatedLiteral, floatLayout", floatGroups
      "aliasCall, aliasMixed, aliasGuard", aliasGroups
      "erasedView, erasedBoundary, provenance", erasedGroups
      one "loopClasses" loopClasses
      one "callClasses" callClasses ]

// ============================================================================
// Proof Bridge: the Lean file and its check
// ============================================================================

type private Checker =
    { Header: string
      RunFile: string -> Result<int * string * string, string> }

// Only these groups use declarations in the replay project. Keep the
// remaining groups and the library audit visible in the skipped count.
let private replayGroups =
    set [ "normalForms"; "relativeActions"; "signRoutes"; "compilerCharacters"
          "transposeReplays"; "transposeRefusals"; "storageReplays"; "storageRefusals" ]

let private replayHeader =
    String.concat "\n"
        [ "import BladeProofs.TransposeReplay"
          "open Blade"
          "open Blade.StructuralCalls (op axes perm normal same_perm)"
          "" ]

let private leanHeader : string =
    String.concat "\n"
        [ "-- Written by `blade test proof-bridge`. Each example compares decisions the compiler made"
          "-- with the Lean models of those decisions."
          "import BladeProofs.StructuralCalls"
          "import BladeProofs.RelativeAction"
          "import BladeProofs.SharedTransform"
          "import BladeProofs.TransposeReplay"
          "import BladeProofs.KernelMirror"
          "import BladeProofs.WrapMirror"
          "import BladeProofs.IndexedAction"
          "import BladeProofs.OrbitEmission"
          "import BladeProofs.StructuralAB"
          "import BladeProofs.ViewAlias"
          "import BladeProofs.ErasedViews"
          "import BladeProofs.TypedProvenance"
          "import BladeProofs.FloatDecision"
          "import BladeProofs.LiteralDivisor"
          "import BladeProofs.LiteralUses"
          "import BladeProofs.BorrowScope"
          "import BladeProofs.BorrowIR"
          "import BladeProofs.StoredAlias"
          ""
          "open Blade"
          "open Blade.StructuralCalls (op root identity strip axes perm normal same_perm)"
          "open Blade.FloatDecision (tree)"
          "open Blade.LiteralDivisor (rhs)"
          "open Blade.BorrowExecution (code status footprint)"
          "open Blade.BorrowIR (form)"
          ""
          "-- Names for the inputs of the models, and for calls of them with those inputs. No model."
          "namespace BridgeDefs"
          ""
          "def base (word : List op) : StructuralAB.input :="
          "  StructuralAB.input.Input (identity.Base (root.VariableRoot 0)) 0 word"
          ""
          "def compareViews (expected word : List op) (links : List ViewAlias.link) (suffix : List op) : Bool :="
          "  match ViewAlias.resolve (base word) links with"
          "  | some y => StructuralAB.same 2 (base expected) (ViewAlias.extend y suffix)"
          "  | none => false"
          ""
          "def shares (word : List op) (links : List ViewAlias.link) (suffix : List op) : Bool :="
          "  compareViews word word links suffix"
          ""
          "def pair (start suffix : List ErasedViews.stage) : Bool :="
          "  let p := TypedProvenance.checked (some (base [])) start"
          "  TypedProvenance.shares 1 (TypedProvenance.checked p suffix)"
          "    (TypedProvenance.checked p (ErasedViews.stage.Pass :: suffix))"
          ""
          "def plain : TypedProvenance.pack := .Leaf (some (base [])) []"
          "def retyped : TypedProvenance.pack := .Leaf (some (base [])) [ErasedViews.stage.Boundary]"
          ""
          "def fourLabels (a b c d : TypedProvenance.pack) : List ℕ :="
          "  StructuralAB.labels 1 (TypedProvenance.splice (.Join (.Join a b) (.Join c d)) [])"
          ""
          "def reuse (bs : List LiteralUses.binding) (n : ℕ) : tree :="
          "  let d := rhs.Local n"
          "  LiteralUses.project Nat.add (LiteralUses.collect LiteralDivisor.empty bs)"
          "    (.Divide (.Binary tree.Times (.Fixed (tree.Plus tree.A tree.B)) (.Read d)) d)"
          ""
          "end BridgeDefs"
          "" ]

/// Rows of one example. When an example fails, its rows are checked again one by
/// one, so that the report names the row and what the model says.
let private rowsPerExample = 16
/// How many rows are checked one by one: a broken file has thousands.
let private rowsTried = 640

/// What a group's last command prints: Lean reached the end of the group.
let private groupMark (g: Group) = $"checked {g.Name} {g.Rows.Length}"

/// The Lean text, and for each example its first line (1-based), its group
/// and the index of its first row.
let private renderLean (header: string) (groups: Group list) : string * (int * string * int) list =
    let lines = ResizeArray<string>(header.Split('\n'))
    let marks = ResizeArray<int * string * int>()
    for g in groups do
        for (i, batch) in g.Rows |> List.chunkBySize rowsPerExample |> List.indexed do
            marks.Add((lines.Count + 1, g.Name, i * rowsPerExample))
            lines.Add $"example : ({leanList (List.map fst batch)} : List ({g.LeanType})) ="
            lines.Add $"    {leanList (List.map snd batch)} := by decide +kernel"
        lines.Add $"#eval IO.println \"{groupMark g}\""
        lines.Add ""
    String.concat "\n" lines + "\n", List.ofSeq marks

/// The errors of a Lean run: (line, first line of the text).
let private errorsOf (output: string) : (int * string) list =
    [ for m in Regex.Matches(output, @"(?m)^[^\n]*?:(\d+):\d+: error(?:\([^)]*\))?: ?(.*)$") do
        yield int m.Groups[1].Value, m.Groups[2].Value.Trim() ]

/// The rows of `suspects` that Lean refuses on their own, with the model's answer.
let private failingRows (checker: Checker) (dir: string) (suspects: (Group * int) list) : Result<(string * string) list, string> =
    let lines = ResizeArray<string>(checker.Header.Split('\n'))
    let first = lines.Count + 1
    for (n, (g, i)) in List.indexed suspects do
        let term, value = g.Rows[i]
        lines.Add $"example : (({term}) : {g.LeanType}) = {value} := by decide +kernel"
        lines.Add $"#eval IO.println (\"model {n}: \" ++ (repr (({term}) : {g.LeanType})).pretty 1000000)"
    let file = Path.Combine(dir, "FailingRows.lean")
    File.WriteAllText(file, String.concat "\n" lines + "\n")
    checker.RunFile file
    |> Result.map (fun (_, out, _) ->
        let refused = errorsOf out |> List.map fst |> Set.ofList
        let answers =
            [ for m in Regex.Matches(out, @"(?m)^model (\d+): (.*)$") do yield int m.Groups[1].Value, m.Groups[2].Value.Trim() ]
            |> Map.ofList
        [ for (n, (g, i)) in List.indexed suspects do
            if refused.Contains(first + 2 * n) then
                let model = answers |> Map.tryFind n |> Option.defaultValue "nothing (Lean could not evaluate it)"
                let term, value = g.Rows[i]
                yield g.Name, $"row {i}: observed `{value}`, the model says `{model}`, for `{term}`" ])

/// Check the rows with Lean. `check` records one result.
let private checkWithLean (checker: Checker) (groups: Group list) (check: string -> bool -> string -> unit) : unit =
    let dir = Directory.CreateTempSubdirectory("blade_proof_bridge_").FullName
    let file = Path.Combine(dir, "CompilerObservations.lean")
    let text, marks = renderLean checker.Header groups
    File.WriteAllText(file, text)
    let nameOf (g: Group) =
        let what = match g.Observed with Compiler -> "compiler answers" | Pinned -> "pinned decisions" | Arithmetic -> "arithmetic values"
        let link = if g.Link = "" then "no link" else g.Link
        $"{g.Name}: the model gives the {g.Rows.Length} {what} ({link})"
    let mutable clean = true
    match checker.RunFile file with
    | Error why ->
        clean <- false
        check "Lean checks the rows" false why
    | Ok (code, out, err) ->
        let errors = errorsOf (out + "\n" + err)
        let exampleOf (line: int) = marks |> List.filter (fun (start, _, _) -> start <= line) |> List.tryLast
        let failedExamples = errors |> List.choose (fst >> exampleOf) |> List.distinct
        let unplaced = errors |> List.filter (fun (line, _) -> (exampleOf line).IsNone)
        let suspects =
            [ for g in groups do
                for (_, name, start) in failedExamples do
                    if name = g.Name then
                        for i in start .. min (g.Rows.Length - 1) (start + rowsPerExample - 1) do yield g, i ]
        let tried = List.truncate rowsTried suspects
        let found =
            if tried.IsEmpty then []
            else
                match failingRows checker dir tried with
                | Ok rows -> rows
                | Error _ -> []
        for g in groups do
            let failing = failedExamples |> List.filter (fun (_, name, _) -> name = g.Name)
            let reached = out.Split('\n') |> Array.exists (fun l -> l.TrimEnd().EndsWith(groupMark g, StringComparison.Ordinal))
            let detail =
                if not failing.IsEmpty then
                    match found |> List.filter (fun (name, _) -> name = g.Name) |> List.map snd with
                    | [] ->
                        let starts = failing |> List.map (fun (_, _, start) -> string start) |> String.concat ", "
                        let message = errors |> List.tryPick (fun (line, text) -> match exampleOf line with Some (_, name, _) when name = g.Name -> Some text | _ -> None)
                        $"the examples from rows {starts} fail, no single row was refused: {Option.toObj message}"
                    | rows -> String.concat " | " (List.truncate 3 rows) + $" ({rows.Length} such rows among the {tried.Length} checked one by one)"
                elif not reached then "Lean did not reach the end of the group"
                else ""
            check (nameOf g) (failing.IsEmpty && reached) detail
        let rowCount = groups |> List.sumBy (fun g -> g.Rows.Length)
        let ofKind kind = groups |> List.filter (fun g -> g.Observed = kind) |> List.sumBy (fun g -> g.Rows.Length)
        clean <- code = 0 && errors.IsEmpty
        check "Lean accepts the file" clean
            (if clean then $"{rowCount} rows in {groups.Length} groups: {ofKind Compiler} compiler answers, {ofKind Pinned} pinned decisions, {ofKind Arithmetic} arithmetic values"
             else
                 let first = unplaced |> List.truncate 3 |> List.map (fun (line, text) -> $"line {line}: {text}") |> String.concat " | "
                 $"exit {code}, {errors.Length} errors; {first} {err.Trim()} (the file is {file})")
    // (kept when something failed, so that it can be read)
    if clean then (try Directory.Delete(dir, true) with :? IOException -> ())

let private audit (layer: LeanLayer.Layer) (check: string -> bool -> string -> unit) =
    match LeanLayer.run layer [ "env"; "lean"; "--run"; Path.Combine("scripts", "Audit.lean") ] 1800000 with
    | Error why -> check "the audit of proofs/lean has no finding" false why
    | Ok (code, out, err) ->
        let lines = out.Split('\n') |> Array.map (fun l -> l.Trim()) |> Array.filter (fun l -> l <> "") |> List.ofArray
        let findings = lines |> List.filter (fun l -> l.StartsWith("FINDING", StringComparison.Ordinal))
        check "the audit of proofs/lean has no finding"
            (code = 0 && findings.IsEmpty)
            (if code = 0 then String.concat " | " lines
             else String.concat " | " (findings |> List.truncate 5) + " " + err.Trim())

// Require a proof on the actual emission before exercising mutations.
// A parser failure, missing Lake or a skipped projection isn't a successful
// negative test. Only a kernel rejection of the supplied body counts.
let private backendChecks (check: string -> bool -> string -> unit) =
    let probe id area edits =
        match Blade.Lowering.lower (corpusFile area id) with
        | Error reason -> check $"backend {id}: lowered" false reason
        | Ok ir ->
            let cpp, _ = Blade.CodeGen.genSelfContainedProgramFromIR ir "proof_probe"
            let verify = BackendReplay.verify ir
            match verify cpp with
            | BackendReplay.Failed why | BackendReplay.Outside why ->
                check $"backend {id}: complete C++ computation" false why
            | BackendReplay.Verified (n, cells, symbolic) ->
                let expected = List.contains id ["069"; "070"; "071"; "072"]
                check $"backend {id}: complete C++ computation" (symbolic = expected && n > 0 && cells > 0L)
                    $"{n} statements, {cells} logical cells, symbolic={symbolic}"
                for label, (before: string), (after: string) in edits do
                    let changed = cpp.Replace(before, after)
                    let rejected =
                        match verify changed with
                        | BackendReplay.Failed why -> why.StartsWith "Lean rejected the emitted computation"
                        | _ -> false
                    check $"backend {id}: refuses {label}" (changed <> cpp && rejected) ""
            let boundary = BackendReplay.computation
            let malformed =
                [ cpp + "\n    auto __blade_t1 = TIME;\n"
                  cpp.Replace("    try {", "    try {\n    // splice\\")
                  cpp.Replace("    try {", "    try {\n    \"unexpected\";") ]
            check $"backend {id}: rejects ambiguous boundaries and escaped lines"
                (List.forall (boundary >> Result.isError) malformed) ""
    probe "547" "index-types"
        [ "a truncated copy", "T2_n, pool_base(T2.data)", "1, pool_base(T2.data)"
          "a redirected store", "U[1LL][1LL] =", "M[1LL][1LL] =" ]
    probe "067" "structural-identity"
        [ "a wrong transpose coordinate", "C[__tC_1][__tC_0] =", "C[__tC_0][__tC_1] ="
          "an unaccounted write", "double w = x[1LL];", "x[1LL] = 0.0; double w = x[1LL];" ]
    // The flat-row lane uses an explicit source stride. On the nested lane,
    // exchanging the two source coordinates must fail for the same reason.
    let wrongCoordinate =
        if OptimizeGates.directRowsEnabled () then
            "wrong source stride", "__tsrc[__tT_0 * 2 + __tT_1]", "__tsrc[__tT_0 * 8 + __tT_1]"
        else "wrong source coordinate", "A[__tT_0][__tT_1]", "A[__tT_1][__tT_0]"
    probe "068" "structural-identity" [wrongCoordinate]
    probe "069" "structural-identity"
        [ "a short inner loop", "__i1 < 65", "__i1 < 64"
          "a truncated flat sweep", "__fp_cells = 585UL", "__fp_cells = 584UL"
          "a different operator", "__fp_grid[__fk] * __fp_grid[__fk]", "__fp_grid[__fk] + __fp_grid[__fk]"
          "reversed operands", "__fp_sq[__fk] - __fp_grid[__fk]", "__fp_grid[__fk] - __fp_sq[__fk]"
          "a wrong capture", " * scale)", " * 1.0)" ]
    probe "070" "structural-identity"
        [ "a redirected sibling store", "__fp_c[__fk] =", "__fp_b[__fk] ="
          "a dropped negation", "-(__fp_y[__fk])", "(__fp_y[__fk])" ]
    let partial =
        if OptimizeGates.directRowsEnabled () then
            "an omitted block tail", "__tlo < 257", "__tlo < 256"
        else "an omitted final row", "__trotated_0 < 257", "__trotated_0 < 256"
    probe "071" "structural-identity"
        [ partial
          "swapped indices inside arithmetic", "orig[r][c]", "orig[c][r]" ]
    probe "072" "structural-identity"
        [ ("a shifted input", "__fp_a[__fk] *", "__fp_a[__fk + 1] *") ]
    let complete = "blade-backend-v1 complete\n"
    let accepts text = BackendReplay.acceptResult (0, text, "") |> Result.isOk
    check "backend: requires one completion marker"
        (accepts complete && not (accepts "" || accepts (complete + complete) || accepts "blade-backend-v2 complete")) ""

let private runBridge () : BlockResult =
    let block = "Proof Bridge"
    printHeader "Proof Bridge (compiler decisions checked against the Lean models)"
    let mutable passed = 0
    let mutable failed = 0
    let mutable skipped = 0
    let mutable failedNames = []
    let check name ok detail =
        if ok then
            passed <- passed + 1
            resultLine Pass name detail
        else
            failed <- failed + 1
            failedNames <- failedNames @ [ name ]
            resultLine Fail name detail
    // The rows are built with or without Lean: a group that cannot be built
    // is the compiler's failure, and shows on every machine.
    let groups = ResizeArray<Group>()
    for (name, build) in groupBuilders do
        try
            let built = build ()
            if built.IsEmpty || built |> List.exists (fun g -> g.Rows.IsEmpty) then
                bridgeFail $"empty bridge group in {name}"
            groups.AddRange built
            check $"rows built: {name}" true (built |> List.map (fun g -> $"{g.Name} {g.Rows.Length}") |> String.concat ", ")
        with
        | BridgeError message -> check $"rows built: {name}" false message
        | ex -> check $"rows built: {name}" false $"{ex.GetType().Name}: {ex.Message}"
    let groups = List.ofSeq groups
    check "one group captures the optimizer's transpose rewrites"
        (groups |> List.filter (fun g -> g.Name = "transposeReplays" && g.Link = "transpose-normal-form") |> List.length = 1)
        ""
    check "every group stands behind a link of src/ProofLinks.fs, or says there is none"
        (groups |> List.forall (fun g -> g.Link = "" || (ProofLinks.find g.Link).IsSome))
        ""
    let skipFull (remaining: Group list) why =
        skipped <- remaining.Length + 1
        let rowCount = remaining |> List.sumBy (fun g -> g.Rows.Length)
        resultLine Skip $"{rowCount} rows in {remaining.Length} groups not checked, and the audit not run" why
    match LeanLayer.current () with
    | Ok layer ->
        backendChecks check
        let runFile file = LeanLayer.run layer [ "env"; "lean"; file ] 1800000
        checkWithLean { Header = leanHeader; RunFile = runFile } groups check
        audit layer check
    | Error why ->
        match LeanLayer.replayRunner () with
        | Error _ -> skipFull groups why
        | Ok runFile ->
            backendChecks check
            let core, rest = groups |> List.partition (fun g -> replayGroups.Contains g.Name)
            check "all replay groups are present" (core |> List.map _.Name |> Set.ofList = replayGroups) ""
            checkWithLean { Header = replayHeader; RunFile = runFile } core check
            skipFull rest why
    printFooter block [ $"{passed} passed"; $"{failed} failed"; $"{skipped} skipped" ]
    { Block = block; Passed = passed; Failed = failed; Skipped = skipped; FailedNames = failedNames }

let runProofBridgeTests () : BlockResult = runBridge ()
