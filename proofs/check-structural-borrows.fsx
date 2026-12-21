// Run after dotnet build -c Release and the Rocq build. Pass the coqc
// path as the optional argument. No compiler hooks or source rewriting.
// Private method names intentionally fail closed on compiler drift.
#r "../bin/Release/net10.0/Blade.dll"
open System
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Reflection
open System.Text.Json
open Microsoft.FSharp.Reflection
open Blade.Types

let flags = BindingFlags.Static ||| BindingFlags.Public ||| BindingFlags.NonPublic
let visibility = BindingFlags.Public ||| BindingFlags.NonPublic
let asm = typeof<ArrayIdentity>.Assembly
let getType name = asm.GetType("Blade." + name, true)
let methodOf typeName name =
    let m = (getType typeName).GetMethod(name, flags)
    if isNull m then failwithf "Missing %s.%s" typeName name
    fun (args: obj array) -> m.Invoke(null, args)

let proof = ResizeArray<string>()
proof.Add "From Stdlib Require Import List Bool."
proof.Add "From Blade Require Import BladeStructuralIdentity BladeStructuralCalls BladeBorrowExecution."
proof.Add "From Blade Require Import BladeBorrowLoop BladeBorrowScope BladeBorrowIR BladeStoredAlias BladeRelativeAction."
proof.Add "Import ListNotations."
let listOf render xs = "[" + (xs |> Seq.map render |> String.concat ";") + "]"
let boolean b = if b then "true" else "false"
let mutable checks = 0
let certify name rows =
    let rows = Seq.toArray rows
    checks <- checks + rows.Length
    for i, batch in rows |> Array.chunkBySize 24 |> Array.indexed do
        let side pick = batch |> listOf pick
        proof.Add(sprintf "Example %s_%d : %s = %s." name i (side fst) (side snd))
        proof.Add "Proof. vm_compute. reflexivity. Qed."
    printfn "%s  %d" name rows.Length

let identities =
    [ AIDVariable "a", "Base (VariableRoot 0)"
      AIDVariable "b", "Base (VariableRoot 1)"
      AIDLiteral 0, "Base (LiteralRoot 0)"
      AIDParameter ("a",0), "Base (ParameterRoot 0 0)"
      AIDParameter ("a",1), "Base (ParameterRoot 0 1)"
      AIDParameter ("b",0), "Base (ParameterRoot 1 0)"
      AIDAlias (AIDVariable "a","b"), "Alias (Base (VariableRoot 0)) 1"
      AIDAlias (AIDAlias (AIDVariable "a","b"),"c"), "Alias (Alias (Base (VariableRoot 0)) 1) 2" ]
certify "identities"
    [ for a,x in identities do
        for b,y in identities do
          yield sprintf "if root_dec (strip (%s)) (strip (%s)) then true else false" x y,
                boolean (sameIdentity a b) ]

// Invoke the actual private tnfNormal. Check its emitted operations,
// permutation and success flag against the Rocq validator, including
// noncommuting swaps and interleaved actions. No minimality claim.
let tnf = methodOf "OptimizeTranspose" "tnfNormal"
open Blade.StructuralTransform
proof.Add "From Blade Require BladeSharedTransform."
proof.Add "Module ST := BladeSharedTransform."
let displayOp = function
    | TnfSwap (x,y) -> sprintf "Swap %d %d" x y
    | TnfNeg -> "Neg"
    | TnfConj -> "Conj"
let normalCase rank (ops:TnfOp list) =
    let perm,nf,ok = tnf [|rank;ops|] :?> (int[] * TnfOp list * bool)
    if not ok then failwith "Blade rejected its own normal form"
    let source = listOf displayOp ops
    let candidates = nf |> List.map displayOp |> List.filter (fun s -> s.StartsWith "Swap") |> listOf id
    sprintf "(map (perm %s) (axes %d), normal %s %s, same_perm %d %s %s)"
        source rank source candidates rank source candidates,
    sprintf "(%s, %s, %s)" (listOf string perm) (listOf displayOp nf) (boolean ok)
let rec words alphabet n =
    if n = 0 then [[]] else
    [ for tail in words alphabet (n-1) do
        for x in alphabet do yield x::tail ]
certify "normalForms"
    [ for rank in [2;3;4] do
        let alphabet =
            [ yield TnfNeg
              yield TnfConj
              for i in 0 .. rank-1 do
                for j in i+1 .. rank-1 do yield TnfSwap (i,j) ]
        for depth in 0 .. 3 do
            for ops in words alphabet depth do yield normalCase rank ops ]

// Construct the three projections of a caller's fact for one borrower.
// AllLive=false. State 0 is off, 1 clean, 2 dirty. The checker probes
// both membership in Live and whether a use records an actual BorrowHit.
let lower = methodOf "Lowering"
let bind = lower "borrowBind"
let write = lower "borrowWrite"
let join = lower "borrowJoin"
let useValue = lower "borrowUse"
let context = getType "Lowering+BorrowCtx"
let state = getType "Lowering+BorrowState"
let record t init =
    FSharpType.GetRecordFields(t, visibility)
    |> Array.map (fun p -> init p.Name p.PropertyType)
    |> fun xs -> FSharpValue.MakeRecord(t, xs, visibility)
let field x name =
    let t = x.GetType()
    let f = FSharpType.GetRecordFields(t, visibility) |> Array.find (fun f -> f.Name = name)
    FSharpValue.GetRecordField(x, f)
let emptyState =
    record state (fun n t ->
        match n with
        | "AllLive" -> box false
        | "Live" -> box Set.empty<int>
        | "Dirty" ->
            let m = typeof<Map<int,int>>.Assembly.GetType("Microsoft.FSharp.Collections.MapModule")
            m.GetMethod("Empty").MakeGenericMethod(t.GenericTypeArguments).Invoke(null, [||])
        | _ -> failwithf "Unknown field %s" n)
let span = Blade.Ast.noSpan
let unknown = Int32.MinValue + 7 // Lowering.borrowUnknownRoot
let borrower = 0
let roots = [0;1;unknown]
let status n = [|"Off";"Clean";"Dirty"|][n]
let checkedState (x: obj) =
    if isNull x then failwith "Missing BorrowState"
    x
let borrowCases root =
    let ctx =
        record context (fun n t ->
            match n with
            | "Borrowers" -> box (Set.singleton borrower)
            | "Reads" -> box (dict [(borrower,Set.singleton root)] |> Dictionary<int,Set<int>>)
            | "ReadersOf" -> box (dict [(root,ResizeArray [borrower])] |> Dictionary<int,ResizeArray<int>>)
            | "ReadsAnything" -> box (HashSet<int>(if root = unknown then [borrower] else []))
            | "Hits" | "HitKeys" -> Activator.CreateInstance t
            | _ -> null) // fields outside these four helpers
    let applyWrite s r = write [|ctx;s;Set.singleton r;span;"probe"|] |> checkedState
    let rebind s = bind [|s;borrower|] |> checkedState
    let states = [|emptyState; rebind emptyState; applyWrite (rebind emptyState) root|]
    let observe s =
        for n in ["Hits";"HitKeys"] do
            let xs = field ctx n
            xs.GetType().GetMethod("Clear").Invoke(xs,[||]) |> ignore
        useValue [|ctx;s;Set.singleton borrower;span|] |> ignore
        let hit = (field ctx "Hits" :?> System.Collections.ICollection).Count > 0
        let live = (field s "Live" :?> Set<int>).Contains borrower
        if hit && not live then failwith "Dirty but inactive"
        status (if hit then 2 elif live then 1 else 0)
    let fp = if root = unknown then "AllRoots" else sprintf "(Roots [%d])" root
    [ for i,s in Array.indexed states do
        let d = sprintf "(fun _ : nat => %s)" (status i)
        yield sprintf "update %s 0 Clean 0" d, observe (rebind s)
        for r in roots do
            let dst = if r = unknown then "None" else sprintf "(Some %d)" r
            yield sprintf "mark (fun _ => %s) %s %s 0" fp d dst, observe (applyWrite s r)
        for j,t in Array.indexed states do
            yield sprintf "join_one %s %s" (status i) (status j), observe (join [|s;t|]) ]
certify "borrowTransitions" (List.collect borrowCases roots)

// The second layer starts at source. Compare the compiler's actual
// binding types, plan partitions and BL4005 decisions with the specified
// model inputs. These small summaries are written by hand.
let start exe args =
    let psi = ProcessStartInfo(exe, WorkingDirectory = __SOURCE_DIRECTORY__,
                               UseShellExecute = false, RedirectStandardOutput = true,
                               RedirectStandardError = true)
    for arg in args do psi.ArgumentList.Add arg
    use p = Process.Start psi
    let stdout = p.StandardOutput.ReadToEndAsync()
    let stderr = p.StandardError.ReadToEndAsync()
    p.WaitForExit()
    p.ExitCode, stdout.Result, stderr.Result
let blade args = start "dotnet" (asm.Location :: args)
let successful (code, o, e) =
    if code <> 0 then failwithf "Exit %d\n%s\n%s" code o e
    o, e
let corpus area id =
    let dir = Path.Combine(__SOURCE_DIRECTORY__, "..", "tests", "corpus", area)
    Directory.GetFiles(dir, id + "_*.blade") |> Array.exactlyOne
let pairCasesWith (render: string -> string -> string) file cases =
    let json, _ = successful (blade ["ide"; "check"; "--json"; file])
    use doc = JsonDocument.Parse json
    let bindings = doc.RootElement.GetProperty("bindings").EnumerateArray()
    [ for (name: string),a,b in cases do
        let binding =
            bindings |> Seq.filter (fun node -> node.GetProperty("name").GetString() = name)
                     |> Seq.exactlyOne
        let ty = binding.GetProperty("type").GetString()
        let layout =
            match ty with
            | "Array<Float64 like SymIdx<2, _>>" -> "SymmetricPair"
            | "Array<Float64 like Idx<_>, Idx<_>>" -> "DensePair"
            | _ -> failwithf "Unexpected return type %s of %s" ty name
        yield render a b, layout ]
let pairCases file cases = pairCasesWith (sprintf "call_layout true (%s) (%s)") file cases

let sourceChecks tmp =
    let v i = sprintf "Some (VariableRoot %d)" i
    let matrix = corpus "index-types" "563"
    let twice = Path.Combine(tmp, "Twice.blade")
    File.WriteAllText(twice, File.ReadAllText(matrix) +
        "\nlet Twice = f(Q, transpose(transpose(Q, [0, 1]), [0, 1]))\n")
    let plan, errs = successful (blade ["plan"; twice])
    let lines = (plan + errs).Split('\n')
    if not (lines |> Array.exists (fun l -> l.Contains "Twice" && l.Contains "2 copies -> 0")) then
        failwith "The double transpose did not elide both copies"
    certify "pairLayouts"
        (pairCases (corpus "symmetry" "161")
           [ "PAA",v 0,v 0; "PAB",v 0,v 1
             "PAC",v 0,"Some (strip (Alias (Base (VariableRoot 0)) 2))"
             "PED",v 3,v 4 ] @
         // The compiler implements change A (structural-identity v1): a
         // chain over a stable root is interned by its summary, so a neutral
         // chain is the root and a single swap is no visible root.
         pairCases twice
           [ "PQQ",v 0,v 0
             "PQT",v 0,"identity_extension 2 (VariableRoot 0) [Swap 0 1]"
             "Twice",v 0,"identity_extension 2 (VariableRoot 0) [Swap 0 1; Swap 0 1]" ])
    // The same decision against BladeStructuralAB.layoutA, which keys an
    // operand by (root, version, permutation, action): equal views share,
    // a residual action or a new version (a written root) does not.
    proof.Add "From Blade Require BladeStructuralAB."
    let views = Path.Combine(tmp, "Views.blade")
    File.WriteAllText(views, File.ReadAllText(matrix) +
        "\nlet V1 = f(transpose(Q, [0, 1]), transpose(Q, [0, 1]))" +
        "\nlet V2 = f(Q, -(-Q))\nlet V3 = f(Q, -Q)\nlet V4 = f(-Q, -Q)" +
        "\nlet V5 = f(transpose(-Q, [0, 1]), -transpose(Q, [0, 1]))" +
        "\nlet V6 = f(-transpose(Q, [0, 1]), transpose(Q, [0, 1]))\n")
    let input version ops =
        sprintf "BladeStructuralAB.Input (Base (VariableRoot 0)) %d %s" version ops
    let layoutA a b = sprintf "BladeStructuralAB.layoutA 2 true (%s) (%s)" a b
    let t, n = "Swap 0 1", "Neg"
    certify "viewLayouts"
        (pairCasesWith layoutA views
           [ "PQQ", input 0 "[]", input 0 "[]"
             "PQT", input 0 "[]", input 0 (listOf id [t])
             "V1", input 0 (listOf id [t]), input 0 (listOf id [t])
             "V2", input 0 "[]", input 0 (listOf id [n;n])
             "V3", input 0 "[]", input 0 (listOf id [n])
             "V4", input 0 (listOf id [n]), input 0 (listOf id [n])
             "V5", input 0 (listOf id [n;t]), input 0 (listOf id [t;n])
             "V6", input 0 (listOf id [t;n]), input 0 (listOf id [t]) ] @
         // A written root: each read is its own version (structural-identity/006).
         pairCasesWith layoutA (corpus "structural-identity" "006")
           [ "P1", input 0 "[]", input 1 (listOf id [t;t])
             "P2", input 2 "[]", input 3 (listOf id [t;t]) ] @
         // A named view is its chain: `let C = transpose(Q, [0, 1])`,
         // `let N = -Q` (structural-identity/017, 018).
         pairCasesWith layoutA (corpus "structural-identity" "017")
           [ "P1", input 0 (listOf id [t]), input 0 (listOf id [t])
             "P5", input 0 (listOf id [t]), input 0 "[]" ] @
         pairCasesWith layoutA (corpus "structural-identity" "018")
           [ "P2", input 0 "[]", input 0 (listOf id [t;t])
             "P9", input 0 (listOf id [n;n]), input 0 "[]"
             "P8", input 0 (listOf id [n]), input 0 (listOf id [n]) ] @
         // The key strips an alias of the root, named view or not
         // (structural-identity/021: `let B = Q`, then `let C = -Q`).
         (let viaAlias ops = sprintf "BladeStructuralAB.Input (Alias (Base (VariableRoot 0)) 1) 0 %s" ops
          pairCasesWith layoutA (corpus "structural-identity" "021")
            [ "before", input 0 (listOf id [n]), viaAlias (listOf id [n])
              "after", input 0 (listOf id [n]), viaAlias (listOf id [n])
              "named", input 0 (listOf id [n]), viaAlias (listOf id [n]) ]))
    let o,e = successful (blade ["plan"; corpus "symmetry" "163"])
    let labels =
        System.Text.RegularExpressions.Regex.Matches(o+e, @"applied \[partition \[([0-9,]+)\] of \(x, y, z\)")
        |> Seq.map (fun m -> "[" + m.Groups[1].Value.Replace(',', ';') + "]") |> Seq.toList
    let args = [[0;0;0]; [0;0;1]; [0;1;0]]
    certify "threeOperands"
        (List.map2 (fun xs ys -> "partition " + listOf v xs, ys) args labels)
    let w = "Write false 0 5"
    let read = "Use 0 tt"
    let g = "Bind 0"
    let traces =
        [ "001", [w;g;read;read]
          "002", [g;read;read;w;read]  // implicit print
          "003", [g;read;w;read]
          "004", [g;"Snapshot 0";w;"Saved 0 tt"]
          "006", [g;read;w;read]       // view resolves to root 0
          "007", [g;read;w;read]       // alias resolves to borrower 0
          "016", [g;read;"Branch false (Write false 0 5) Skip";read]
          "017", [g;read;"Branch true Skip (Write false 0 5)";read]
          "047", [g;read;w]            // fold only, no print
          "050", [g;"Bind 1";"Snapshot 1";w;read]
          "052", [g;"Bind 1";"Snapshot 1";w;"Saved 1 tt"] ]
    let chain events = List.foldBack (sprintf "Seq (%s) (%s)") events "Skip"
    certify "borrowCorpus"
        [ for id,events in traces do
            let exitCode,output,errors = blade ["check";corpus "deferred-borrow" id]
            let refused = (output + errors).Contains "BL4005"
            if (exitCode <> 0) <> refused then failwithf "Unexpected result %s\n%s%s" id output errors
            yield sprintf "match @check nat unit demo_reads (%s) empty with Some _ => true | None => false end"
                        (chain events), boolean (not refused) ]

// Project the Release assembly's IR rather than supplying use events.
// This is a deliberately closed family of static, rank-one modules.
// No named fold splices, local providers, views or mutating kernels.
open Blade.IR
let oneModule source =
    match Blade.Lowering.lower source with
    | Ok p -> List.exactlyOne p.Modules
    | Error message -> failwith message
let sample = oneModule """let mut x: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let mut y: Array<Float64 like Idx<3>> = [4.0, 5.0, 6.0]
let g = method_for(x) <@> lambda(v) -> v * 2.0
let h = method_for(g) <@> lambda(v) -> v + y(0)
let a = h
let z = a |> compute
let t = z(0)
"""
let named n = sample.Bindings |> List.find (fun b -> b.Name = n)
let var (b: IRBinding) = IRVar (b.Id,b.Type)
let index b = IRIndex (var b,[IRLit (IRLitInt 0L)],None)
let assign b = IRAssign (index b, IRLit (IRLitFloat 5.0))
let atSite id e =
    { named "t" with Id = id; Name = sprintf "probe%d" id; Value = e; Type = typeOf e }
let part (_: string) = ()
let observe (m: IRModule) =
    let modules = [m]
    let setup = lower "writeRulesSetup" [|part; modules|]
    let get = field setup
    let wj = get "Judgment"
    lower "wjRunFixpoint" [|wj;get "Sites"|] |> ignore
    let bs = m.Bindings
    let classes = Blade.IRLift.deferredAliasClasses bs (Blade.IRLift.computeDeferredIds bs)
    let ctx =
        record (getType "Lowering+IfRuleCtx") (fun n _ ->
            if n = "AliasClasses" then box classes else get n)
    let printers = lower "borrowPrintingClasses" [|ctx;bs|] :?> Set<int>
    let splices:Blade.Lowering.SpliceTable = { Producers=Dictionary(); Copies=Dictionary() }
    let sites = get "Sites" :?> (Blade.Ast.Span * IRCallable option * IRExpr) list
    let bodies = sites |> List.choose (fun (sp,o,_) -> o |> Option.map (fun f -> f,sp))
    let hits =
        lower "judgeBorrowsTables"
            [|part; splices; (fun () -> printers); wj; modules; m.Functions; bodies; get "Deferred"|]
        :?> System.Collections.IEnumerable |> Seq.cast<obj> |> Seq.toList
    let facts = (Blade.OptimizePlans.plans()).BorrowFacts.Value
    if not facts.Judged || not facts.UnprovedDetached.IsEmpty then failwith "Outside the judged fragment"
    printers, facts, hits

let project (m: IRModule) =
    let numbers = listOf string
    let variable = function IRVar (x,_) -> x | e -> failwithf "Non-variable %A" e
    let decl (b: IRBinding) =
        match b.Value with
        | IRArrayLit (xs,_) when xs |> List.forall (function IRLit _ -> true | _ -> false) -> "Stored"
        | IRApplyCombinator info ->
            sprintf "ApplyMap %s %d" (numbers (List.map variable info.Arrays)) (variable info.Kernel)
        | IRVar (x,_) -> sprintf "AliasOf %d" x
        | IRCompute (IRVar (x,_)) -> sprintf "Compute %d" x
        | IRIndex (IRVar (x,_),[IRLit _],_) -> sprintf "Index %d" x
        | IRAssign (IRIndex (IRVar (x,_),[IRLit _],_),IRLit _) -> sprintf "Assign %d" x
        | e -> failwithf "Unhandled IR at %s: %A" b.Name e
    let rows =
        [ for f in m.Functions do
            let refs = Set.union (collectVarRefsIR f.Body) (f.Captures |> List.map _.Id |> Set.ofList)
            yield sprintf "(%d, Callable %s)" f.Id (numbers (Set.toList refs))
          for b in m.Bindings do yield sprintf "(%d, %s)" b.Id (decl b) ]
    listOf id rows

// Vary the use kind, captured root, write target and placement. Inserting
// an IR write lets us inspect even a module that lowering would refuse.
let moduleChecks () =
    let x,y,g,h,a = named "x",named "y",named "g",named "h",named "a"
    let ids = [x.Id;y.Id;g.Id;h.Id;a.Id]
    let rows =
        [ for operand in [g;h;a] do
            for consume in [index operand;IRCompute (var operand)] do
                for target in [x;y] do
                    for pos in [2;3;5;6] do
                        let bs = [x;y;g;h;a;atSite 101 consume] |> List.insertAt pos (atSite 102 (assign target))
                        let m = {sample with Bindings=bs}
                        let printers, facts, hits = observe m
                        let mention i = facts.Mentions |> Map.tryFind i |> Option.defaultValue Set.empty
                        let mask s = listOf (fun i -> boolean (Set.contains i s)) ids
                        let rhs =
                            sprintf "(true,%s,%s,%s,%s)" (mask facts.Borrowers)
                                (listOf (mention >> mask) ids) (mask printers) (boolean hits.IsEmpty)
                        let lhs =
                            sprintf "(let p := %s in let keys := %s in let mask := fun xs => map (fun k => member k xs) keys in (complete p, map (deferred p) keys, map (fun i => mask (mentions p i)) keys, mask (prints p), accepts p))"
                                (project m) (listOf string ids)
                        yield lhs,rhs ]
    certify "irModules" rows
moduleChecks ()

// TypeCheckSupport's environment guards and priority, including stale
// entries and the dense-ascription fresh ID (compare modulo fresh names).
let identifierChecks () =
    let ty = (named "x").Type
    [ for table in [0;1;2;3] do
        for shadow in [false;true] do
          for body in [false;true] do
            for qual in [false;true] do
              for dotted in [false;true] do
                for mode in [0;1;2;3] do
                    let v = if shadow then 77 else 11
                    let a = if mode = 2 then 78 else 12
                    let spelling = if dotted then "M.z" else "z"
                    let init = Blade.TypeEnv.emptyEnv()
                    let env =
                        { init with InCallableBody=body; DenseAscription=(mode=3); ModuleQualifier=Some "M" }
                        |> Blade.TypeEnv.bindVarSimple "x" v ty
                        |> Blade.TypeEnv.bindVarSimple "y" 13 ty
                        |> Blade.TypeEnv.bindVarSimple spelling a ty
                    let def,stored = (table &&& 1 <> 0),(table &&& 2 <> 0)
                    if def then env.Shared.DeferredAliasRoots[12] <- ("x",11,Some (if qual then "N" else "M"))
                    if stored then env.Shared.StoredAliasRoots[12] <- ("y",13,Some "M")
                    if mode <> 0 then env.Shared.SharingParamIdentities[12] <- AIDParameter ("slot",0)
                    let answer =
                        match Blade.TypeCheckSupport.loopOperandIdentity env spelling 12 with
                        | AIDVariable n when n=spelling -> "Base (VariableRoot 2)"
                        | AIDAlias (AIDVariable "x",n) when n=spelling -> "Alias (Base (VariableRoot 0)) 2"
                        | AIDAlias (AIDVariable "y",n) when n=spelling -> "Alias (Base (VariableRoot 1)) 2"
                        | AIDAlias (AIDLiteral _,n) when n=spelling -> "Alias (Base (LiteralRoot 9)) 2"
                        | AIDParameter ("slot",0) -> "Base (ParameterRoot 3 0)"
                        | other -> failwithf "Unexpected identity %A" other
                    let opt c s = if c then "(Some (" + s + "))" else "None"
                    let site =
                        sprintf "Site (fun n => match n with 0 => Some %d | 1 => Some 13 | _ => Some %d end) 0 %s %s %s %s %s %s"
                            v a (boolean body) (boolean dotted) (opt (mode=3) "9")
                            (opt (mode<>0) "Base (ParameterRoot 3 0)")
                            (opt def (if qual then "Entry 0 11 1" else "Entry 0 11 0")) (opt stored "Entry 1 13 0")
                    yield sprintf "operand_id (%s) 2 12" site, answer ]
    |> certify "operandGuards"
identifierChecks ()

// Actual parsed single-binder rows. References and direct writes come
// from the AST, before the transitive write and sharing closures.
let aliasChecks () =
    let judgment = methodOf "TypeCheck" "storedAliasWriteProof"
    let rows =
        [ for root in ["a";"other"] do
            for src in ["a";"b";"other"] do
                for target in ["a";"b";"c";"other";"none"] do
                    for imported in [true;false] do
                        let source =
                            "let a = [1.0,2.0]\nlet other = [3.0,4.0]\nlet b = " + root +
                            "\nlet c = " + src + (if target="none" then "" else "\n" + target + "(0) = 5.0")
                        let m =
                            match Blade.Parser.parseProgram source with
                            | Ok p -> List.exactlyOne p.Modules
                            | Error e -> failwithf "Parse %A" e
                        let run =
                            judgment [|m.Decls; m.Imports; (if imported then Some "imported" else None)|]
                            :?> (string -> bool -> string list -> Result<string,string>)
                        let data =
                            m.Decls |> List.map (fun d ->
                                match d.Value with
                                | Blade.Ast.DeclLet b ->
                                    let name =
                                        match b.Pattern.Kind with
                                        | Blade.Ast.PatVar n -> n
                                        | _ -> failwith "Expected one binder"
                                    let hazard =
                                        match b.Value.Kind with
                                        | Blade.Ast.ExprAssign _ -> true
                                        | Blade.Ast.ExprVar _ | Blade.Ast.ExprArrayLit _ -> false
                                        | other -> failwithf "Unsupported alias row %A" other
                                    name,Blade.TypeCheckSupport.collectFreeVars Set.empty b.Value,hazard
                                | _ -> failwith "Expected let")
                        let idOf name = data |> List.findIndex (fun (n,_,_) -> n=name)
                        let deps =
                            data |> List.mapi (fun i (_,xs,_) ->
                                sprintf "| %d => %s" i (listOf (idOf >> string) xs)) |> String.concat " "
                        let hazards =
                            data |> List.indexed |> List.choose (fun (i,(_,_,h)) -> if h then Some i else None)
                        let seeds = [root;"b"]
                        let lhs =
                            sprintf "accepts_alias %s (fun i => match i with %s | _ => [] end) (fun i => member i %s) %d false %s %s"
                                (listOf string [0..data.Length-1]) deps (listOf string hazards)
                                (idOf root) (listOf (idOf >> string) seeds) (boolean imported)
                        yield lhs, boolean (Result.isOk (run root false seeds)) ]
    certify "storedAliases" rows
aliasChecks ()

// Drive the real IRForRange arm with a local uncomputed array and
// the same write in several positions. Compute is a use without a
// final print of the named map. Body order is preserved by IRLet.
let rangeChecks () =
    let x,y,g = named "x",named "y",named "g"
    let unitValue = IRLit IRLitUnit
    let integer i = IRLit (IRLitInt i)
    let sequence xs = List.foldBack (fun (id,e) rest -> IRLet (id,e,rest)) xs unitValue
    let local = {g with Id=300; Name="local"}
    let compileBody (commands: (int * IRExpr) list) =
        List.foldBack (fun (i,e) tail ->
            let command =
                match e with
                | IRApplyCombinator _ when i=local.Id -> sprintf "Bind %d" i
                | IRCompute (IRVar (b,_)) -> sprintf "Use %d tt" b
                | IRAssign (IRIndex (IRVar (b,_),_,_),_) -> sprintf "Write false %d 1" b
                | _ -> failwith "Unexpected loop event"
            sprintf "Seq (%s) (%s)" command tail) commands "Skip"
    [ for source in [g;local] do
        for target in [x;y] do
            for pos in 0..2 do
                for tail in [false;true] do
                    let cmds =
                        [local.Id,local.Value; 301,IRCompute (var source)]
                        |> List.insertAt pos (302,assign target)
                    let loop = IRForRange (303,integer 0L,integer 4L,sequence cmds)
                    let bindings = [x;y;g;atSite 304 loop] @ (if tail then [atSite 305 (IRCompute (var g))] else [])
                    let ps,facts,hits = observe {sample with Bindings=bindings}
                    if not ps.IsEmpty || facts.Borrowers <> set [g.Id;local.Id] then
                        failwithf "Unexpected range scope: %A %A" ps facts.Borrowers
                    let after = if tail then sprintf "Use %d tt" g.Id else "Skip"
                    let lhs =
                        sprintf "(let p : @code nat unit := %s in let d := update empty %d Clean in let r := fun _ : nat => Roots [%d] in match decide_range r [%d;%d] p d with None => false | Some e => match @check nat unit r (%s) e with None => false | _ => true end end)"
                            (compileBody cmds) g.Id x.Id g.Id local.Id after
                    yield lhs,boolean hits.IsEmpty ]
    |> certify "rangeWalks"
rangeChecks ()

// Exercise the shared query directly. It remains outside call inference.
let actionText a = sprintf "(Action %s %s)" (boolean a.Negated) (boolean a.Conjugated)
let relativeChecks () =
    let alphabet = [TnfNeg;TnfConj;TnfSwap (0,1);TnfSwap (1,2)]
    let forms = [0..2] |> List.collect (words alphabet)
    [ for l in forms do
        for r in forms do
            let answer =
                match relative 3 l r with
                | Some a -> "Some " + actionText a
                | None -> "None"
            yield sprintf "ST.relative_test 3 %s %s" (listOf displayOp l) (listOf displayOp r), answer ]
    |> certify "relativeActions"
relativeChecks ()

let sharedChecks () =
    let cls b = if b then SymAntisymmetric else SymSymmetric
    let operators = [Blade.Ast.OpAdd,"Plus";Blade.Ast.OpSub,"Minus";Blade.Ast.OpMul,"Times"
                     Blade.Ast.OpDiv,"Divide";Blade.Ast.OpMod,"Other"]
    [ for x in [false;true] do
        for y in [false;true] do
            for op,name in operators do
                let route =
                    match signRoute op (cls x) (cls y) with
                    | Reuse -> "ST.Reuse"
                    | Full -> "ST.Full"
                    | Gather b -> "ST.Gather " + boolean b
                yield sprintf "ST.dispatch ST.%s %s %s" name (boolean x) (boolean y), route ]
    |> certify "signRoutes"
    let classes = [SymSymmetric,"Sym";SymAntisymmetric,"Anti";SymHermitian,"Herm"]
    let render c = "ST." + (classes |> List.find (fst >> (=) c) |> snd)
    let openBehavior c = Blade.IRStorage.behaviorFor c
    [ for c,_ in classes do
        let beh = openBehavior c
        if beh.Symmetry <> c then failwith "Class mismatch"
        let t =
            match beh.TransposeWithin() with
            | Blade.IRStorage.TIdentity -> Preserve
            | Blade.IRStorage.TNegatedCopy -> Negate
            | Blade.IRStorage.TConjugatedCopy -> Conjugate
            | other -> failwithf "Unexpected transpose %A" other
        let r =
            match beh.ReadTransform() with
            | Blade.IRStorage.TfIdentity -> Preserve
            | Blade.IRStorage.TfNegateOnSwap -> Negate
            | Blade.IRStorage.TfConjugateOnSwap -> Conjugate
        let strict =
            match beh.Canonicalize() with
            | Blade.IRStorage.CanonSortStrict -> true
            | Blade.IRStorage.CanonSort -> false
            | other -> failwithf "Unexpected canonicalization %A" other
        if mirrorOf c <> Some r || t <> r || inheritedMirror c [] <> r then failwith "Inconsistent mirror"
        yield sprintf "(ST.mirror %s, ST.strict %s)" (render c) (render c),
              sprintf "(%s, %s)" (actionText (action t)) (boolean strict) ]
    |> certify "storageClasses"
    [ for c in [true;false] do yield "ST.gram " + boolean c, render (classOf (gramMirror c)) ]
    |> certify "gramClasses"
    [ for bits in [2..4] |> List.collect (words [true;false]) do
        let levels = bits |> List.map (fun b -> 2,b)
        yield "ST.wreath " + listOf boolean bits, actionText (action (inheritedMirror SymWreath levels)) ]
    |> certify "wreathActions"
sharedChecks ()

// Project actual scalar kernels. The expected decisions are regression
// pins for the proposed Rocq detector. They are not compiler observations.
let kernelCases =
    [ "a + b", "Upper", "StrictUpper"
      "a - b", "StrictUpper", "Upper"
      "a * b", "Upper", "Upper"
      "a + b + a * b", "Upper", "KeepDense"
      "(a + b) * (a - b)", "StrictUpper", "StrictUpper"
      "a * a + b * b", "Upper", "Upper"
      "a + a * b", "KeepDense", "KeepDense"
      "a * b * a", "KeepDense", "KeepDense" ]
let kernelTree (source: string) =
    let m = oneModule ("let x = [1, 2]\nlet y = [3, 4]\nlet r = method_for(x, y) <@> lambda(a, b) -> " + source + " |> compute")
    let f = List.exactlyOne m.Functions
    let rec toRocq = function
        | IRVar (id,_) when id = f.Params[0].VarId -> "X"
        | IRVar (id,_) when id = f.Params[1].VarId -> "Y"
        | IRBinOp (IRElementwise,op,l,r,_) ->
            let name =
                match op with
                | IRAdd -> "Add"
                | IRSub -> "Sub"
                | IRMul -> "Mul"
                | _ -> failwith "Unsupported kernel operator"
            sprintf "(%s %s %s)" name (toRocq l) (toRocq r)
        | _ -> failwith "Unsupported kernel expression"
    toRocq f.Body
let kernelChecks () =
    let rows =
        [ for source,plain,negative in kernelCases do
            let tree = kernelTree source
            yield "detect false " + tree,plain
            yield "detect true " + tree,negative ]
    proof.Add "From Blade Require Import BladeKernelMirror."
    certify "kernelPins" rows

// The compiler's own decision (rule relative-action v1) on the same eight
// kernels over one stable array and its negation. Where the compiler packs
// the pair space as SymIdx, the model's detector for a negated second
// operand must answer Upper. The compiler may decline more than the detector
// (it stores no strict triangle on a deduced law, and it asks for the two
// laws from its exact tables). A kernel the detector finds commutative
// carries the `comm` clause the rule requires; the others are written
// without it, since a false claim is refused before any deduction.
let relativeActionChecks (tmp: string) =
    let rows =
        [ for i,(source,plain,_) in List.indexed kernelCases do
            let clause = if plain = "Upper" then " where comm(a, b)" else ""
            let file = Path.Combine(tmp, sprintf "Relative%d.blade" i)
            File.WriteAllText(file,
                "type I = Idx<3>\nlet w: Array<Int64 like I> = [1, -2, 3]\n" +
                "let r = method_for(w, -w) <@> lambda(a, b)" + clause + " -> " + source + " |> compute\n")
            let json, _ = successful (blade ["ide"; "check"; "--json"; file])
            use doc = JsonDocument.Parse json
            let ty =
                doc.RootElement.GetProperty("bindings").EnumerateArray()
                |> Seq.filter (fun node -> node.GetProperty("name").GetString() = "r")
                |> Seq.exactlyOne
                |> fun node -> node.GetProperty("type").GetString()
            // What the compiler infers, as the detector's decision: the packed
            // inclusive triangle, the strict one (step 3: an odd integer law
            // with the diagonal proved zero), or the dense result.
            let inferred =
                if ty.Contains "AntisymIdx" then "StrictUpper"
                elif ty.Contains "SymIdx" then "Upper"
                elif ty = "Array<Int64 like I, I>" then "KeepDense"
                else failwithf "Unexpected type %s of %s" ty source
            // The rule is not vacuous: the product and the sum of squares pack,
            // and the sum stores the strict triangle.
            if (source = "a * b" || source = "a * a + b * b") && inferred <> "Upper" then
                failwithf "The relative-action rule did not pack %s" source
            if source = "a + b" && inferred <> "StrictUpper" then
                failwithf "The relative-action rule did not store the strict triangle of %s" source
            // Wherever the compiler stores a triangle, the detector over the
            // negated pair chooses the same one.
            yield sprintf "match detect true %s with Upper => %s | StrictUpper => %s | KeepDense => %s end"
                      (kernelTree source) (boolean (inferred <> "StrictUpper")) (boolean (inferred <> "Upper"))
                      (boolean (inferred = "KeepDense")),
                  "true" ]
    certify "relativeDecisions" rows

// The private mirror (rule `private-mirror v1`, plan steps 3 to 5): row
// kernels built from `prodsum`, under a declared dense layout, over one stable
// integer matrix twice and beside its negation. Each has a scalar analog (a
// row fold `prodsum(u, v)` as the product `u * v`: the same exchange and sign
// structure), and wherever the compiler lowers the private twin the detector
// chooses the inclusive triangle for that analog: `detect false` for the
// array twice, `detect true` for the negated pair. The rule is not vacuous:
// the plain fold is mirrored in both, and the type is the declared dense
// type in every case.
let mirrorChecks () =
    let cases =
        [ "prodsum(a, b)", "a * b"
          "prodsum(a, a) + prodsum(b, b)", "a * a + b * b"
          "prodsum(a, b) + prodsum(a, b)", "a * b + a * b" ]
    let prelude =
        "type I = Idx<3>\ntype J = Idx<128>\n" +
        "let Q: Array<Int64 like I, J> = method_for(range<I>, range<J>) <@> lambda(i, j) -> Int64(i) + 1 + Int64(j % 2) |> compute\n"
    let rows =
        [ for kernel, analog in cases do
            for second, negated in [ "Q", false; "-Q", true ] do
                let m =
                    oneModule (prelude + "let G: Array<Int64 like I, I> = method_for(Q, " + second +
                               ") <@> lambda(a, b) where comm(a, b) -> " + kernel + " |> compute\n")
                let g = m.Bindings |> List.find (fun b -> b.Name = "G")
                if Blade.IRPrint.ppIRType g.Type <> "Array<Int64 like I, I>" then
                    failwithf "The declared dense type of %s changed: %s" kernel (Blade.IRPrint.ppIRType g.Type)
                // (the twin may sit under the `let` of a lifted operand)
                let mirrored =
                    g.Value |> Blade.IR.existsIRExpr (function
                        | Blade.OptimizePrivateMirror.PrivateTwin _ -> true
                        | _ -> false)
                if kernel = "prodsum(a, b)" && not mirrored then
                    failwithf "The private mirror was not selected for %s over (Q, %s)" kernel second
                // The analog's tree, read off a kernel of two cells.
                yield sprintf "match detect %s %s with Upper => true | _ => negb %s end"
                          (boolean negated) (kernelTree analog) (boolean mirrored),
                      "true" ]
    certify "mirrorDecisions" rows

// Compare the existing sign rules with the two character laws. Keep the
// result's diagonal convention in the comparison, including class changes.
let characterChecks () =
    let source = """let v = [1, 2, 3]
let a = method_for(v, v) <@> lambda(x, y) where anticomm(x, y) -> x - y |> compute
let s = method_for(v, v) <@> lambda(x, y) where comm(x, y) -> x * y |> compute
"""
    [ for l in ["a";"s"] do
        for r in ["a";"s"] do
            for op in ["+";"-";"*"] do
                let m = oneModule (sprintf "%slet z = %s %s %s\n" source l op r)
                let result = m.Bindings |> List.find (fun b -> b.Name = "z")
                let actual =
                    match stripUnits result.Type with
                    | ArrayElem a ->
                        match a.IndexTypes |> List.map _.Symmetry with
                        | [SymSymmetric] -> "Upper"
                        | [SymAntisymmetric] -> "StrictUpper"
                        | [SymNone;SymNone] -> "KeepDense"
                        | other -> failwithf "Unexpected shape %A" other
                    | other -> failwithf "Unexpected type %A" other
                let x,y = boolean (l="a"),boolean (r="a")
                let law =
                    if op="*" then sprintf "if xorb %s %s then StrictUpper else Upper" x y
                    else sprintf "if xorb %s %s then KeepDense else if %s then StrictUpper else Upper" x y x
                yield "(" + law + ")",actual ]
    |> certify "compilerCharacters"

// Independent finite oracles for the proposed operations, not compiler output.
let actionChecks () =
    proof.Add "From Stdlib Require Import ZArith."
    proof.Add "From Blade Require BladeIndexedAction BladeOrbitEmission BladeWrapMirror."
    proof.Add "Module IA := BladeIndexedAction. Module OE := BladeOrbitEmission. Module WM := BladeWrapMirror."
    let z v = sprintf "(%O)%%Z" v
    let start = [|2; -7; 11|]
    let swap (a:int[]) = [|a[1];a[0];a[2]|]
    let sign = Array.mapi (fun i x -> if i%2=1 then -x else x)
    let shift = Array.mapi (+)
    let ops = [ "IA.Reindex IA.exchange01",swap; "IA.Sign Nat.odd",sign; "IA.Offset Z.of_nat",shift ]
    let chains = [0..2] |> List.collect (words ops)
    let encode = listOf fst
    let run ops = List.fold (fun a (_,f) -> f a) start ops
    let q = sprintf "(fun k => nth k %s 0%%Z)" (listOf z start)
    [ for l in chains do
        for r in chains do
            yield sprintf "map (IA.apply_frame (IA.delta %s %s) (IA.execute %s %s)) [0;1;2]" (encode l) (encode r) (encode l) q,
                  listOf z (run r) ]
    |> certify "indexedWords"
    [ for l in chains do
        for r in chains do
            if List.forall (fun (name,_) -> name <> "IA.Sign Nat.odd") (l@r) then
                let a,b = run l,run r
                let expected = [for x in a do for y in b do yield x+y]
                yield sprintf "(let f := IA.delta %s %s in let buf := OE.generate 3 f (IA.execute %s %s) in flat_map (fun i => map (OE.access 3 f buf i) [0;1;2]) [0;1;2])" (encode l) (encode r) (encode l) q,
                      listOf z expected ]
    |> certify "packedReads"
    [ for width in [32;64] do
        let m = 1I <<< width
        let edges = [-m/2I;-1I;0I;1I;m/2I-1I]
        let table = sprintf "(fun k => nth k %s 0%%Z)" (listOf z edges)
        for neg in [false;true] do
            for expr,op in ["Add X Y",(+);"Sub X Y",(-);"Mul X Y",(*)] do
                let expected = [for x in edges do for y in edges do yield (op x (if neg then -y else y) % m + m) % m]
                yield sprintf "flat_map (fun i => map (WM.chosen %s %s (%s) %s i) (seq 0 5)) (seq 0 5)" (z m) (boolean neg) expr table,
                      listOf z expected ]
    |> certify "wrappedReads"

let main () =
    let coqc = fsi.CommandLineArgs |> Array.tryItem 1 |> Option.defaultValue "coqc"
    let tmp = Directory.CreateTempSubdirectory("BladeStructural")
    try
        sourceChecks tmp.FullName
        kernelChecks ()
        relativeActionChecks tmp.FullName
        mirrorChecks ()
        characterChecks ()
        actionChecks ()
        let file = Path.Combine(tmp.FullName,"BladeCompilerObservations.v")
        File.WriteAllLines(file, proof)
        let _, _ = successful (start coqc ["-Q"; __SOURCE_DIRECTORY__; "Blade";file])
        printfn "Rocq checked %d comparisons including the kernel pins" checks
    finally
        tmp.Delete(true)
main ()
