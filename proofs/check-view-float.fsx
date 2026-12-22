// Run against the Release assembly after building proofs/_CoqProject.
// No compiler instrumentation. Each row compares an observed decision with
// a computation reduced by Rocq. Errors include the source of the mismatch.
#r "../bin/Release/net10.0/Blade.dll"
open System
open System.IO
open System.Diagnostics
open System.Collections.Generic
open Blade.Ast
open Blade.Types
open Blade.IR
open Blade.TypedAst

let bindings source =
    let raw =
        match Blade.Parser.parseProgram source with
        | Ok p -> p
        | Error e -> failwithf "Parse error %A\n%s" e source
    match Blade.TypeCheck.typeCheck raw with
    | Error es -> failwith (String.concat "\n" (List.map Blade.TypeEnv.formatCompileError es))
    | Ok (p,_,_) ->
        p.Modules |> List.collect _.Decls
        |> List.choose (function TDeclLet b -> Some (b.Name,b) | _ -> None)
        |> Map.ofList

let shape (b:TypedBinding) =
    match stripUnits b.Type with
    | ArrayElem t ->
        match t.IndexTypes |> List.map _.Symmetry with
        | [SymSymmetric] -> "upper"
        | [SymWreath] -> "orbit"
        | [SymSymmetric; SymSymmetric] -> "product"
        | [SymAntisymmetric] -> "strict"
        | [SymNone; SymNone] -> "dense"
        | other -> failwithf "Unexpected index types %A" other
    | t -> failwithf "Expected pair layout, got %A" t

let rows = ResizeArray<string * string * string * string>()
let check group source term observed = rows.Add(group, source, term, observed)
let bit b = if b then "true" else "false"

// Project the actual typed body. Literal equality and variable equality
// retain distinct namespaces. A divisor's token includes its unary signs.
// The projection handles wrappers and local substitution independently.
let project (f:TypedLambdaInfo) =
    let tokens = Dictionary<string,int>()
    let token key =
        if not (tokens.ContainsKey key) then tokens.Add(key,tokens.Count)
        tokens[key]
    let rec strip (e:TypedExpr) =
        match e.Kind with
        | TExprCompute u | TExprPure u | TExprBlock ([], Some u) -> strip u
        | _ -> e
    let rec divisor env (e:TypedExpr) =
        match (strip e).Kind with
        | TExprLit (LitFloat n) -> Some (string (BitConverter.DoubleToInt64Bits n), float32 n <> 0.0f)
        | TExprUnaryOp (OpNeg,u) -> divisor env u |> Option.map (fun (k,b) -> "neg(" + k + ")",b)
        | TExprVar (_,id,_) -> Map.tryFind id env |> Option.bind snd
        | TExprLet (_,id,v,t) -> divisor (Map.add id ("",divisor env v) env) t
        | TExprBlock (stmts,Some t) ->
            let bind names = function
                | TStmtLet b -> Map.add b.VarId ("",divisor names b.Value) names
                | _ -> failwith "Unsupported divisor block"
            divisor (List.fold bind env stmts) t
        | _ -> None
    let rec tree env (e:TypedExpr) =
        let child = tree env
        let binary op l r = sprintf "(D.%s %s %s)" op (child l) (child r)
        match (strip e).Kind with
        | TExprVar (_,id,_) when id = f.Params[0].VarId -> "D.A"
        | TExprVar (_,id,_) when id = f.Params[1].VarId -> "D.B"
        | TExprVar (_,id,_) ->
            match Map.tryFind id env with
            | Some (v,_) -> v
            | None -> sprintf "(D.Capture %d)" (token ("v" + string id))
        | TExprLit (LitFloat n) -> sprintf "(D.Lit %d)" (token (string (BitConverter.DoubleToInt64Bits n)))
        | TExprLet (_,id,v,t) -> tree (Map.add id (child v, divisor env v) env) t
        | TExprBlock (stmts,Some t) ->
            let bind names = function
                | TStmtLet b -> Map.add b.VarId (tree names b.Value, divisor names b.Value) names
                | _ -> failwith "Unsupported block"
            tree (List.fold bind env stmts) t
        | TExprUnaryOp (OpNeg,u) -> sprintf "(D.Opp %s)" (child u)
        | TExprUnaryOp (OpMath "abs",u) -> sprintf "(D.Magnitude %s)" (child u)
        | TExprBinOp (Elementwise,OpAdd,l,r) -> binary "Plus" l r
        | TExprBinOp (Elementwise,OpSub,l,r) -> binary "Minus" l r
        | TExprBinOp (Elementwise,OpMul,l,r) -> binary "Times" l r
        | TExprBinOp (Elementwise,OpDiv,l,r) ->
            match divisor env r with
            | Some (k,b) -> sprintf "(D.Quot %s %d %s)" (child l) (token k) (bit b)
            | None -> "D.Outside"
        | _ -> failwithf "Unprojected node %A" e.Kind
    tree Map.empty f.Body

let floats () =
    let operands = ["a";"b";"-a";"abs(b)";"a+b";"b+a";"a-b";"a*b";"a/2.0";"h";"0.5"]
    let kernels =
        [ for x in operands do
            for y in operands do
                for op in ["+";"-";"*"] do yield sprintf "(%s) %s (%s)" x op y
          yield! ["a + -(-a)"; "a - (-a)"; "(a+b) + (b+a)"; "(a+b) - (b+a)"
                  "a / b"; "(a+b) / h"; "(a+b) / -2.0"; "(a+b) / 0.0"
                  "(a+b) * (a*b)"; "(a+b) * (a/b)"; "(a+b) * abs(a*b)"
                  "(a+b) * (1.0 + 2.0)"; "(a+b) * (1.0 + h)"
                  "(a+b) / 1.0e-50"; "(a+b) / 1.0e-20"; "(a+b) * (a*b + b*a)"
                  "(a+b) * (a / 2.0 * (b / 2.0))"; "(a+b) * (a / 2.0 * (b / 3.0))"
                  "(a+b) * (abs(a) * abs(b))"; "(-a + -b)"; "abs(a-b) * (a+b)"
                  "{ let c = a + b\n c * h }"] ]
    // These additionally pass through the real layout decision with comm
    // and a stable stored root, including both accepted and refused trees.
    let layouts = ["a+b"; "(a+b)*h"; "(a+b)*abs(a*b)"; "(a+b)/2.0"; "a*a+b*b"
                   "a*a*a+b*b*b"; "(a+b)+(b+a)"; "a*b"; "a+b+h"
                   "((a+1.0)+b)-1.0"; "(a+b)/h"; "-(-(a*h)) + -(-(b*h))"
                   "(a*h)*1.0 + (b*h)*1.0"; "(a-(-(a*h))) + (b-(-(b*h)))"]
    for width in [32;64] do
        let prefix = sprintf "type I = Idx<3>\nlet x: Array<Float%d like I> = [1.0, 2.0, 4.0]\nlet h: Float%d = 0.5\n" width width
        let locals =
            [ for rhs,term in ["2.0","(L.Literal 1 true)"; "0.0","(L.Literal 2 false)"
                               "h","L.Other"; "a","L.Other"; "a+b","L.Other"] do
                for useSite,ref in ["d","(L.Local 0)"; "-d","(L.Negative (L.Local 0))"; "s","(L.Local 1)"] do
                    let body = sprintf "{ let d: Float%d = %s\n let s = -d\n (a+b) / %s }" width rhs useSite
                    let env = sprintf "(L.bind (L.bind L.empty 0 %s) 1 (L.Negative (L.Local 0)))" term
                    yield body, sprintf "(L.project Nat.add %s (D.Plus D.A D.B) %s)" env ref ]
            |> Map.ofList
        let repeated =
            [ for depth in [0;1;2;3;4;8;16] do
                let nest f seed = List.fold (fun x _ -> f x) seed [1..depth]
                let value = nest (sprintf "-(%s)") "2.0"
                let rhs = nest (sprintf "(L.Negative %s)") "(L.Literal 1 true)"
                for viaAlias in [false;true] do
                    let alias,ref,links =
                        if viaAlias then "\n let t = -d","t","; (1,L.Negative (L.Local 0))"
                        else "","d",""
                    let body = sprintf "{ let d: Float%d = %s%s\n (a+b)*%s/%s }" width value alias ref ref
                    let spec = sprintf "reuse [(0,%s)%s] %d" rhs links (if viaAlias then 1 else 0)
                    yield body,spec ]
            |> Map.ofList
        let extra =
            [ sprintf "{ let d: Float%d = 2.0\n (a+b) / d }" width
              sprintf "{ let d: Float%d = 2.0\n (a+b)*(a/d*(b/2.0)) }" width
              sprintf "{ let d: Float%d = 2.0\n (a+b)*(a/d*(b/3.0)) }" width
              sprintf "{ let d: Float%d = 2.0\n (a+b)*(a/d*(b/ -(-d))) }" width ]
        let typedKernels = kernels @ extra @ List.ofSeq locals.Keys |> List.filter (fun k -> width = 64 || not (k.Contains "1.0e-50"))
        // A parameter as divisor contradicts comm. Exercise that case only
        // through the law query, before a comm declaration would be refused.
        let localLayouts = locals.Keys |> Seq.filter (fun k -> not (k.Contains " = a\n")) |> List.ofSeq
        for withComm, bodies in [false,typedKernels; true,layouts @ [extra.Head] @ localLayouts @ List.ofSeq repeated.Keys] do
            let clause = if withComm then " where comm(a,b)" else ""
            for batch in List.chunkBySize 32 bodies do
                let source =
                    batch |> List.mapi (fun i e ->
                        sprintf "let r%d = method_for(x,-x) <@> lambda(a,b)%s -> %s |> compute\n" i clause e)
                    |> String.concat ""
                let bs = bindings (prefix + source)
                for i,e in List.indexed batch do
                    let b = bs["r" + string i]
                    let f =
                        match b.Value.Kind with
                        | TExprCompute {Kind=TExprApply {Kernel={Kind=TExprLambda f}}} -> f
                        | _ -> failwithf "Missing kernel %s" e
                    let expr = project f
                    let arg id = f.Params |> List.tryFind (fun p -> p.VarId = id) |> Option.map _.Type
                    let law = Blade.Deduce.floatPairLaw id arg f.Params[0].VarId f.Params[1].VarId f.Body
                    let actual =
                        match law with
                        | None -> "(@None (bool * option bool * bool))"
                        | Some v ->
                            let parity =
                                match v.JointSign with
                                | Blade.Deduce.SOdd -> "Some true"
                                | Blade.Deduce.SEven -> "Some false"
                                | Blade.Deduce.SUnknown -> "None"
                            sprintf "Some (%s,%s,%s)" (bit v.Commutes) parity (bit v.DiagonalZero)
                    let label = sprintf "Float%d %s" width e
                    check "floatLaw" label ("D.inspect " + expr) actual
                    match Map.tryFind e locals with
                    | Some projected when not withComm -> check "localDivisor" label ("D.inspect " + projected) actual
                    | _ -> ()
                    match Map.tryFind e repeated with
                    | Some spec -> check "repeatedLiteral" label ("D.inspect (" + spec + ")") actual
                    | None -> ()
                    if withComm then check "floatLayout" label ("D.strict " + expr) (bit (shape b = "strict"))

let aliases () =
    let header = """type I = Idx<2>
let Q: Array<Float64 like I,I> = [[1.0,2.0],[3.0,4.0]]
function f(x: T^2, y: T^2) where comm(x,y) =
    method_for(x,y) <@> lambda(a,b) where comm(a,b) -> prodsum(a,b) |> compute
"""
    let forms = ["-(-Q)","[Neg;Neg]","Q"; "-Q","[Neg]","-Q"
                 "transpose(Q,[0,1])","[Swap 0 1]","transpose(Q,[0,1])"
                 "-transpose(Q,[0,1])","[Swap 0 1;Neg]","-transpose(Q,[0,1])"]
    for view,word,original in forms do
        for depth in [0;1;2;4] do
            let lets = [for i in 1..depth -> sprintf "let v%d = v%d\n" i (i-1)] |> String.concat ""
            let v = sprintf "v%d" depth
            let tests =
                [original,v,"[]"; original,"-(-" + v + ")","[Neg;Neg]"
                 original,"transpose(transpose(" + v + ",[0,1]),[0,1])","[Swap 0 1;Swap 0 1]"
                 original,"transpose(" + v + ",[0,1])","[Swap 0 1]"]
            let src = tests |> List.mapi (fun i (l,r,_) -> sprintf "let p%d = f(%s,%s)\n" i l r) |> String.concat ""
            let bs = bindings (header + "let v0 = " + view + "\n" + lets + src)
            let links = [for i in 1..depth -> sprintf "V.Link %d true []" i] |> String.concat ";"
            for i,(l,r,suffix) in List.indexed tests do
                let term = sprintf "shares %s [%s] %s" word links suffix
                check "aliasCall" (sprintf "%s depth %d f(%s,%s)" view depth l r) term (bit (shape bs["p"+string i] = "upper"))
    // Alternate copies with actual swaps and a negation, then compare with
    // another spelling of the same view and with the untransformed root.
    let mixedSource = """let v0 = transpose(Q,[0,1])
let v1 = v0
let v2 = -v1
let v3 = v2
let v4 = transpose(v3,[0,1])
let v5 = v4
let p = f(-Q,v5)
let q = f(Q,v5)
"""
    let mixed = bindings (header + mixedSource)
    let mixedLinks = "[V.Link 1 true [Swap 0 1];V.Link 2 true [];V.Link 3 true [Neg];V.Link 4 true [];V.Link 5 true [Swap 0 1];V.Link 6 true []]"
    for name,word in ["p","[Neg]";"q","[]"] do
        check "aliasMixed" name (sprintf "compareViews %s [] %s []" word mixedLinks) (bit (shape mixed[name] = "upper"))
    for decl,tail in ["let mut B = C",""; "let B: Array<Float64 like I,I> = C",""; "let B = C","B(0,0) = 7.0\n"] do
        let bs = bindings (header + "let C = -(-Q)\n" + decl + "\nlet p = f(Q,B)\n" + tail)
        check "aliasGuard" decl "shares [Neg;Neg] [V.Link 1 false []] []" (bit (shape bs["p"] = "upper"))

let erasedViews () =
    let header = """type S = SymIdx<2,3>
let Q: Array<Int64 like S> = [[2,5,9],[3,7],[11]]
let C = Q
let static one = 1
let K = lambda(a,b) where comm(a,b) -> a*b
"""
    let forms =
        ["C","[]"
         "transpose(C,[0,1])","[E.exchange Sym]"
         "replicate(one,C)","[E.replicate 1]"
         "replicate(2-1,transpose(replicate(1,C),[0,1]))","[E.replicate 1; E.exchange Sym; E.replicate 1]"]
    for form,steps in forms do
        for decl,tail,stable in ["let T","",true; "let mut T","",false; "let T: Array<Int64 like S>","",false
                                 "let T","T(0,1) = 42\n",false] do
            let src = sprintf "%s%s = %s\nlet p = method_for(C,%s) <@> K |> compute\nlet q = method_for(C,T) <@> K |> compute\n%s" header decl form form tail
            let bs = bindings src
            for name,admit in ["p",true; "q",stable] do
                let term = sprintf "shares [] [E.checked_link 1 %s %s] []" (bit admit) steps
                check "erasedView" (sprintf "%s %s %s %s" form decl tail name) term (bit (shape bs[name] = "orbit"))

    // leaves(T) returns a TExprVar with a different index type. Wrapping
    // it in an identity cannot turn that retyping into a bare variable.
    let retyped = bindings """let static tree = [2,0,0]
type Tree = TreeIdx<tree>
let T: Array<Float64 like Tree> = [1.0,2.0]
let P = leaves(T)
let K = lambda(a,b) where comm(a,b) -> a*b
function f(x: T^1, y: T^1) where comm(x,y) =
    method_for(x,y) <@> lambda(a,b) where comm(a,b) -> a*b |> compute
let direct = method_for(leaves(T),replicate(1,leaves(T))) <@> K |> compute
let named = method_for(P,replicate(1,P)) <@> K |> compute
let packed = method_for((leaves(T),replicate(1,leaves(T)))) <@> K |> compute
let called = f(leaves(T),replicate(1,leaves(T)))
let namedPack = method_for((P,replicate(1,P))) <@> K |> compute
let namedCall = f(P,replicate(1,P))
let neg = method_for(-leaves(T),-leaves(T)) <@> K |> compute
let v: Array<Float64 like Idx<2>> = [1.0,2.0]
let negNamed = method_for(-v,-replicate(1,v)) <@> K |> compute
"""
    for name,steps in ["direct","[E.Boundary; E.replicate 1]"; "named","[E.replicate 1]"] do
        check "erasedBoundary" name (sprintf "shares [] [E.checked_link 1 true %s] []" steps)
            (bit (shape retyped[name] = "upper"))

    for name in ["direct";"packed";"called";"named";"namedPack";"namedCall";"neg";"negNamed"] do
        let start = if name.StartsWith("named") || name = "negNamed" then "[]" else "[E.Boundary]"
        let suffix = if name.StartsWith("neg") then "[E.Keep Neg]" else "[E.Pass]"
        let spec = sprintf "pair %s %s" start suffix
        check "provenance" name spec (bit (shape retyped[name] = "upper"))

// Compare all four positions. Two unnamed retypings must stay distinct,
// even in a call that specializes because two other positions do share.
let partitions dir =
    let header = """let static tree = [2,0,0]
type Tree = TreeIdx<tree>
let T: Array<Float64 like Tree> = [1.0,2.0]
let P = leaves(T)
function four(w: T^1, x: T^1, y: T^1, z: T^1) where comm(w,x,y,z) =
    method_for(w,x,y,z) <@> lambda(a,b,c,d) where comm(a,b,c,d) -> a*b*c*d |> compute
"""
    let cases = ["nnrr";"rrnn";"nrnr";"nnnn"]
    let args (pattern:string) =
        pattern |> Seq.mapi (fun i c ->
            let a = if c = 'n' then "P" else "leaves(T)"
            if i%2 = 0 then a else sprintf "replicate(1,%s)" a) |> String.concat ","
    let spec (pattern:string) =
        pattern |> Seq.map (fun c -> if c = 'n' then "plain" else "retyped")
        |> String.concat " " |> sprintf "fourLabels %s"
    let calls = cases |> List.mapi (fun i pat -> sprintf "let p%d = four(%s)\n" i (args pat)) |> String.concat ""
    let path = Path.Combine(dir,"Partitions.blade")
    File.WriteAllText(path,header + calls)
    let psi = ProcessStartInfo("dotnet",UseShellExecute=false,RedirectStandardOutput=true,RedirectStandardError=true)
    for a in [typeof<ArrayIdentity>.Assembly.Location;"plan";path] do psi.ArgumentList.Add a
    use p = Process.Start psi
    let output = p.StandardOutput.ReadToEndAsync()
    let errors = p.StandardError.ReadToEndAsync()
    p.WaitForExit()
    if p.ExitCode <> 0 then failwith (output.Result + errors.Result)
    let labels =
        Text.RegularExpressions.Regex.Matches(output.Result + errors.Result,@"applied \[partition \[([0-9,]+)\] of \(w, x, y, z\)")
        |> Seq.map (fun m -> "[" + m.Groups[1].Value.Replace(',', ';') + "]") |> Seq.toList
    List.iter2 (fun pat result -> check "callClasses" pat (spec pat) result) cases labels
    for pat in cases do
        for pack in [false;true] do
            let operands = if pack then "(" + args pat + ")" else args pat
            let src = sprintf "let q = method_for(%s) <@> lambda(a,b,c,d) where comm(a,b,c,d) -> a*b*c*d |> compute\n" operands
            let bs = bindings (header + src)
            match bs["q"].Value.Kind with
            | TExprCompute { Kind = TExprApply info } ->
                let reps = ResizeArray<ArrayIdentity>()
                let number id =
                    match Seq.tryFindIndex (sameIdentity id) reps with
                    | Some i -> string i
                    | None ->
                        reps.Add id
                        string (reps.Count - 1)
                let actual = info.Identities |> List.map number |> String.concat ";"
                check "loopClasses" operands (spec pat) ("[" + actual + "]")
            | _ -> failwithf "Missing loop %s" src

let run () =
    floats ()
    erasedViews ()
    aliases ()
    let tmp = Directory.CreateTempSubdirectory("BladeViews")
    try
        partitions tmp.FullName
        let proof = ResizeArray<string>()
        proof.Add """From Stdlib Require Import List Bool.
From Blade Require Import BladeStructuralCalls BladeSharedTransform.
From Blade Require BladeFloatDecision BladeViewAlias BladeStructuralAB BladeLiteralDivisor BladeErasedViews.
From Blade Require BladeTypedProvenance BladeLiteralUses.
Module P := BladeTypedProvenance.
Module U := BladeLiteralUses.
Module L := BladeLiteralDivisor.
Module E := BladeErasedViews.
Import ListNotations.
Module D := BladeFloatDecision.
Module V := BladeViewAlias.
Module S := BladeStructuralAB.
Definition compareViews expected word links suffix :=
  let base := S.Input (Base (VariableRoot 0)) 0 in
  match V.resolve (base word) links with
  | Some y => S.same 2 (base expected) (V.extend y suffix)
  | None => false
  end.
Definition shares word := compareViews word word.
Definition pair start suffix :=
  let x := Some (S.Input (Base (VariableRoot 0)) 0 []) in
  let p := P.checked x start in
  P.shares 1 (P.checked p suffix) (P.checked p (E.Pass :: suffix)).
Definition plain := P.Leaf (Some (S.Input (Base (VariableRoot 0)) 0 [])) [].
Definition retyped := P.Leaf (Some (S.Input (Base (VariableRoot 0)) 0 [])) [E.Boundary].
Definition fourLabels a b c d :=
  S.labels 1 (P.splice (P.Join (P.Join a b) (P.Join c d)) []).
Definition reuse bs n :=
  let d := L.Local n in
  U.project Nat.add (U.collect L.empty bs)
    (U.Divide (U.Binary D.Times (U.Fixed (D.Plus D.A D.B)) (U.Read d)) d)."""
        for i,(group,source,term,result) in Seq.indexed rows do
            proof.Add(sprintf "Example %s%d : %s = %s. Proof. vm_compute. reflexivity. Qed." group i term result)
        let file = Path.Combine(tmp.FullName,"ObservedViews.v")
        File.WriteAllLines(file,proof)
        let exe = fsi.CommandLineArgs |> Array.tryItem 1 |> Option.defaultValue "coqc"
        let psi = ProcessStartInfo(exe,UseShellExecute=false, RedirectStandardError=true)
        for a in ["-Q";__SOURCE_DIRECTORY__;"Blade";file] do psi.ArgumentList.Add a
        use p = Process.Start psi
        let error = p.StandardError.ReadToEnd()
        p.WaitForExit()
        if p.ExitCode <> 0 then
            let m = Text.RegularExpressions.Regex.Match(error,@"line (\d+)")
            if m.Success then
                let i = int m.Groups[1].Value - (proof[0].Split('\n').Length + 1)
                if i >= 0 && i < rows.Count then printfn "Mismatch %A" rows[i]
            failwith error
        for group,n in Seq.countBy (fun (g,_,_,_) -> g) rows do printfn "%s %d" group n
        printfn "Rocq checked %d compiler observations" rows.Count
    finally
        tmp.Delete true
run ()
