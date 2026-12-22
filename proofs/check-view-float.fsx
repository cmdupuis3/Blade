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
    let rec divisor (e:TypedExpr) =
        match (strip e).Kind with
        | TExprLit (LitFloat n) -> Some (string (BitConverter.DoubleToInt64Bits n), float32 n <> 0.0f)
        | TExprUnaryOp (OpNeg,u) -> divisor u |> Option.map (fun (k,b) -> "-" + k,b)
        | _ -> None
    let rec tree env (e:TypedExpr) =
        let child = tree env
        let binary op l r = sprintf "(D.%s %s %s)" op (child l) (child r)
        match (strip e).Kind with
        | TExprVar (_,id,_) when id = f.Params[0].VarId -> "D.A"
        | TExprVar (_,id,_) when id = f.Params[1].VarId -> "D.B"
        | TExprVar (_,id,_) ->
            match Map.tryFind id env with
            | Some v -> v
            | None -> sprintf "(D.Capture %d)" (token ("v" + string id))
        | TExprLit (LitFloat n) -> sprintf "(D.Lit %d)" (token (string (BitConverter.DoubleToInt64Bits n)))
        | TExprLet (_,id,v,t) -> tree (Map.add id (child v) env) t
        | TExprBlock (stmts,Some t) ->
            let bind names = function
                | TStmtLet b -> Map.add b.VarId (tree names b.Value) names
                | _ -> failwith "Unsupported block"
            tree (List.fold bind env stmts) t
        | TExprUnaryOp (OpNeg,u) -> sprintf "(D.Opp %s)" (child u)
        | TExprUnaryOp (OpMath "abs",u) -> sprintf "(D.Magnitude %s)" (child u)
        | TExprBinOp (Elementwise,OpAdd,l,r) -> binary "Plus" l r
        | TExprBinOp (Elementwise,OpSub,l,r) -> binary "Minus" l r
        | TExprBinOp (Elementwise,OpMul,l,r) -> binary "Times" l r
        | TExprBinOp (Elementwise,OpDiv,l,r) ->
            match divisor r with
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
        let typedKernels = kernels |> List.filter (fun k -> width = 64 || not (k.Contains "1.0e-50"))
        for withComm, bodies in [false,typedKernels; true,layouts] do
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

let run () =
    floats ()
    aliases ()
    let tmp = Directory.CreateTempSubdirectory("BladeViews")
    try
        let proof = ResizeArray<string>()
        proof.Add """From Stdlib Require Import List Bool.
From Blade Require Import BladeStructuralCalls.
From Blade Require BladeFloatDecision BladeViewAlias BladeStructuralAB.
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
Definition shares word := compareViews word word."""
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
