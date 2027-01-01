// The PROGRAM GENERATOR (review card T1): seeded, well-typed programs whose
// values the generator KNOWS, run on every lane. tests/BorrowGen.fs covers one
// class (writes around uncomputed values, two readings of the interpreter);
// this one covers guards, choices, structs, functions as values, ordinary
// everyday programs, symmetric, filtered and ragged arrays as values, and
// recurrences.
//
// THE MODEL. Every generated expression carries, beside its text, a function
// that computes its value from the values of the names in scope. So a program
// has three or more opinions on each binding: the model's, the interpreter's,
// the compiled C++ lane's and the LLVM lane's. The model is the one that sees a
// fault the lanes SHARE (the type checker, the lowering, a common optimizer
// pass), which no lane-against-lane comparison can. Numbers are small whole
// numbers (the everyday class also divides), so no order of a fold and no
// contraction moves a digit beyond the comparison's 1e-9; a program that leaves
// the exact range of the narrowest type is thrown away and counted.
//
// THE SHRINKER. An expression also carries the smaller expressions of its type
// that may stand in its place, so a finding is cut down three ways: whole
// statements, statements inside a function body, and parts of an expression.
// A finding is saved with `// EXPECT:` pins from the model: it can be moved into
// tests/corpus/ as it is.
//
// `blade test program-gen [<class>...] [--seed N] [--count K] [--only P]
//  [--lanes interp,cpp,llvm,repro,nogates] [--out <dir>] [--emit] [--refusals]`
//
// Program k of seed N comes from its own Random(N, k), so one program can be
// repeated alone (`--only k`). Without a class, k picks one in turn. `--emit`
// writes the programs and runs nothing. Verdicts, worst first:
//   COMPILER-BUG  a lane stops with an internal error, or g++ / clang rejects
//                 the generated code (BL9001, BL9002);
//   MISMATCH      a lane prints another value than the model, or fails;
//   PRINT-SET     a lane omits, adds or repeats a binding;
//   refused       the front end refuses the program: counted by code, since the
//                 generator does not know every rule. `--refusals` shrinks and
//                 prints each one: a refusal of a right program is a finding too.
// The first three fail the block.
module Blade.Tests.ProgramGen

open System
open System.IO
open System.Text
open System.Text.RegularExpressions
open Blade
open Blade.IR
open Blade.Build
open Blade.Interp
open Blade.Tests.TestHarness
open Blade.Tests.Runner

// ---------------------------------------------------------------------------
// Types and values
// ---------------------------------------------------------------------------

/// The types the generator writes.
type Ty =
    /// Float64, Float32, Int64, Int32.
    | Num of string
    | Boolean
    /// The axes' names, outermost first, and the cell type.
    | Arr of string list * Ty
    | Struct of string
    | Tuple of Ty list
    /// Float64 -> Float64, the one function type passed around.
    | Fn
    /// The sum type `Reading`.
    | Reading
    /// A Float64 array over a symmetric pair of `J` axes, or an antisymmetric one.
    | Packed of anti: bool
    /// The Float64 cells of an array over `I` where the named mask holds.
    | Kept of mask: string
    /// Float64 rows of several lengths, all arrays of one name with the same lengths.
    | Ragged of rows: string
    /// One number for each of those rows.
    | PerRow of rows: string

type Value =
    | F of float
    | I of int64
    | B of bool
    | Text of string
    | A of Value[]
    | R of string * (string * Value) list
    | T of Value list
    | Func of (Value list -> Value)
    | Case of string * Value option
    /// A symmetric or antisymmetric matrix, held whole; the stored triangle prints.
    | Tri of anti: bool * Value[][]

type Env = Map<string, Value ref>

/// The program leaves the range the model is exact in.
exception OutOfRange

let private f64 = Num "Float64"
let private f32 = Num "Float32"
let private i64 = Num "Int64"
let private i32 = Num "Int32"

let private extentOf (axis: string) = if axis = "I" then 5 else 3

let private isFloat ty = match ty with Num s -> s.StartsWith "Float" | _ -> false
let private isNum ty = match ty with Num _ -> true | _ -> false

let rec private tyText (ty: Ty) : string =
    match ty with
    | Num s -> s
    | Boolean -> "Bool"
    | Arr (axes, el) -> $"""Array<{tyText el} like {String.concat ", " axes}>"""
    | Struct n -> n
    | Tuple ts -> "(" + (ts |> List.map tyText |> String.concat ", ") + ")"
    | Fn -> "Float64 -> Float64"
    | Reading -> "Reading"
    | Packed anti -> $"""Array<Float64 like {(if anti then "AntisymIdx" else "SymIdx")}<2, J>>"""
    | Kept _ | Ragged _ | PerRow _ -> raise OutOfRange // (nothing writes these types down)

/// The fields of the generator's structs, in declaration order.
let private fieldsOf (name: string) : (string * Ty) list =
    match name with
    | "Pt" -> [ "x", f64; "y", f64; "n", i64 ]
    | "Rec" -> [ "w", f64; "xs", Arr ([ "I" ], f64); "p", Struct "Pt" ]
    | "Flag" -> [ "on", Boolean; "v", f32; "k", i32 ]
    | _ -> [ "f", Fn; "k", f64 ] // Op

/// The declarations every program may use; `render` keeps those it does.
let private prelude : (string * string) list =
    [ "meters", "Unit meters"
      "seconds", "Unit seconds"
      "I", "type I = Idx<5>"
      "J", "type J = Idx<3>"
      "Pt", "struct Pt { x: Float64, y: Float64, n: Int64 }"
      "Rec", "struct Rec { w: Float64, xs: Array<Float64 like I>, p: Pt }"
      "Flag", "struct Flag { on: Bool, v: Float32, k: Int32 }"
      "Op", "struct Op { f: Float64 -> Float64, k: Float64 }"
      "Reading", "type Reading = Valid : Float64 | Both : (Float64, Int64) | Missing" ]

let rec private zeroOf (ty: Ty) : Value =
    match ty with
    | Num _ when isFloat ty -> F 0.0
    | Num _ -> I 0L
    | Boolean -> B false
    | Arr (axis :: rest, el) -> A (Array.init (extentOf axis) (fun _ -> zeroOf (if rest.IsEmpty then el else Arr (rest, el))))
    | Tuple ts -> T (List.map zeroOf ts)
    | Struct n -> R (n, fieldsOf n |> List.map (fun (f, t) -> (f, zeroOf t)))
    | Packed anti -> Tri (anti, Array.init 3 (fun _ -> Array.create 3 (F 0.0)))
    | Arr ([], _) | Fn | Reading | Kept _ | Ragged _ | PerRow _ -> raise OutOfRange

let private checkRange (v: Value) : Value =
    match v with
    | F x when not (abs x < 1.0e6) -> raise OutOfRange
    | I x when abs x >= 1000000L -> raise OutOfRange
    | _ -> v

let private asF v = match v with F x -> x | I x -> float x | B b -> (if b then 1.0 else 0.0) | _ -> raise OutOfRange
let private asI v = match v with I x -> x | B b -> (if b then 1L else 0L) | F x -> int64 x | _ -> raise OutOfRange
let private asB v = match v with B b -> b | _ -> raise OutOfRange
let private asA v = match v with A xs -> xs | _ -> raise OutOfRange
let private asFn v = match v with Func f -> f | _ -> raise OutOfRange
let private field (name: string) v = match v with R (_, fs) -> fs |> List.find (fst >> (=) name) |> snd | _ -> raise OutOfRange
let private withField (name: string) (x: Value) v =
    match v with
    | R (n, fs) -> R (n, fs |> List.map (fun (f, old) -> (f, (if f = name then x else old))))
    | _ -> raise OutOfRange

let private isZero v = match v with F x when x <> 0.0 && abs x < 1.0e-9 -> raise OutOfRange | F x -> x = 0.0 | I x -> x = 0L | B b -> not b | _ -> raise OutOfRange

let private asTri v = match v with Tri (_, rows) -> rows | _ -> raise OutOfRange

let rec private mapCells (f: Value -> Value) v = match v with A xs -> A (Array.map (mapCells f) xs) | x -> f x
let rec private map2Cells (f: Value -> Value -> Value) a b =
    match a, b with
    | A xs, A ys -> A (Array.map2 (map2Cells f) xs ys)
    | A xs, y -> A (xs |> Array.map (fun x -> map2Cells f x y))
    | x, A ys -> A (ys |> Array.map (fun y -> map2Cells f x y))
    | x, y -> f x y

let private arith (op: string) (a: Value) (b: Value) : Value =
    match a, b, op with
    | F x, F y, "+" -> F (x + y)
    | F x, F y, "-" -> F (x - y)
    | F x, F y, "*" -> F (x * y)
    | F x, F y, "/" -> F (x / y)
    | I x, I y, "+" -> I (x + y)
    | I x, I y, "-" -> I (x - y)
    | I x, I y, "*" -> I (x * y)
    | I x, I y, "/" -> I (x / y)
    | I x, I y, "%" -> I (x % y)
    | _ -> raise OutOfRange
    |> checkRange

let private compare (op: string) (a: Value) (b: Value) : Value =
    let c =
        match a, b with
        // a value a division rounded: another order of the operations may land
        // on the other side of a near neighbour
        | F x, F y when abs (x - y) < 1.0e-9 && (x <> Math.Floor x || y <> Math.Floor y) -> raise OutOfRange
        | F x, F y -> compare x y
        | I x, I y -> compare x y | _ -> raise OutOfRange
    B (match op with ">" -> c > 0 | "<" -> c < 0 | ">=" -> c >= 0 | "<=" -> c <= 0 | "==" -> c = 0 | _ -> c <> 0)

let private sumOf (v: Value) : Value =
    asA v |> Array.reduce (arith "+")

/// A value in the test form of the printer (`--print-form test`). None: the
/// test form prints no line for it.
let rec private printed (v: Value) : string option =
    match v with
    | F x ->
        let s = (if x = 0.0 then 0.0 else x).ToString("G15", Globalization.CultureInfo.InvariantCulture)
        Some (if s.Contains '.' || s.Contains 'E' then s else s + ".0")
    | I x -> Some (string x)
    | B b -> Some (if b then "true" else "false")
    | Text s -> Some s
    | A xs -> all xs |> Option.map (fun ps -> "[" + String.concat ", " ps + "]")
    | T xs -> all xs |> Option.map (fun ps -> "(" + String.concat ", " ps + ")")
    | R (n, fs) ->
        all (List.map snd fs)
        |> Option.map (fun ps -> n + " { " + (List.map2 (fun (f, _) p -> $"{f} = {p}") fs ps |> String.concat ", ") + " }")
    | Tri (anti, rows) ->
        printed (A (rows |> Array.mapi (fun i row -> A (Array.skip (if anti then i + 1 else i) row))))
    | Func _ | Case _ -> None
and private all (xs: Value seq) : string list option =
    let ps = xs |> Seq.map printed |> List.ofSeq
    if List.forall Option.isSome ps then Some (List.choose id ps) else None

// ---------------------------------------------------------------------------
// Expressions, statements, and what may stand in their place
// ---------------------------------------------------------------------------

/// An expression: its text, its value, and the smaller expressions of the same
/// type a shrink may put in its place.
type Expr =
    { Ty: Ty
      Text: string
      /// A bare number, which takes its width from the operand beside it
      /// (`Text` states the width).
      Literal: string option
      /// An array nothing has computed yet: it cannot be an arm of an `if`.
      Waiting: bool
      Eval: Env -> Value
      Smaller: Lazy<Expr seq> }

/// A statement: its lines, its effect on the names in scope, whether its names
/// print, and the smaller statements that may stand in its place.
type Stmt =
    { Lines: string list
      Run: Env -> Env
      Names: string list
      /// An uncomputed top-level binding to observe after its generated uses.
      WaitingName: string option
      Reduced: Lazy<Stmt seq> }

let private leaf (ty: Ty) (text: string) (eval: Env -> Value) : Expr =
    { Ty = ty; Text = text; Literal = None; Waiting = false; Eval = eval; Smaller = lazy Seq.empty }

/// A number, spelled bare beside a typed operand and with its width elsewhere.
let private number (ty: Ty) (n: int) : Expr =
    let bare = if isFloat ty then $"%d{n}.0" else string n
    { leaf ty $"{tyText ty}({bare})" (fun _ -> if isFloat ty then F (float n) else I (int64 n)) with Literal = Some bare }

/// An expression over parts: the parts of its own type may replace it, and
/// each part may be replaced by a smaller one.
let rec private node (ty: Ty) (kids: Expr list) (build: Expr list -> string * bool * (Env -> Value)) : Expr =
    let (text, waiting, eval) = build kids
    { Ty = ty
      Text = text
      Literal = None
      Waiting = waiting
      Eval = eval
      Smaller =
        lazy (seq {
            for k in kids do
                if k.Ty = ty then yield k
            if isNum ty then yield number ty 1
            for i in 0 .. kids.Length - 1 do
                for smaller in kids[i].Smaller.Value do
                    if smaller.Waiting = kids[i].Waiting || not smaller.Waiting then
                        yield node ty (kids |> List.mapi (fun j k -> if i = j then smaller else k)) build
        }) }

/// An operand beside a typed one: a literal stands bare.
let private beside (e: Expr) : string = e.Literal |> Option.defaultValue e.Text

let private bind (name: string) (v: Value) (env: Env) : Env = Map.add name (ref v) env

/// `let x = e` in one of its spellings: `make e` gives the lines.
let rec private letBinding (deferred: bool) (name: string) (make: Expr -> string list) (e: Expr) : Stmt =
    { Lines = make e
      Run = fun env -> bind name (e.Eval env) env
      Names = [ name ]
      WaitingName = if deferred && e.Waiting then Some name else None
      Reduced = lazy (e.Smaller.Value |> Seq.filter (fun s -> not s.Waiting || e.Waiting) |> Seq.map (letBinding deferred name make)) }

let private letOf name make e = letBinding false name make e

/// A statement over an expression that names nothing (an assignment).
let rec private effectOf (lines: Expr -> string list) (effect: Env -> Value -> unit) (e: Expr) : Stmt =
    { Lines = lines e
      Run = fun env -> effect env (e.Eval env); env
      Names = []
      WaitingName = None
      Reduced = lazy (e.Smaller.Value |> Seq.filter (fun s -> not s.Waiting) |> Seq.map (effectOf lines effect)) }

/// A statement that is one fixed text over the names in scope.
let private fixedStmt (names: string list) (lines: string list) (run: Env -> Env) : Stmt =
    { Lines = lines; Run = run; Names = names; WaitingName = None; Reduced = lazy Seq.empty }

/// Every list one element shorter, then every list with one element reduced.
let private shorter (stmts: Stmt list) : Stmt list seq =
    seq {
        for i in stmts.Length - 1 .. -1 .. 0 do yield List.removeAt i stmts
        for i in 0 .. stmts.Length - 1 do
            for s in stmts[i].Reduced.Value do yield List.updateAt i s stmts
    }

let private runAll (stmts: Stmt list) (env: Env) : Env = stmts |> List.fold (fun env s -> s.Run env) env

let private indent (lines: string list) = lines |> List.map (fun l -> "    " + l)

/// `function name(params) -> ty = { body; result }`, or on one line when the
/// body is empty.
let rec private functionOf (name: string) (parameters: (string * Ty) list) (body: Stmt list) (result: Expr) : Stmt =
    let ps = parameters |> List.map (fun (p, t) -> $"{p}: {tyText t}") |> String.concat ", "
    let head = $"function {name}({ps}) -> {tyText result.Ty} = "
    { Lines =
        (if body.IsEmpty then [ head + result.Text ]
         else [ head + "{" ] @ indent (body |> List.collect _.Lines) @ [ "    " + result.Text; "}" ])
      Run =
        fun env ->
            let f (args: Value list) =
                let inner = List.fold2 (fun e (p, _) a -> bind p a e) env parameters args
                result.Eval (runAll body inner)
            bind name (Func f) env
      Names = []
      WaitingName = None
      Reduced =
        lazy (seq {
            for b in shorter body do yield functionOf name parameters b result
            for r in result.Smaller.Value do yield functionOf name parameters body r
        }) }

/// `let name: ty = { body; result }`.
let rec private blockOf (name: string) (body: Stmt list) (result: Expr) : Stmt =
    { Lines = [ $"let {name}: {tyText result.Ty} = {{" ] @ indent (body |> List.collect _.Lines) @ [ "    " + result.Text; "}" ]
      Run = fun env -> bind name (result.Eval (runAll body env)) env
      Names = [ name ]
      WaitingName = None
      Reduced =
        lazy (seq {
            for b in shorter body do yield blockOf name b result
            for r in result.Smaller.Value do yield blockOf name body r
        }) }

// ---------------------------------------------------------------------------
// The grammar
// ---------------------------------------------------------------------------

/// The classes, in the order the programs take them.
let classes = [ "guards"; "choices"; "structs"; "functions"; "everyday"; "symmetric"; "filtered"; "ragged"; "recurrences" ]

/// A name in scope.
type private Var =
    { Name: string
      Type: Ty
      Waits: bool
      Assignable: bool }

/// A function in scope: its name, parameters and result.
type private Callee = { FnName: string; Params: Ty list; Result: Ty }

type private Scope =
    { Rng: Random
      Class: string
      Vars: Var list
      Callees: Callee list
      /// The next free number of a generated name, shared by the whole program.
      Next: int ref
      /// Assignable names an uncomputed value may read: a write is BL4005.
      Locked: Set<string>
      /// Inside a function, a block or a kernel.
      Inside: bool }

let private fresh (s: Scope) (prefix: string) : string =
    s.Next.Value <- s.Next.Value + 1
    $"{prefix}{s.Next.Value}"

let private pick (rng: Random) (xs: 'a list) : 'a = xs[rng.Next xs.Length]

/// One of the weighted choices whose weight is positive.
let private weighted (rng: Random) (xs: (int * (unit -> 'a)) list) : 'a =
    let xs = xs |> List.filter (fun (w, _) -> w > 0)
    let mutable roll = rng.Next(List.sumBy fst xs)
    let mutable chosen = None
    for (w, make) in xs do
        if chosen.IsNone then
            if roll < w then chosen <- Some make else roll <- roll - w
    match chosen with
    | Some make -> make ()
    | None -> snd xs[0] ()

let private varsOf (s: Scope) (ty: Ty) = s.Vars |> List.filter (fun v -> v.Type = ty)

let private useVar (v: Var) : Expr =
    { leaf v.Type v.Name (fun env -> env[v.Name].Value) with Waiting = v.Waits }

let private withVar (name: string) (ty: Ty) (waits: bool) (s: Scope) : Scope =
    { s with Vars = s.Vars @ [ { Name = name; Type = ty; Waits = waits; Assignable = false } ] }

/// `e` with its cells computed, where an uncomputed value may not stand.
let private computed (e: Expr) : Expr =
    if e.Waiting then node e.Ty [ e ] (fun ks -> ($"({ks[0].Text} |> compute)", false, ks[0].Eval)) else e

/// The weight `inClass` for a program of class `cls`, `other` elsewhere.
let private weigh (s: Scope) (cls: string) (inClass: int) (other: int) = if s.Class = cls then inClass else other

let private smallNumber (s: Scope) (ty: Ty) : Expr = number ty (s.Rng.Next(0, 5))

/// An operand with a type of its own: a bare literal gets one.
let private typed (e: Expr) : Expr = { e with Literal = None }

let rec private gen (s: Scope) (ty: Ty) (depth: int) : Expr =
    let rng = s.Rng
    let vars = varsOf s ty
    let varOr (other: unit -> Expr) = if vars.IsEmpty then other () else useVar (pick rng vars)
    let sub (t: Ty) = gen s t (depth - 1)
    let calls = s.Callees |> List.filter (fun c -> c.Result = ty)
    let call () =
        let c = pick rng calls
        node ty (c.Params |> List.map (fun t -> if (match t with Arr _ -> true | _ -> false) then sub t else gen s t (min depth 1)))
            (fun ks ->
                ($"""{c.FnName}({ks |> List.map _.Text |> String.concat ", "})""", false,
                 fun env -> asFn env[c.FnName].Value (ks |> List.map (fun k -> k.Eval env))))
    let guarded () =
        node ty [ sub Boolean; sub ty ] (fun ks ->
            ($"guard({ks[0].Text}, {ks[1].Text})", (match ty with Arr _ -> true | _ -> false),
             fun env -> if asB (ks[0].Eval env) then ks[1].Eval env else zeroOf ty))
    let choice () =
        node ty [ typed (sub ty); typed (sub ty) ] (fun ks ->
            ($"({ks[0].Text} <|> {ks[1].Text})", (match ty with Arr _ -> true | _ -> false),
             fun env -> map2Cells (fun a b -> if isZero a then b else a) (ks[0].Eval env) (ks[1].Eval env)))
    // an arm of an `if` or a `match`: an array is a stored one inside a function (BL6002)
    let arm (s: Scope) (d: int) =
        match ty with
        | Arr _ when s.Inside ->
            (match s.Vars |> List.filter (fun v -> v.Type = ty && not v.Waits) with
             | [] -> computed (gen s ty 0)
             | stored -> useVar (pick rng stored))
        | _ -> computed (typed (gen s ty d))
    let ifElse () =
        node ty [ sub Boolean; arm s (depth - 1); arm s (depth - 1) ] (fun ks ->
            ($"(if {ks[0].Text} then {ks[1].Text} else {ks[2].Text})", false,
             fun env -> if asB (ks[0].Eval env) then ks[1].Eval env else ks[2].Eval env))
    /// `match k with | 0 -> .. | n if .. -> .. | _ -> ..`
    let matchInt () =
        let n = fresh s "n"
        let lit = rng.Next(0, 4)
        let withN = withVar n i64 false s
        let guard = if s.Class = "guards" || rng.Next 2 = 0 then gen withN Boolean (min (depth - 1) 1) else leaf Boolean "true" (fun _ -> B true)
        node ty [ typed (sub i64); arm s (depth - 1); guard; arm withN (depth - 1); arm s (depth - 1) ] (fun ks ->
            ($"(match {ks[0].Text} with | {lit} -> {ks[1].Text} | {n} if {ks[2].Text} -> {ks[3].Text} | _ -> {ks[4].Text})", false,
             fun env ->
                let k = ks[0].Eval env
                let inner = bind n k env
                if asI k = int64 lit then ks[1].Eval env
                elif asB (ks[2].Eval inner) then ks[3].Eval inner
                else ks[4].Eval env))
    /// `{ let t = ..; .. }`
    let block () =
        let t = fresh s "t"
        let tTy = pick rng [ f64; i64 ]
        node ty [ typed (sub tTy); gen (withVar t tTy false s) ty (depth - 1) ] (fun ks ->
            ($"{{ let {t}: {tyText tTy} = {ks[0].Text}; {ks[1].Text} }}", ks[1].Waiting,
             fun env -> ks[1].Eval (bind t (ks[0].Eval env) env)))
    let fieldReads =
        s.Vars |> List.collect (fun v ->
            match v.Type with
            | Struct n ->
                [ for (f, t) in fieldsOf n do
                    if t = ty then yield leaf ty $"{v.Name}.{f}" (fun env -> field f env[v.Name].Value)
                    match t with
                    | Struct inner ->
                        for (g, t2) in fieldsOf inner do
                            if t2 = ty then yield leaf ty $"{v.Name}.{f}.{g}" (fun env -> field g (field f env[v.Name].Value))
                    | _ -> () ]
            | Tuple ts ->
                [ for i in 0 .. ts.Length - 1 do
                    if ts[i] = ty then
                        yield leaf ty $"{v.Name}[{i}]" (fun env -> match env[v.Name].Value with T xs -> xs[i] | _ -> raise OutOfRange) ]
            | _ -> [])
    let commonWeights =
        [ (if vars.IsEmpty then 0 else 5), fun () -> useVar (pick rng vars)
          (if fieldReads.IsEmpty then 0 else weigh s "structs" 6 2), fun () -> pick rng fieldReads
          (if calls.IsEmpty then 0 else weigh s "functions" 4 2), call ]
    match ty with
    | Num _ when depth <= 0 -> varOr (fun () -> smallNumber s ty)
    | Num _ ->
        let binary () =
            let op = pick rng (if isFloat ty then [ "+"; "-"; "*" ] else [ "+"; "-"; "*"; "/"; "%" ])
            let right = if op = "/" || op = "%" then number ty (rng.Next(1, 5)) else sub ty
            node ty [ typed (sub ty); right ] (fun ks ->
                ($"({ks[0].Text} {op} {beside ks[1]})", false, fun env ->
                    let b = ks[1].Eval env
                    if (op = "/" || op = "%") && asI b = 0L then raise OutOfRange
                    arith op (ks[0].Eval env) b))
        let indexed () =
            let arrays = s.Vars |> List.filter (fun v -> match v.Type with Arr (_, el) -> el = ty | _ -> false)
            if arrays.IsEmpty then binary ()
            else
                let v = pick rng arrays
                let axes = match v.Type with Arr (axes, _) -> axes | _ -> []
                let at = axes |> List.map (fun a -> rng.Next(0, extentOf a))
                leaf ty $"""{v.Name}({at |> List.map string |> String.concat ", "})""" (fun env ->
                    at |> List.fold (fun x i -> (asA x)[i]) env[v.Name].Value)
        let fold () =
            let axis = pick rng [ "I"; "J" ]
            let form = rng.Next 4
            let source = sub (Arr ([ axis ], ty))
            // a lambda's fold over an uncomputed array needs a start value (BL3025)
            node ty [ (if form < 3 then source else computed source) ] (fun ks ->
                if form < 3 then ($"reduce({ks[0].Text}, (+))", false, fun env -> sumOf (ks[0].Eval env))
                else
                    ($"reduce({ks[0].Text}, lambda(p, q) -> if p > q then p else q)", false,
                     fun env -> asA (ks[0].Eval env) |> Array.reduce (fun a b -> if asB (compare ">" a b) then a else b)))
        let cast () =
            let from = pick rng [ i64; i32; Boolean; (if isFloat ty then f32 else i64) ]
            if isFloat from && not (isFloat ty) || from = Boolean && isFloat ty then binary ()
            else node ty [ typed (sub from) ] (fun ks ->
                    ($"{tyText ty}({ks[0].Text})", false, fun env -> let v = ks[0].Eval env in if isFloat ty then F (asF v) else I (asI v)))
        let applied () =
            // a function value called: by name, through a combinator, or a lambda in place
            node ty [ gen s Fn (depth - 1); typed (sub f64) ] (fun ks ->
                let f = ks[0].Text
                let twice = f.StartsWith "lambda"
                if twice then ($"{{ let g0 = {f}; g0({ks[1].Text}) }}", false, fun env -> asFn (ks[0].Eval env) [ ks[1].Eval env ])
                else ($"{f}({ks[1].Text})", false, fun env -> asFn (ks[0].Eval env) [ ks[1].Eval env ]))
        let matchReading () =
            let (a, b, c) = (fresh s "z", fresh s "z", fresh s "z")
            let sa = withVar a f64 false s
            let sb = s |> withVar b f64 false |> withVar c i64 false
            node ty [ gen s Reading 1; gen sa Boolean 1; typed (gen sa ty 1); typed (gen sa ty 1); typed (gen sb ty 1); typed (sub ty) ] (fun ks ->
                ($"(match {ks[0].Text} with | Valid({a}) if {ks[1].Text} -> {ks[2].Text} | Valid({a}) -> {ks[3].Text} | Both(({b}, {c})) -> {ks[4].Text} | Missing -> {ks[5].Text})", false,
                 fun env ->
                    match ks[0].Eval env with
                    | Case ("Valid", Some v) ->
                        let inner = bind a v env
                        if asB (ks[1].Eval inner) then ks[2].Eval inner else ks[3].Eval inner
                    | Case ("Both", Some (T [ x; y ])) -> ks[4].Eval (env |> bind b x |> bind c y)
                    | _ -> ks[5].Eval env))
        let matchPt () =
            let (x, y) = (fresh s "z", fresh s "z")
            let inner = s |> withVar x f64 false |> withVar y f64 false
            let n = rng.Next(0, 4)
            node ty [ sub (Struct "Pt"); gen inner Boolean 1; typed (gen inner ty 1); typed (gen inner ty 1); typed (sub ty) ] (fun ks ->
                ($"(match {ks[0].Text} with | Pt {{ x: {x}, y: {y}, n: {n} }} -> {ks[2].Text} | Pt {{ x: {x}, y: {y} }} if {ks[1].Text} -> {ks[3].Text} | _ -> {ks[4].Text})", false,
                 fun env ->
                    let p = ks[0].Eval env
                    let e2 = env |> bind x (field "x" p) |> bind y (field "y" p)
                    if asI (field "n" p) = int64 n then ks[2].Eval e2
                    elif asB (ks[1].Eval e2) then ks[3].Eval e2
                    else ks[4].Eval env))
        let unary () = node ty [ typed (sub ty) ] (fun ks -> ($"(-{ks[0].Text})", false, fun env -> arith "-" (if isFloat ty then F 0.0 else I 0L) (ks[0].Eval env)))
        weighted rng
            (commonWeights
             @ [ 2, (fun () -> smallNumber s ty)
                 6, binary
                 1, unary
                 3, indexed
                 (if depth > 1 then 4 else 1), fold
                 1, cast
                 weigh s "guards" 5 1, guarded
                 weigh s "choices" 5 1, choice
                 weigh s "choices" 3 1, ifElse
                 weigh s "guards" 3 1, matchInt
                 1, block
                 (if ty = f64 then weigh s "functions" 5 1 else 0), applied
                 // (the LLVM lane declines a program with a sum type, so one class alone has it)
                 weigh s "guards" 2 0, matchReading
                 weigh s "structs" 3 0, matchPt ])
    | Boolean when depth <= 0 ->
        varOr (fun () ->
            node Boolean [ gen s i64 0; smallNumber s i64 ] (fun ks -> ($"({ks[0].Text} > {beside ks[1]})", false, fun env -> compare ">" (ks[0].Eval env) (ks[1].Eval env))))
    | Boolean ->
        let comparison () =
            let t = pick rng [ f64; i64; i64; f32; i32 ]
            let op = pick rng [ ">"; "<"; ">="; "<="; "=="; "!=" ]
            node Boolean [ typed (sub t); sub t ] (fun ks -> ($"({ks[0].Text} {op} {beside ks[1]})", false, fun env -> compare op (ks[0].Eval env) (ks[1].Eval env)))
        let connective () =
            let op = pick rng [ "&&"; "||" ]
            node Boolean [ sub Boolean; sub Boolean ] (fun ks ->
                ($"({ks[0].Text} {op} {ks[1].Text})", false,
                 fun env -> B (if op = "&&" then asB (ks[0].Eval env) && asB (ks[1].Eval env) else asB (ks[0].Eval env) || asB (ks[1].Eval env))))
        let negation () = node Boolean [ sub Boolean ] (fun ks -> ($"!({ks[0].Text})", false, fun env -> B (not (asB (ks[0].Eval env)))))
        weighted rng (commonWeights @ [ 6, comparison; 2, connective; 1, negation; 1, ifElse; weigh s "guards" 1 0, guarded ])
    | Arr (axes, el) when depth <= 0 ->
        varOr (fun () ->
            // no array of the type in scope: one made from a range
            node ty [] (fun _ ->
                let names = axes |> List.map (fun _ -> fresh s "i")
                let value = match el with Boolean -> "true" | _ -> $"{tyText el}(1)"
                let cell = match el with Boolean -> B true | Num _ when isFloat el -> F 1.0 | _ -> I 1L
                ($"""(method_for(range<{String.concat ", " axes}>) <@> lambda({String.concat ", " names}) -> {value})""", true,
                 fun _ -> mapCells (fun _ -> cell) (zeroOf (Arr (axes, i64))))))
    | Arr (axes, el) ->
        let sourceTy () = Arr (axes, (match el with Struct _ -> f64 | _ -> pick rng [ f64; f64; i64; el ]))
        let map () =
            let v = fresh s "v"
            let src = sub (sourceTy ())
            let cellTy = match src.Ty with Arr (_, t) -> t | t -> t
            let inner = { withVar v cellTy false s with Inside = true }
            let annotated = (match cellTy with Struct _ -> true | _ -> axes.Length > 1 || rng.Next 2 = 0)
            let form = rng.Next(if s.Class = "functions" then 3 else 5)
            node ty [ src; typed (gen inner el (depth - 1)) ] (fun ks ->
                let p = if annotated then $"{v}: {tyText cellTy}" else v
                let kernel = $"lambda({p}) -> {ks[1].Text}"
                ((if form = 0 then $"(object_for({kernel}) <@> {ks[0].Text})" else $"(method_for({ks[0].Text}) <@> {kernel})"), true,
                 fun env -> mapCells (fun c -> ks[1].Eval (bind v c env)) (ks[0].Eval env)))
        let zipped () =
            let (v, w) = (fresh s "v", fresh s "w")
            let (sa, sb) = (sub (Arr (axes, f64)), sub (Arr (axes, i64)))
            let inner = { (s |> withVar v f64 false |> withVar w i64 false) with Inside = true }
            node ty [ sa; sb; typed (gen inner el (depth - 1)) ] (fun ks ->
                ($"(method_for(zip({ks[0].Text}, {ks[1].Text})) <@> lambda({v}, {w}) -> {ks[2].Text})", true,
                 fun env -> map2Cells (fun a b -> ks[2].Eval (env |> bind v a |> bind w b)) (ks[0].Eval env) (ks[1].Eval env)))
        let elementwise () =
            let op = pick rng [ "+"; "-"; "*" ]
            let right = if rng.Next 2 = 0 then sub ty else gen s el (depth - 1)
            node ty [ sub ty; right ] (fun ks ->
                ($"({ks[0].Text} {op} {beside ks[1]})", true, fun env -> map2Cells (arith op) (ks[0].Eval env) (ks[1].Eval env)))
        let masked () =
            let t = pick rng [ f64; i64 ]
            let op = pick rng [ ">"; "<"; "==" ]
            node ty [ sub (Arr (axes, t)); gen s t 0 ] (fun ks ->
                ($"({ks[0].Text} {op} {beside ks[1]})", true, fun env -> map2Cells (compare op) (ks[0].Eval env) (ks[1].Eval env)))
        let overRange () =
            let is = axes |> List.map (fun _ -> fresh s "i")
            let arrays = s.Vars |> List.filter (fun v -> match v.Type with Arr (ax, t) -> ax = axes && (isNum t) | _ -> false)
            if arrays.IsEmpty then map ()
            else
                let v = pick rng arrays
                let cellTy = match v.Type with Arr (_, t) -> t | t -> t
                let c = fresh s "c"
                let inner = { withVar c cellTy false s with Inside = true }
                let at = $"""{v.Name}({String.concat ", " is})"""
                node ty [ typed (gen inner el (depth - 1)) ] (fun ks ->
                    ($"""(method_for(range<{String.concat ", " axes}>) <@> lambda({String.concat ", " is}) -> {{ let {c} = {at}; {ks[0].Text} }})""", true,
                     fun env -> mapCells (fun x -> ks[0].Eval (bind c x env)) env[v.Name].Value))
        let staged () =
            // a stage that keeps the zero, so it may stand over a guard or a choice
            let k = pick rng [ "2"; "3" ]
            let z = fresh s "z"
            let lit = if isFloat el then k + ".0" else "3"
            let factor = if isFloat el then F (float k) else I 3L
            node ty [ sub ty ] (fun ks ->
                ($"((lambda({z}: {tyText el}) -> {z} * {lit}) <$> {ks[0].Text})", true, fun env -> mapCells (fun c -> arith "*" c factor) (ks[0].Eval env)))
        let row () =
            let mats = s.Vars |> List.filter (fun v -> match v.Type with Arr ([ _; a ], t) -> [ a ] = axes && t = el | _ -> false)
            if mats.IsEmpty then map ()
            else
                let v = pick rng mats
                let j = rng.Next(0, 3)
                { leaf ty $"{v.Name}({j})" (fun env -> (asA env[v.Name].Value)[j]) with Waiting = v.Waits }
        let rowFold () =
            let r = fresh s "row"
            node ty [ sub (Arr ([ "J"; "I" ], el)) ] (fun ks ->
                ($"(method_for({ks[0].Text}) <@> lambda({r}: Array<{tyText el} like I>) -> reduce({r}, (+)))", true, fun env -> A (Array.map sumOf (asA (ks[0].Eval env)))))
        let numeric = isNum el
        let plain = numeric || el = Boolean
        // (inside a function an arm is a stored array: `arm`)
        let choosable = plain && axes.Length = 1 && (not s.Inside || vars |> List.exists (fun v -> not v.Waits))
        weighted rng
            (commonWeights
             @ [ 5, map
                 (if plain then 2 else 0), zipped
                 (if numeric then 5 else 0), elementwise
                 (if el = Boolean then 5 else 0), masked
                 (if plain then 2 else 0), overRange
                 (if plain then weigh s "guards" 7 1 else 0), guarded
                 (if numeric then weigh s "choices" 7 1 else 0), choice
                 (if numeric then weigh s "choices" 3 1 else 0), staged
                 (if choosable then weigh s "choices" 3 1 else 0), ifElse
                 (if choosable then 1 else 0), matchInt
                 (if axes = [ "I" ] then 1 else 0), row
                 (if axes = [ "J" ] && numeric then 2 else 0), rowFold ])
    | Struct n ->
        let literal () =
            node ty (fieldsOf n |> List.map (fun (_, t) -> computed (typed (gen s t (min 1 (depth - 1)))))) (fun ks ->
                let fs = fieldsOf n
                ($"""{n} {{ {List.map2 (fun (f, _) (k: Expr) -> $"{f} = {k.Text}") fs ks |> String.concat ", "} }}""", false,
                 fun env -> R (n, List.map2 (fun (f, _) (k: Expr) -> (f, k.Eval env)) fs ks)))
        let update () =
            let (f, t) = pick rng (fieldsOf n)
            node ty [ sub ty; computed (typed (gen s t (min 1 (depth - 1)))) ] (fun ks ->
                // the base is a name: any other base is bound first
                if Regex.IsMatch(ks[0].Text, @"^\w+$") then
                    ($"{n} {{ {f} = {ks[1].Text}, ..{ks[0].Text} }}", false, fun env -> withField f (ks[1].Eval env) (ks[0].Eval env))
                else
                    ($"{{ let b0 = {ks[0].Text}; {n} {{ {f} = {ks[1].Text}, ..b0 }} }}", false, fun env -> let b = ks[0].Eval env in withField f (ks[1].Eval env) b))
        if depth <= 0 then varOr literal
        else weighted rng (commonWeights @ [ 3, literal; 4, update; 1, ifElse; 1, matchInt ])
    | Tuple ts ->
        if depth <= 0 && not vars.IsEmpty then useVar (pick rng vars)
        else
            node ty (ts |> List.map (fun t -> computed (typed (gen s t (min 1 (depth - 1)))))) (fun ks ->
                ("(" + (ks |> List.map _.Text |> String.concat ", ") + ")", false, fun env -> T (ks |> List.map (fun k -> k.Eval env))))
    | Reading ->
        weighted rng
            [ (if vars.IsEmpty then 0 else 5), (fun () -> useVar (pick rng vars))
              2, (fun () -> node ty [ typed (gen s f64 (min 1 depth)) ] (fun ks -> ($"Valid({ks[0].Text})", false, fun env -> Case ("Valid", Some (ks[0].Eval env)))))
              1, (fun () -> node ty [ typed (gen s f64 0); typed (gen s i64 0) ] (fun ks -> ($"Both(({ks[0].Text}, {ks[1].Text}))", false, fun env -> Case ("Both", Some (T [ ks[0].Eval env; ks[1].Eval env ])))))
              1, (fun () -> leaf ty "Missing" (fun _ -> Case ("Missing", None))) ]
    // its idioms make one; the grammar only uses it
    | Packed _ | Kept _ | Ragged _ | PerRow _ -> useVar (pick rng vars)
    | Fn ->
        let named =
            [ for v in vars -> useVar v
              for c in s.Callees do
                if c.Params = [ f64 ] && c.Result = f64 then yield leaf Fn c.FnName (fun env -> env[c.FnName].Value) ]
            @ fieldReads
        let lambda () =
            let z = fresh s "z"
            node ty [ typed (gen { withVar z f64 false s with Inside = true } f64 (max 1 (depth - 1))) ] (fun ks ->
                ($"lambda({z}: Float64) -> {ks[0].Text}", false,
                 fun env -> Func (fun args -> ks[0].Eval (bind z args[0] env))))
        if named.IsEmpty then lambda ()
        else weighted rng [ 4, (fun () -> pick rng named); 1, lambda ]

// ---------------------------------------------------------------------------
// Statements
// ---------------------------------------------------------------------------

let private identifiers (lines: string list) : Set<string> =
    lines |> Seq.collect (fun l -> Regex.Matches(l, @"[A-Za-z_]\w*") |> Seq.map _.Value) |> Set.ofSeq

/// The scope after a value is bound; an uncomputed one locks every assignable
/// name when it reads one, itself or through a name that may.
let private after (s: Scope) (name: string) (e: Expr) (waits: bool) : Scope =
    let s = withVar name e.Ty waits s
    if not waits then s
    else { s with Locked = s.Vars |> List.filter _.Assignable |> List.map _.Name |> Set.ofList }

let private letStmt (s: Scope) (ty: Ty) (depth: int) : Stmt * Scope =
    let e = typed (gen s ty depth)
    let prefix = match ty with Num _ -> "s" | Boolean -> "c" | Arr _ -> "a" | Struct _ -> "p" | Tuple _ -> "t" | Fn -> "f" | Reading -> "r" | Packed _ -> "p" | Kept _ -> "k" | Ragged _ -> "g" | PerRow _ -> "a"
    let name = fresh s prefix
    if e.Waiting then
        // left waiting, or computed
        if s.Rng.Next 3 = 0 then
            (letBinding true name (fun e -> [ $"let {name} = {e.Text}" ]) e, after s name e true)
        else
            let make (e: Expr) = if e.Waiting then [ $"let {name} = {e.Text} |> compute" ] else [ $"let {name} = {e.Text}" ]
            (letOf name make e, after s name e false)
    else
        let annotate = s.Rng.Next 3 = 0
        (letOf name (fun e -> [ (if annotate then $"let {name}: {tyText ty} = {e.Text}" else $"let {name} = {e.Text}") ]) e, after s name e false)

/// `let mut name: ty = e`.
let private mutStmt (s: Scope) (ty: Ty) : Stmt * Scope =
    let e = computed (typed (gen s ty 1))
    let name = fresh s "m"
    (letOf name (fun e -> [ $"let mut {name}: {tyText ty} = {e.Text}" ]) e,
     { s with Vars = s.Vars @ [ { Name = name; Type = ty; Waits = false; Assignable = true } ] })

let private assignable (s: Scope) = s.Vars |> List.filter (fun v -> v.Assignable && not (s.Locked.Contains v.Name))

/// A write to an assignable name in scope: the whole, a cell or a field.
let private assignStmt (s: Scope) : (Stmt * Scope) option =
    match assignable s with
    | [] -> None
    | vs ->
        let v = pick s.Rng vs
        let whole () =
            let e = computed (typed (gen s v.Type 2))
            effectOf (fun e -> [ $"{v.Name} = {e.Text}" ]) (fun env x -> env[v.Name].Value <- x) e
        let stmt =
            match v.Type with
            | Arr ([ axis ], el) when s.Rng.Next 4 > 0 ->
                let i = s.Rng.Next(0, extentOf axis)
                effectOf (fun e -> [ $"{v.Name}({i}) = {e.Text}" ])
                    (fun env x -> env[v.Name].Value <- A (Array.updateAt i x (asA env[v.Name].Value)))
                    (typed (gen s el 2))
            | Struct n when s.Rng.Next 4 > 0 ->
                let (f, t) = pick s.Rng (fieldsOf n)
                effectOf (fun e -> [ $"{v.Name}.{f} = {e.Text}" ]) (fun env x -> env[v.Name].Value <- withField f x env[v.Name].Value)
                    (computed (typed (gen s t 1)))
            | _ -> whole ()
        Some (stmt, s)

/// The value types a binding may have, by class.
let private bindingType (s: Scope) : Ty =
    let vec = Arr ([ "I" ], f64)
    weighted s.Rng
        [ 5, (fun () -> f64)
          2, (fun () -> i64)
          1, (fun () -> pick s.Rng [ f32; i32 ])
          2, (fun () -> Boolean)
          weigh s "structs" 2 6, (fun () -> vec)
          1, (fun () -> pick s.Rng [ Arr ([ "J" ], f64); Arr ([ "I" ], i64); Arr ([ "I" ], f32); Arr ([ "I" ], Boolean) ])
          2, (fun () -> Arr ([ "J"; "I" ], f64))
          weigh s "structs" 8 1, (fun () -> Struct (pick s.Rng [ "Pt"; "Pt"; "Rec"; "Flag" ]))
          weigh s "structs" 1 0, (fun () -> Arr ([ "J" ], Struct "Pt"))
          weigh s "functions" 1 0, (fun () -> Struct "Op")
          weigh s "functions" 3 1, (fun () -> pick s.Rng [ Tuple [ f64; i64 ]; Tuple [ f64; vec ]; Tuple [ Boolean; f64 ] ])
          weigh s "guards" 1 0, (fun () -> Reading) ]

/// `let f = <a function value>`, in the spellings the language has.
let private functionValue (s: Scope) : Stmt * Scope =
    let name = fresh s "f"
    let composeOrChoose = s.Rng.Next 4
    let two () = [ gen s Fn 2; gen s Fn 2 ]
    let isName (e: Expr) = Regex.IsMatch(e.Text, @"^[\w.]+$")
    let e =
        match composeOrChoose with
        | 0 ->
            node Fn (gen s Boolean 1 :: two ()) (fun ks ->
                ($"if {ks[0].Text} then {ks[1].Text} else {ks[2].Text}", false,
                 fun env -> if asB (ks[0].Eval env) then ks[1].Eval env else ks[2].Eval env))
        | 1 ->
            let ks = two ()
            if List.forall isName ks then
                node Fn ks (fun ks ->
                    ($"{ks[0].Text} >> {ks[1].Text}", false,
                     fun env -> let (f, g) = (asFn (ks[0].Eval env), asFn (ks[1].Eval env)) in Func (fun a -> g [ f a ])))
            else ks[0]
        | _ -> gen s Fn 2
    (letOf name (fun e -> [ $"let {name} = {e.Text}" ]) e, withVar name Fn false s)

let rec private statement (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let plainLet () = letStmt s (bindingType s) (2 + rng.Next 2)
    /// A function with a body of its own statements.
    let declared () =
        let name = fresh s "g"
        let parameters =
            List.init (rng.Next(1, 4)) (fun _ ->
                let ty = pick rng [ f64; f64; i64; Arr ([ "I" ], f64); Arr ([ "I" ], f64); Boolean; (if s.Class = "structs" then Struct "Pt" else f64); (if s.Class = "functions" then Fn else f64) ]
                (fresh s "u", ty))
        let inner = parameters |> List.fold (fun acc (p, t) -> withVar p t false acc) { s with Inside = true }
        // the body sees module names, but writes only its own
        let inner = { inner with Vars = inner.Vars |> List.map (fun v -> { v with Assignable = false }) }
        let (body, inner) = statements inner (rng.Next 4) []
        let result = pick rng [ f64; f64; i64; Arr ([ "I" ], f64); Boolean; (if s.Class = "structs" then Struct "Pt" else f64); Tuple [ f64; i64 ] ]
        let e = typed (gen inner result 2)
        (functionOf name parameters body e,
         { s with Callees = s.Callees @ [ { FnName = name; Params = List.map snd parameters; Result = result } ] })
    /// A function that takes a function.
    let higherOrder () =
        let name = fresh s "h"
        let (f, z) = (fresh s "u", fresh s "u")
        let inner = { s with Inside = true } |> withVar f Fn false |> withVar z f64 false
        let inner = { inner with Vars = inner.Vars |> List.map (fun v -> { v with Assignable = false }) }
        let e = pick rng [ leaf f64 $"{f}({f}({z}))" (fun env -> let g = asFn env[f].Value in g [ g [ env[z].Value ] ]); typed (gen inner f64 2) ]
        (functionOf name [ (f, Fn); (z, f64) ] [] e, { s with Callees = s.Callees @ [ { FnName = name; Params = [ Fn; f64 ]; Result = f64 } ] })
    let block () =
        let (body, inner) = statements { s with Inside = true; Vars = s.Vars |> List.map (fun v -> { v with Assignable = false }) } (rng.Next(1, 4)) []
        let ty = pick rng [ f64; i64; Arr ([ "I" ], f64); Boolean ]
        let name = fresh s "b"
        let e = computed (typed (gen inner ty 2))
        (blockOf name body e, withVar name ty false s)
    let write () = assignStmt s |> Option.defaultWith plainLet
    let destructured () =
        let ty = Tuple [ f64; i64 ]
        let e = gen s ty 2
        let (a, b) = (fresh s "s", fresh s "s")
        let rec make (e: Expr) : Stmt =
            { Lines = [ $"let ({a}, {b}) = {e.Text}" ]
              Run = fun env -> (match e.Eval env with T [ x; y ] -> env |> bind a x |> bind b y | _ -> raise OutOfRange)
              Names = [ a; b ]
              WaitingName = None
              Reduced = lazy (Seq.map make e.Smaller.Value) }
        (make e, s |> withVar a f64 false |> withVar b i64 false)
    weighted rng
        [ 10, plainLet
          (if s.Inside then 0 else weigh s "functions" 4 2), declared
          (if s.Inside then 0 else weigh s "functions" 3 0), higherOrder
          weigh s "functions" 4 0, (fun () -> functionValue s)
          1, (fun () -> mutStmt s (pick rng [ f64; i64; Arr ([ "I" ], f64); (if s.Class = "structs" then Struct "Pt" else f64); (if s.Class = "structs" then Struct "Rec" else f64) ]))
          (if (assignable s).IsEmpty then 0 else 4), write
          (if s.Inside then 0 else 1), block
          1, destructured
          (if s.Class = "everyday" && not s.Inside then 14 else 0), (fun () -> everyday s)
          (if s.Class = "symmetric" && not s.Inside then 14 else 0), (fun () -> symmetric s)
          (if s.Class = "filtered" && not s.Inside then 14 else 0), (fun () -> filtered s)
          (if s.Class = "ragged" && not s.Inside then 14 else 0), (fun () -> ragged s)
          (if s.Class = "recurrences" && not s.Inside then 14 else 0), (fun () -> recurrence s)
          (if s.Class = "functions" && not s.Inside then 6 else 0), (fun () -> functionIdiom s)
          (if s.Class = "structs" && not s.Inside && s.Vars |> List.exists (fun v -> v.Name = "pts") then 5 else 0), (fun () -> structIdiom s) ]

and private statements (s: Scope) (n: int) (acc: Stmt list) : Stmt list * Scope =
    if n = 0 then (List.rev acc, s)
    else
        let (st, s) = statement s
        statements s (n - 1) (st :: acc)

/// Functions in the roles the expression grammar does not write: generic ones at
/// several widths, recursive ones, ones that write an outer variable or a `mut`
/// parameter, and functions kept in tuples and structs.
and private functionIdiom (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let k = rng.Next(1, 4)
    let out ty (names: string list) (lines: string list) (run: Env -> Env) =
        (fixedStmt names lines run, names |> List.fold (fun s n -> withVar n ty false s) s)
    let sumI name (env: Env) = asA env[name].Value |> Array.sumBy asI
    let sumF name (env: Env) = asA env[name].Value |> Array.sumBy asF
    weighted rng
        [ 2, (fun () ->
                let (f, a, b, c) = (fresh s "total", fresh s "s", fresh s "s", fresh s "s")
                (fixedStmt [ a; b; c ]
                    [ $"function {f}(row: T^1) = reduce(row, (+)) + row({k - 1})"
                      $"let {a} = {f}(xs)"
                      $"let {b} = {f}(ks)"
                      $"let {c} = {f}(zs)" ]
                    (fun env ->
                        let at name = (asA env[name].Value)[k - 1]
                        env |> bind a (F (sumF "xs" env + asF (at "xs"))) |> bind b (I (sumI "ks" env + asI (at "ks"))) |> bind c (F (sumF "zs" env + asF (at "zs")))),
                 s |> withVar a f64 false |> withVar b i64 false |> withVar c f64 false))
          2, (fun () ->
                let (f, a) = (fresh s "tri", fresh s "s")
                out i64 [ a ]
                    [ $"function {f}(n: Int64) -> Int64 = if n < 1 then 0 else n + {f}(n - 1)"
                      $"let {a} = {f}({k + 2})" ]
                    (bind a (I (int64 ((k + 2) * (k + 3) / 2)))))
          2, (fun () ->
                let (n, f, a, b) = (fresh s "count", fresh s "tick", fresh s "s", fresh s "s")
                (fixedStmt [ n; a; b ]
                    [ $"let mut {n}: Float64 = {k}.0"
                      $"function {f}(by: Float64) -> Float64 = {{"
                      $"    {n} = {n} + by"
                      $"    {n} * 2.0"
                      "}"
                      $"let {a} = {f}(1.0)"
                      $"let {b} = {f}({a})" ]
                    (fun env ->
                        let x = float k + 1.0
                        env |> bind n (F (x + 2.0 * x)) |> bind a (F (2.0 * x)) |> bind b (F (6.0 * x))),
                 s |> withVar a f64 false |> withVar b f64 false))
          2, (fun () ->
                let (m, f, a) = (fresh s "store", fresh s "put", fresh s "s")
                let made = asA >> Array.map asF
                (fixedStmt [ m; a ]
                    [ $"let mut {m}: Array<Float64 like I> = xs + ys"
                      $"function {f}(c: mut Array<Float64 like I>, v: Float64) -> Float64 = {{"
                      $"    c({k}) = c({k}) + v"
                      "    c(0) = v"
                      "    reduce(c, (+))"
                      "}"
                      $"let {a} = {f}({m}, {k}.0)" ]
                    (fun env ->
                        let cells = Array.map2 (+) (made env["xs"].Value) (made env["ys"].Value)
                        cells[k] <- cells[k] + float k
                        cells[0] <- float k
                        env |> bind m (A (Array.map F cells)) |> bind a (F (Array.sum cells))),
                 s |> withVar a f64 false))
          2, (fun () ->
                let (g, h) = (typed (gen s Fn 2), typed (gen s Fn 2))
                let (t, a, b) = (fresh s "t", fresh s "s", fresh s "s")
                let stmt (g: Expr) (h: Expr) =
                    { Lines = [ $"let {t} = ({g.Text}, {h.Text})"; $"let {a} = {t}[0]({k}.0)"; $"let {b} = {t}[1]({a})" ]
                      Run = fun env ->
                        let x = asFn (g.Eval env) [ F (float k) ]
                        env |> bind a x |> bind b (asFn (h.Eval env) [ x ])
                      Names = [ a; b ]
                      WaitingName = None
                      Reduced = lazy Seq.empty }
                ({ stmt g h with
                    Reduced = lazy (seq {
                        for g' in g.Smaller.Value do yield stmt g' h
                        for h' in h.Smaller.Value do yield stmt g h' }) },
                 s |> withVar a f64 false |> withVar b f64 false))
          2, (fun () ->
                let (n, p, a) = (fresh s "made", fresh s "op", fresh s "s")
                let g = typed (gen s Fn 2)
                let rec stmt (g: Expr) =
                    { Lines =
                        [ $"function {n}(by: Float64) -> Op = Op {{ f = lambda(z: Float64) -> z * by, k = by + 1.0 }}"
                          $"let {p}b = {n}({k}.0)"
                          $"let {p} = Op {{ f = {g.Text}, ..{p}b }}"
                          $"let {a} = {p}.f({p}.k)" ]
                      Run = fun env -> env |> bind a (asFn (g.Eval env) [ F (float k + 1.0) ])
                      Names = [ a ]
                      WaitingName = None
                      Reduced = lazy (Seq.map stmt g.Smaller.Value) }
                (stmt g, withVar a f64 false s)) ]

/// Structs in the roles the expression grammar does not write: an array of them
/// folded and rebuilt, one with a constraint, one written through a function.
and private structIdiom (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let k = rng.Next(1, 4)
    let cells (env: Env) = asA env["pts"].Value
    weighted rng
        [ 2, (fun () ->
                let a = fresh s "s"
                (fixedStmt [ a ] [ $"let {a} = reduce(method_for(pts) <@> lambda(p: Pt) -> p.x * p.y, (+))" ]
                    (fun env -> bind a (F (cells env |> Array.sumBy (fun p -> asF (field "x" p) * asF (field "y" p)))) env),
                 withVar a f64 false s))
          2, (fun () ->
                let (a, b) = (fresh s "moved", fresh s "s")
                (fixedStmt [ a; b ]
                    [ $"let {a} = method_for(pts) <@> lambda(p: Pt) -> Pt {{ x = p.x + {k}.0, ..p }} |> compute"
                      $"let {b} = {a}({k - 1}).x + Float64({a}(0).n)" ]
                    (fun env ->
                        let moved = cells env |> Array.map (fun p -> withField "x" (F (asF (field "x" p) + float k)) p)
                        env |> bind a (A moved) |> bind b (F (asF (field "x" moved[k - 1]) + asF (field "n" moved[0])))),
                 withVar b f64 false s))
          1, (fun () ->
                let (p, a) = (fresh s "span", fresh s "s")
                (fixedStmt [ p; a ]
                    [ $"struct Span{p} {{ lo: Int64, hi: Int64 }} where lo <= hi"
                      $"let {p} = Span{p} {{ lo = {k}, hi = {k + 2} }}"
                      $"let {a} = {p}.hi - {p}.lo" ]
                    (fun env ->
                        env
                        |> bind p (R ($"Span{p}", [ "lo", I (int64 k); "hi", I (int64 k + 2L) ]))
                        |> bind a (I 2L)),
                 withVar a i64 false s))
          2, (fun () ->
                let (m, f, a) = (fresh s "state", fresh s "push", fresh s "s")
                (fixedStmt [ m; a ]
                    [ $"let mut {m} = Rec {{ w = 1.0, xs = xs, p = pts({k - 1}) }}"
                      $"function {f}(by: Float64) -> Float64 = {{"
                      $"    {m}.w = {m}.w + by"
                      $"    {m}.p.x = by"
                      $"    {m}.w + {m}.p.x"
                      "}"
                      $"let {a} = {f}({k}.0) + {f}(1.0)" ]
                    (fun env ->
                        let first = 1.0 + float k + float k
                        let second = 1.0 + float k + 1.0 + 1.0
                        let p = cells env |> Array.item (k - 1) |> withField "x" (F 1.0)
                        env
                        |> bind m (R ("Rec", [ "w", F (2.0 + float k); "xs", env["xs"].Value; "p", p ]))
                        |> bind a (F (first + second))),
                 withVar a f64 false s)) ]

/// The idioms of ordinary programs, each over arrays in scope: statistics,
/// anomalies, masks, running totals, differences, matrix products, sorting.
and private everyday (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let stored ty = varsOf s ty |> List.filter (fun v -> not v.Waits)
    let vec = Arr ([ "I" ], f64)
    let mat = Arr ([ "J"; "I" ], f64)
    let a = (pick rng (stored vec)).Name
    let b = (pick rng (stored vec)).Name
    let m = (pick rng (stored mat)).Name
    let cells name (env: Env) = asA env[name].Value |> Array.map asF
    let rows name (env: Env) = asA env[name].Value |> Array.map (asA >> Array.map asF)
    let vecOf (xs: float seq) = A (xs |> Seq.map F |> Array.ofSeq)
    let one ty prefix (text: string) (value: Env -> Value) =
        let name = fresh s prefix
        (fixedStmt [ name ] [ $"let {name} = {text}" ] (fun env -> bind name (value env) env), withVar name ty false s)
    /// A function declared and called at once.
    let viaFunction ty (declare: string -> string list) (call: string -> string) (value: Env -> Value) =
        let (f, name) = (fresh s "stat", fresh s "s")
        (fixedStmt [ name ] (declare f @ [ $"let {name} = {call f}" ]) (fun env -> bind name (value env) env), withVar name ty false s)
    let mean xs = Array.sum xs / float (Array.length xs)
    let k = rng.Next(1, 4)
    weighted rng
        [ 2, (fun () -> one f64 "s" $"reduce({a}, (+)) / 5.0" (fun env -> F (mean (cells a env))))
          2, (fun () -> one vec "a" $"{a} - reduce({a}, (+)) / 5.0 |> compute" (fun env -> let xs = cells a env in vecOf (xs |> Array.map (fun x -> x - mean xs))))
          1, (fun () -> one i64 "s" $"reduce(Int64({a} > {k}.0), (+))" (fun env -> I (cells a env |> Array.filter (fun x -> x > float k) |> Array.length |> int64)))
          1, (fun () -> one f64 "s" $"reduce({a} * {b}, (+))" (fun env -> F (Array.map2 (*) (cells a env) (cells b env) |> Array.sum)))
          2, (fun () ->
                viaFunction f64
                    (fun f -> [ $"function {f}(p: T^1, q: T^1) where comm(p, q) = {{"
                                "    let n = Float64(extents(p))"
                                "    reduce((p - reduce(p, (+)) / n) * (q - reduce(q, (+)) / n), (+)) / n"
                                "}" ])
                    (fun f -> $"{f}({a}, {b})")
                    (fun env -> let (x, y) = (cells a env, cells b env) in F (Array.map2 (fun p q -> (p - mean x) * (q - mean y)) x y |> Array.sum |> fun t -> t / 5.0)))
          2, (fun () ->
                let name = fresh s "a"
                (fixedStmt [ name ]
                    [ $"let rec {name}: Array<Float64 like I> ="
                      $"    match {name} with"
                      "    | zero -> zero"
                      $"    | zero :: i -> zero :: {a}(0)"
                      $"    | prefix :: i -> prefix :: prefix(i - 1) + {a}(i)" ]
                    (fun env -> bind name (vecOf (cells a env |> Array.scan (+) 0.0 |> Array.tail)) env),
                 withVar name vec false s))
          2, (fun () -> one (Arr ([ "J" ], f64)) "a" $"method_for({m}) <@> lambda(row: Array<Float64 like I>) -> reduce(row * {a}, (+)) |> compute" (fun env -> let x = cells a env in vecOf (rows m env |> Array.map (fun r -> Array.map2 (*) r x |> Array.sum))))
          2, (fun () ->
                let name = fresh s "gram"
                (fixedStmt [ name; name + "s" ] [ $"let {name} = method_for({m}, {m}) <@> lambda(x: T^1, y: T^1) where comm(x, y) -> reduce(x * y, (+)) |> compute"; $"let {name}s = {name}(1, 2) + {name}(2, 0)" ]
                    (fun env ->
                        let r = rows m env
                        let g i j = Array.map2 (*) r[i] r[j] |> Array.sum
                        // A symmetric matrix prints the upper triangle, row by row.
                        let triangle = A [| for i in 0 .. r.Length - 1 -> vecOf [ for j in i .. r.Length - 1 -> g i j ] |]
                        env |> bind name triangle |> bind (name + "s") (F (g 1 2 + g 2 0))),
                 withVar (name + "s") f64 false s))
          // (the result has an axis of its own: it does not meet the others)
          1, (fun () -> let name = fresh s "o" in (fixedStmt [ name ] [ $"let {name} = sort({a}, lambda(v) -> v)" ] (fun env -> bind name (vecOf (cells a env |> Array.sort)) env), s))
          2, (fun () ->
                let (kept, total) = (fresh s "kept", fresh s "s")
                (fixedStmt [ kept; total ] [ $"let {kept} = compound({a}, mask({b}, lambda(v) -> v > {k}.0))"; $"let {total} = reduce({kept}, (+))" ]
                    (fun env ->
                        let cells = Array.zip (cells a env) (cells b env) |> Array.filter (fun (_, q) -> q > float k) |> Array.map fst
                        // a fold of no cells without a start stops the program (BL8003)
                        if cells.Length = 0 then raise OutOfRange
                        env |> bind kept (vecOf cells) |> bind total (F (Array.sum cells))),
                 withVar total f64 false s))
          1, (fun () ->
                let name = fresh s "d"
                (fixedStmt [ name ] [ $"let {name} = method_for(halo<I, [-1, 1]>) <@> lambda(w) -> {a}(w(1)) - {a}(w(-1)) |> compute" ]
                    (fun env -> let x = cells a env in bind name (vecOf [ for i in 1 .. 3 -> x[i + 1] - x[i - 1] ]) env), s))
          1, (fun () ->
                let (p, q) = (fresh s "s", fresh s "s")
                (fixedStmt [ p; q ] [ $"let ({p}, {q}) = reduce((method_for({a}) <@> lambda(v) -> v * v) <&!> (method_for({b}) <@> lambda(v) -> v + 1.0), (+))" ]
                    (fun env -> env |> bind p (F (cells a env |> Array.sumBy (fun v -> v * v))) |> bind q (F (cells b env |> Array.sumBy (fun v -> v + 1.0)))),
                 s |> withVar p f64 false |> withVar q f64 false))
          1, (fun () -> one f64 "s" $"reduce({m}, (+), axes = 2)" (fun env -> F (rows m env |> Array.sumBy Array.sum)))
          1, (fun () ->
                let name = fresh s "o"
                (fixedStmt [ name ] [ $"let {name} = {a} [*] {b} |> compute" ]
                    (fun env -> let (x, y) = (cells a env, cells b env) in bind name (A (x |> Array.map (fun p -> vecOf (y |> Array.map (fun q -> p * q))))) env), s))
          1, (fun () -> one vec "a" $"method_for(range<I>) <@> lambda(i) -> Float64(i) * {k}.0 + {a}(i) |> compute" (fun env -> vecOf (cells a env |> Array.mapi (fun i x -> float i * float k + x))))
          1, (fun () -> one vec "a" $"method_for(range<I>) <@> lambda(i) -> if {a}(i) > {k}.0 then {a}(i) else {b}(i) |> compute" (fun env -> vecOf (Array.map2 (fun x y -> if x > float k then x else y) (cells a env) (cells b env))))
          2, (fun () ->
                let (keys, groups, sums) = (fresh s "keys", fresh s "groups", fresh s "a")
                (fixedStmt [ groups; sums ]
                    [ $"let {keys} = group_keys(ks)"
                      $"let {groups} = group_by({a}, {keys})"
                      $"let {sums} = method_for({groups}) <@> lambda(r) -> reduce(r, (+)) |> compute" ]
                    (fun env ->
                        // the groups stand in the order of their first member, and a
                        // row with a negative key is in none (docs/features/sql.md)
                        let ks = asA env["ks"].Value |> Array.map asI
                        let pairs = Array.zip ks (cells a env)
                        let grouped =
                            [| for k in Array.distinct ks do
                                   if k >= 0L then yield pairs |> Array.choose (fun (key, x) -> if key = k then Some x else None) |]
                        env
                        |> bind groups (A (grouped |> Array.map (fun row -> vecOf row)))
                        |> bind sums (vecOf (grouped |> Array.map Array.sum))), s))
          2, (fun () ->
                let (d, t, v) = (fresh s "dist", fresh s "time", fresh s "speed")
                let xs = List.init 5 (fun _ -> rng.Next(-2, 5))
                let cellsText = xs |> List.map (fun x -> $"{x}.0") |> String.concat ", "
                (fixedStmt [ d; t; v; v + "s" ]
                    [ $"let {d}: Array<Float64<meters> like I> = [{cellsText}]"
                      $"let {t}: Float64<seconds> = {k}.0"
                      $"let {v} = {d} / {t} |> compute"
                      $"let {v}s = reduce({v} * {t}, (+)) / (1.0 : Float64<meters>)" ]
                    (fun env ->
                        let xs = xs |> List.map float
                        env |> bind d (vecOf xs) |> bind t (F (float k)) |> bind v (vecOf (xs |> List.map (fun x -> x / float k))) |> bind (v + "s") (F (List.sum xs))),
                 withVar (v + "s") f64 false s))
          1, (fun () ->
                let label = fresh s "label"
                (fixedStmt [ label ] [ $"let {label} = match ks({k}) with | 0 -> \"none\" | n if n > {k} -> \"many\" | _ -> \"some\"" ]
                    (fun env -> let x = asA env["ks"].Value |> Array.item k |> asI in bind label (Text (if x = 0L then "none" elif x > int64 k then "many" else "some")) env), s))
          1, (fun () -> let name = fresh s "tr" in (fixedStmt [ name ] [ $"let {name} = method_for(range<I, J>) <@> lambda(i, j) -> {m}(j, i) |> compute" ] (fun env -> let r = rows m env in bind name (A [| for i in 0 .. 4 -> vecOf [ for j in 0 .. 2 -> r[j][i] ] |]) env), s)) ]

/// Symmetric and antisymmetric arrays as values: read on both sides of the
/// diagonal, combined, mapped, folded over the full array, passed, chosen,
/// made dense, and made by a `comm` or `anticomm` map. `sym` and `anti` are
/// there from the start.
and private symmetric (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let sym, anti = Packed false, Packed true
    let some ty = (pick rng (varsOf s ty)).Name
    let vec = (pick rng (varsOf s (Arr ([ "J" ], f64)) |> List.filter (fun v -> not v.Waits))).Name
    let (a, b, t, u) = (some sym, some sym, some anti, some anti)
    let full name (env: Env) = asTri env[name].Value
    let at name env p q = (let rows = full name env in rows[p][q])
    let cells name (env: Env) = asA env[name].Value
    let k = rng.Next(1, 4)
    let (i, j) = (rng.Next 3, rng.Next 3)
    let number = F (float k)
    /// A matrix from its cell (p, q).
    let tri anti (cell: int -> int -> Value) = Tri (anti, Array.init 3 (fun p -> Array.init 3 (cell p)))
    let total (rows: Value[][]) = rows |> Array.map (Array.reduce (arith "+")) |> Array.reduce (arith "+")
    let one ty prefix (text: string) (value: Env -> Value) =
        let name = fresh s prefix
        let annotated = match ty with Packed _ when rng.Next 2 = 0 -> $": {tyText ty}" | _ -> ""
        (fixedStmt [ name ] [ $"let {name}{annotated} = {text}" ] (fun env -> bind name (value env) env), withVar name ty false s)
    let op = pick rng [ "+"; "-"; "*" ]
    let sign = pick rng [ "+"; "-" ]
    /// Two matrices cell by cell.
    let pair anti op x y env = tri anti (fun p q -> arith op (at x env p q) (at y env p q))
    weighted rng
        [ 3, (fun () -> one f64 "s" $"{a}({i}, {j}) + {t}({i}, {j}) * {k}.0" (fun env -> arith "+" (at a env i j) (arith "*" (at t env i j) number)))
          2, (fun () -> one sym "p" $"{a} {op} {b} |> compute" (pair false op a b))
          2, (fun () -> one sym "p" $"{a} {op} {k}.0 |> compute" (fun env -> tri false (fun p q -> arith op (at a env p q) number)))
          2, (fun () -> one anti "q" $"{t} {sign} {u} |> compute" (pair true sign t u))
          2, (fun () -> one sym "p" $"{t} * {u} |> compute" (pair false "*" t u))
          2, (fun () -> one anti "q" $"{a} * {t} |> compute" (pair true "*" a t))
          1, (fun () -> one anti "q" $"-{t} |> compute" (fun env -> tri true (fun p q -> arith "-" (F 0.0) (at t env p q))))
          1, (fun () -> one (Arr ([ "J"; "J" ], f64)) "m" $"{a} {sign} {t} |> compute" (fun env -> A (Array.map2 (fun x y -> A (Array.map2 (arith sign) x y)) (full a env) (full t env))))
          2, (fun () -> one sym "p" $"method_for({a}) <@> lambda(x) -> x * x - {k}.0 |> compute" (fun env -> tri false (fun p q -> let x = (at a env p q) in arith "-" (arith "*" x x) number)))
          1, (fun () -> one sym "p" $"method_for(zip({a}, {b})) <@> lambda(x, y) -> x * {k}.0 + y |> compute" (fun env -> tri false (fun p q -> arith "+" (arith "*" (at a env p q) number) (at b env p q))))
          2, (fun () -> one f64 "s" $"reduce({a}, (+), axes = 2)" (fun env -> total (full a env)))
          1, (fun () -> one f64 "s" $"reduce({a} * {b}, (+), axes = 2)" (fun env -> total (Array.map2 (Array.map2 (arith "*")) (full a env) (full b env))))
          1, (fun () -> one f64 "s" $"reduce(decompact({t}, 0), (+), axes = 2) + reduce({t} * {t}, (+), axes = 2)" (fun env -> total (full t env |> Array.map (Array.map (fun x -> arith "*" x x)))))
          2, (fun () -> let x = pick rng [ a; t ] in one (Arr ([ "J"; "J" ], f64)) "m" $"decompact({x}, 0)" (fun env -> A (full x env |> Array.map A)))
          2, (fun () ->
                one (Arr ([ "J" ], f64)) "a" $"method_for(range<J>) <@> lambda(p) -> reduce(method_for(range<J>) <@> lambda(q) -> {a}(p, q) * {vec}(q), (+)) |> compute"
                    (fun env -> A (full a env |> Array.map (fun row -> Array.map2 (arith "*") row (cells vec env) |> Array.reduce (arith "+")))))
          2, (fun () ->
                one sym "p" $"method_for({vec}, {vec}) <@> lambda(x, y) where comm(x, y) -> x * y + (x + y) * {k}.0 |> compute"
                    (fun env -> let v = cells vec env in tri false (fun p q -> arith "+" (arith "*" (v[p]) (v[q])) (arith "*" (arith "+" (v[p]) (v[q])) number))))
          2, (fun () ->
                one anti "q" $"method_for({vec}, {vec}) <@> lambda(x, y) where anticomm(x, y) -> x * x - y * y |> compute"
                    (fun env -> let v = cells vec env in tri true (fun p q -> arith "-" (arith "*" (v[p]) (v[p])) (arith "*" (v[q]) (v[q])))))
          1, (fun () ->
                one sym "p" "method_for(grid, grid) <@> lambda(x: T^1, y: T^1) where comm(x, y) -> reduce(x * y, (+)) |> compute"
                    (fun env -> let r = cells "grid" env in tri false (fun p q -> Array.map2 (arith "*") (asA r[p]) (asA r[q]) |> Array.reduce (arith "+"))))
          1, (fun () ->
                one (Arr ([ "J"; "J" ], f64)) "m" $"method_for(range<J, J>) <@> lambda(p, q) -> {a}(p, q) + Float64(p) * {t}(q, p) |> compute"
                    (fun env -> A (Array.init 3 (fun p -> A (Array.init 3 (fun q -> arith "+" (at a env p q) (arith "*" (F (float p)) (at t env q p))))))))
          1, (fun () -> one sym "p" $"if {vec}({i}) > {k}.0 then {a} else {b}" (fun env -> if asB (compare ">" (Array.item i (cells vec env)) number) then env[a].Value else env[b].Value))
          1, (fun () -> one sym "p" $"guard({vec}({i}) > {k}.0, {a}) |> compute" (fun env -> if asB (compare ">" (Array.item i (cells vec env)) number) then env[a].Value else zeroOf sym))
          2, (fun () ->
                let (f, name) = (fresh s "both", fresh s "p")
                (fixedStmt [ name ]
                    [ $"function {f}(x: {tyText sym}, y: {tyText anti}, by: Float64) -> {tyText sym} = x * by + y * y"
                      $"let {name} = {f}({a}, {t}, {k}.0)" ]
                    (fun env -> bind name (tri false (fun p q -> let y = (at t env p q) in arith "+" (arith "*" (at a env p q) number) (arith "*" y y))) env),
                 withVar name sym false s))
          1, (fun () ->
                let (cube, name) = (fresh s "cube", fresh s "s")
                (fixedStmt [ cube; name ]
                    [ $"let {cube} = method_for({vec}, {vec}, {vec}) <@> lambda(x, y, z) where comm(x, y, z) -> x * y * z + x + y + z |> compute"
                      $"let {name} = {cube}({i}, {j}, 0) + reduce({cube}, (+), axes = 3)" ]
                    (fun env ->
                        let v = cells vec env
                        let sumAt p q r = arith "+" (arith "+" (arith "+" (arith "*" (arith "*" (v[p]) (v[q])) (v[r])) (v[p])) (v[q])) (v[r])
                        // the stored cells print in one run, in lexical order
                        let kept = A [| for p in 0 .. 2 do for q in p .. 2 do for r in q .. 2 -> sumAt p q r |]
                        let sum = [ for p in 0 .. 2 do for q in 0 .. 2 do for r in 0 .. 2 -> sumAt p q r ] |> List.reduce (arith "+")
                        env |> bind cube kept |> bind name (arith "+" (sumAt i j 0) sum)),
                 withVar name f64 false s)) ]

/// Filtered arrays as values: masks and their combinations, the present cells of
/// an array kept in a name, read by position, mapped, combined with another array
/// under the same mask, folded and counted; a mask over both axes of the grid, and
/// one over its rows. `held` is a mask and `kept` an array under it from the start.
and private filtered (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let vec, masks = Arr ([ "I" ], f64), Arr ([ "I" ], Boolean)
    let stored ty = varsOf s ty |> List.filter (fun v -> not v.Waits && not v.Assignable)
    let (a, b) = ((pick rng (stored vec)).Name, (pick rng (stored vec)).Name)
    /// The names a statement here made: a mask is a value, not the text of one.
    let maskNames = stored masks |> List.map _.Name |> List.filter (fun n -> n = "held" || n.StartsWith "mask")
    let (m, n) = (pick rng maskNames, pick rng maskNames)
    let (c, under) =
        pick rng (s.Vars |> List.choose (fun v -> match v.Type with Kept mask -> Some (v.Name, mask) | _ -> None))
    /// Another array under the same mask, or the same one.
    let d = (pick rng (varsOf s (Kept under))).Name
    let k = rng.Next(1, 4)
    let i = rng.Next 5
    let number = F (float k)
    let cells name (env: Env) = asA env[name].Value
    /// The present cells of the array `name` holds whole, under a mask of the scope.
    let choose (mask: string) (xs: Value[]) (env: Env) = Array.zip (cells mask env) xs |> Array.filter (fst >> asB) |> Array.map snd
    /// The value at position `at` of a filtered array, 0.0 where it has none.
    let at name mask at (env: Env) =
        let bits = cells mask env
        if asB bits[at] then (cells name env)[bits |> Array.take at |> Array.filter asB |> Array.length] else F 0.0
    let sum (xs: Value[]) = if xs.Length = 0 then raise OutOfRange else Array.reduce (arith "+") xs
    let one ty prefix (text: string) (value: Env -> Value) =
        let name = fresh s prefix
        (fixedStmt [ name ] [ $"let {name} = {text}" ] (fun env -> bind name (value env) env), withVar name ty false s)
    /// A value nothing else reads.
    let shown prefix (text: string) (value: Env -> Value) =
        let name = fresh s prefix
        (fixedStmt [ name ] [ $"let {name} = {text}" ] (fun env -> bind name (value env) env), s)
    let relation = pick rng [ ">"; "<"; ">="; "<=" ]
    let op = pick rng [ "+"; "-"; "*" ]
    let rows (env: Env) = cells "grid" env |> Array.map asA
    weighted rng
        [ 3, (fun () -> one masks "mask" $"mask({a}, lambda(v) -> v {relation} {k}.0)" (fun env -> A (cells a env |> Array.map (fun x -> compare relation x number))))
          2, (fun () -> let word = pick rng [ "&&"; "||" ] in one masks "mask" $"{m} {word} {n}" (fun env -> A (Array.map2 (fun p q -> B (if word = "&&" then asB p && asB q else asB p || asB q)) (cells m env) (cells n env))))
          1, (fun () -> one masks "mask" $"mask({a}, lambda(v) -> contains({b}, v))" (fun env -> A (cells a env |> Array.map (fun x -> B (cells b env |> Array.exists (fun y -> asB (compare "==" x y)))))))
          4, (fun () -> one (Kept m) "k" $"compound({a}, {m})" (fun env -> A (choose m (cells a env) env)))
          2, (fun () -> one (Kept under) "k" $"method_for({c}) <@> lambda(v) -> v * v - {k}.0 |> compute" (fun env -> A (cells c env |> Array.map (fun x -> arith "-" (arith "*" x x) number))))
          2, (fun () -> one (Kept under) "k" $"{c} {op} {d} |> compute" (fun env -> A (Array.map2 (arith op) (cells c env) (cells d env))))
          2, (fun () -> one (Kept under) "k" $"{c} {op} {k}.0 |> compute" (fun env -> A (cells c env |> Array.map (fun x -> arith op x number))))
          2, (fun () -> one (Kept under) "k" $"method_for(zip({c}, {d})) <@> lambda(x, y) -> if x > y then x else y + {k}.0 |> compute" (fun env -> A (Array.map2 (fun x y -> if asB (compare ">" x y) then x else arith "+" y number) (cells c env) (cells d env))))
          3, (fun () -> one f64 "s" $"reduce({c}, (+))" (fun env -> sum (cells c env)))
          2, (fun () -> one f64 "s" $"reduce({c}, (+), {k}.0)" (fun env -> Array.fold (arith "+") number (cells c env)))
          1, (fun () -> one f64 "s" $"reduce({c} * {d}, (+), 0.0)" (fun env -> Array.fold (arith "+") (F 0.0) (Array.map2 (arith "*") (cells c env) (cells d env))))
          2, (fun () -> one i64 "s" $"extents({c})" (fun env -> I (int64 (cells c env).Length)))
          1, (fun () -> one i64 "s" $"reduce(Int64({m}), (+))" (fun env -> I (cells m env |> Array.filter asB |> Array.length |> int64)))
          2, (fun () -> one f64 "s" $"if {under}({i}) then {c}({i}) else 0.0" (at c under i))
          2, (fun () -> one vec "a" $"method_for(range<I>) <@> lambda(i) -> if {under}(i) then {c}(i) else {a}(i) + {k}.0 |> compute" (fun env -> A (cells under env |> Array.mapi (fun p bit -> if asB bit then at c under p env else arith "+" (Array.item p (cells a env)) number))))
          1, (fun () ->
                let (mask, name) = (fresh s "mask", fresh s "k")
                (fixedStmt [ mask; name ]
                    [ $"let {mask} = {m} && mask({a}, lambda(v) -> v {relation} {k}.0)"
                      $"let {name} = compound({b}, {mask})" ]
                    (fun env ->
                        let bits = Array.map2 (fun p x -> B (asB p && asB (compare relation x number))) (cells m env) (cells a env)
                        let env = bind mask (A bits) env
                        bind name (A (choose mask (cells b env) env)) env),
                 s |> withVar mask masks false |> withVar name (Kept mask) false))
          // a mask over both axes keeps cells in row order; its folds are given their start
          2, (fun () ->
                let (name, total, count) = (fresh s "cells", fresh s "s", fresh s "s")
                (fixedStmt [ name; total; count ]
                    [ $"let {name} = compound(grid, mask(grid, lambda(v) -> v {relation} {k}.0))"
                      $"let {total} = reduce({name}, (+), 0.0)"
                      $"let {count} = extents({name})" ]
                    (fun env ->
                        let kept = rows env |> Array.concat |> Array.filter (fun x -> asB (compare relation x number))
                        env |> bind name (A kept) |> bind total (Array.fold (arith "+") (F 0.0) kept) |> bind count (I (int64 kept.Length))),
                 s |> withVar total f64 false |> withVar count i64 false))
          // a mask over the rows keeps whole rows
          2, (fun () ->
                let (name, sums) = (fresh s "rows", fresh s "sums")
                (fixedStmt [ name; sums ]
                    [ $"let {name} = compound(grid, mask(zs, lambda(v) -> v {relation} {k}.0))"
                      $"let {sums} = method_for({name}) <@> lambda(row: Array<Float64 like I>) -> reduce(row * {a}, (+)) |> compute" ]
                    (fun env ->
                        let kept = Array.zip (cells "zs" env) (rows env) |> Array.filter (fun (z, _) -> asB (compare relation z number)) |> Array.map snd
                        env |> bind name (A (kept |> Array.map A)) |> bind sums (A (kept |> Array.map (fun r -> sum (Array.map2 (arith "*") r (cells a env)))))), s))
          1, (fun () -> shown "cells" $"compound(grid, mask(grid, lambda(v) -> v {relation} {k}.0) && mask(grid, lambda(v) -> v != 0.0))" (fun env -> A (rows env |> Array.concat |> Array.filter (fun x -> asB (compare relation x number) && not (isZero x))))) ]

/// Ragged arrays as values: the groups of an array under one set of keys and a
/// ragged literal, mapped cell by cell and row by row, combined with other rows
/// of the same lengths, folded, counted and read. `keys`, `groups` and `uneven`
/// are there from the start.
and private ragged (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let v = (pick rng (varsOf s (Arr ([ "I" ], f64)) |> List.filter (fun v -> not v.Waits && not v.Assignable))).Name
    let (g, shape) = pick rng (s.Vars |> List.choose (fun v -> match v.Type with Ragged shape -> Some (v.Name, shape) | _ -> None))
    /// Rows of the same lengths, or the same ones.
    let h = (pick rng (varsOf s (Ragged shape))).Name
    let perRow = varsOf s (PerRow shape)
    let k = rng.Next(1, 4)
    let number = F (float k)
    let rows name (env: Env) = asA env[name].Value |> Array.map asA
    let first name (env: Env) = (rows name env |> Array.head |> Array.head)
    let cells name (env: Env) = asA env[name].Value
    let sum (xs: Value[]) = Array.reduce (arith "+") xs
    let op = pick rng [ "+"; "-"; "*" ]
    let relation = pick rng [ ">"; "<" ]
    let one ty prefix (text: string) (value: Env -> Value) =
        let name = fresh s prefix
        (fixedStmt [ name ] [ $"let {name} = {text}" ] (fun env -> bind name (value env) env), withVar name ty false s)
    let byRow (kernel: string) (value: Value[] -> Value) =
        one (PerRow shape) "a" $"method_for({g}) <@> lambda(r) -> {kernel} |> compute" (fun env -> A (rows g env |> Array.map value))
    let count (xs: Value[]) = F (float xs.Length)
    weighted rng
        [ 3, (fun () ->
                one (Ragged "keys") "g" $"group_by({v}, keys)" (fun env ->
                    let pairs = Array.zip (cells "ks" env) (cells v env)
                    A [| for key in pairs |> Array.map (fst >> asI) |> Array.distinct do
                           if key >= 0L then A (pairs |> Array.filter (fun (q, _) -> asI q = key) |> Array.map snd) |]))
          2, (fun () -> one (Ragged shape) "g" $"{g} {op} {k}.0 |> compute" (fun env -> A (rows g env |> Array.map (fun r -> A (r |> Array.map (fun x -> arith op x number))))))
          2, (fun () -> one (Ragged shape) "g" $"method_for({g}) <@> lambda(r) -> r * {k}.0 - 1.0 |> compute" (fun env -> A (rows g env |> Array.map (fun r -> A (r |> Array.map (fun x -> arith "-" (arith "*" x number) (F 1.0)))))))
          3, (fun () -> byRow "reduce(r, (+))" sum)
          2, (fun () -> byRow "reduce(r, (+)) / Float64(extents(r))" (fun r -> arith "/" (sum r) (count r)))
          2, (fun () -> byRow "prodsum(r, r)" (fun r -> sum (Array.map2 (arith "*") r r)))
          2, (fun () -> byRow "reduce(r, lambda(x, y) -> if x > y then x else y)" (Array.reduce (fun x y -> if asB (compare ">" x y) then x else y)))
          1, (fun () -> byRow $"r(0) * {k}.0" (fun r -> arith "*" r[0] number))
          1, (fun () -> byRow "Float64(extents(r))" count)
          1, (fun () -> byRow $"if extents(r) {relation} {k} then r(0) else 0.0" (fun r -> if (if relation = ">" then r.Length > k else r.Length < k) then r[0] else F 0.0))
          // (two groupings walk together; two arrays over `RaggedIdx` are refused, BL3027)
          (if shape = "keys" then 2 else 0), (fun () ->
                one (PerRow shape) "a" $"method_for(zip({g}, {h})) <@> lambda(p, q) -> prodsum(p, q) |> compute"
                    (fun env -> A (Array.map2 (fun p q -> sum (Array.map2 (arith "*") p q)) (rows g env) (rows h env))))
          2, (fun () ->
                let (f, name) = (fresh s "span", fresh s "a")
                (fixedStmt [ name ]
                    [ $"function {f}(row: T^1) -> T^0 = reduce(row, (+)) - row(0)"
                      $"let {name} = method_for({g}) <@> {f} |> compute" ]
                    (fun env -> bind name (A (rows g env |> Array.map (fun r -> arith "-" (sum r) r[0]))) env),
                 withVar name (PerRow shape) false s))
          2, (fun () -> one f64 "s" $"{g}(0)(0) + {h}(0)(0)" (fun env -> arith "+" (first g env) (first h env)))
          (if perRow.IsEmpty then 0 else 3), (fun () ->
                let a = (pick rng perRow).Name
                one f64 "s" $"reduce({a}, (+))" (fun env -> sum (cells a env)))
          (if perRow.IsEmpty then 0 else 2), (fun () ->
                let (a, b) = ((pick rng perRow).Name, (pick rng perRow).Name)
                one (PerRow shape) "a" $"{a} * {k}.0 + {b} |> compute" (fun env -> A (Array.map2 (fun x y -> arith "+" (arith "*" x number) y) (cells a env) (cells b env)))) ]

/// Recurrences (`let rec`): one to three steps back, forced by another array,
/// with a condition, of integers, stopped by a `while`, over rows, over the
/// neighbours of the row before, and inside a function. The step axis is `I`, so
/// a recurrence is an array like the others, or `J` for one of rows.
and private recurrence (s: Scope) : Stmt * Scope =
    let rng = s.Rng
    let vec, mat = Arr ([ "I" ], f64), Arr ([ "J"; "I" ], f64)
    let some ty = (pick rng (varsOf s ty |> List.filter (fun v -> not v.Waits && not v.Assignable))).Name
    let (a, b) = (some vec, some vec)
    let k = rng.Next(1, 4)
    let number = F (float k)
    let cells name (env: Env) = asA env[name].Value
    /// The array of a step rule: `step back i` is cell i, `back n` the cell n
    /// steps earlier, zero before the start.
    let run (length: int) (zero: Value) (first: Value) (step: (int -> Value) -> int -> Value) =
        let out = Array.create length zero
        out[0] <- first
        for i in 1 .. length - 1 do out[i] <- step (fun n -> if i - n < 0 then zero else out[i - n]) i
        A out
    let rec' ty prefix (first: string) (guard: string) (step: string -> string) (value: Env -> Value) =
        let (name, i) = (fresh s prefix, fresh s "i")
        let guard = guard.Replace("#", i)
        (fixedStmt [ name ]
            [ $"let rec {name}: {tyText ty} ="
              $"    match {name} with"
              "    | zero -> zero"
              $"    | zero :: {i} -> zero :: {first}"
              $"    | prefix :: {i}{guard} -> prefix :: {(step i)}" ]
            (fun env -> bind name (value env) env),
         withVar name ty false s)
    let scalar first step (value: Env -> Value) = rec' vec "a" first "" step value
    let row (env: Env) name = cells name env
    let rowOf (f: int -> Value) = A (Array.init 5 f)
    let plus, minus, times = arith "+", arith "-", arith "*"
    weighted rng
        [ 3, (fun () ->
                scalar $"{a}(0)" (fun i -> $"prefix({i} - 1) * {k}.0 - {b}({i})")
                    (fun env -> let (x, y) = (cells a env, cells b env) in run 5 (F 0.0) x[0] (fun back i -> minus (times (back 1) number) y[i])))
          3, (fun () ->
                scalar "1.0" (fun i -> $"prefix({i} - 1) + prefix({i} - 2) * {k}.0")
                    (fun _ -> run 5 (F 0.0) (F 1.0) (fun back _ -> plus (back 1) (times (back 2) number))))
          2, (fun () ->
                scalar $"{a}(1)" (fun i -> $"{a}({i}) - prefix({i} - 3) + prefix({i} - 1)")
                    (fun env -> let x = cells a env in run 5 (F 0.0) x[1] (fun back i -> plus (minus x[i] (back 3)) (back 1))))
          2, (fun () ->
                scalar $"{a}(0)" (fun i -> $"if {a}({i}) > {k}.0 then prefix({i} - 1) + {a}({i}) else {b}({i})")
                    (fun env -> let (x, y) = (cells a env, cells b env) in run 5 (F 0.0) x[0] (fun back i -> if asB (compare ">" x[i] number) then plus (back 1) x[i] else y[i])))
          2, (fun () ->
                scalar "2.0" (fun i -> $"prefix({i} - 1) + Float64({i}) * {k}.0")
                    (fun _ -> run 5 (F 0.0) (F 2.0) (fun back i -> plus (back 1) (times (F (float i)) number))))
          2, (fun () ->
                rec' (Arr ([ "I" ], i64)) "n" $"{k}" "" (fun i -> $"if {i} %% 2 == 0 then prefix({i} - 1) - ks({i}) else prefix({i} - 1) * 2 + prefix({i} - 2)")
                    (fun env -> let q = cells "ks" env in run 5 (I 0L) (I (int64 k)) (fun back i -> if i % 2 = 0 then minus (back 1) q[i] else plus (times (back 1) (I 2L)) (back 2))))
          // a `while` that turns false keeps the cell before it to the end
          2, (fun () ->
                rec' vec "a" "1.0" $" while prefix(# - 1) < {k * 4}.0" (fun i -> $"prefix({i} - 1) * 2.0 + 1.0")
                    (fun _ ->
                        let mutable stopped = false
                        run 5 (F 0.0) (F 1.0) (fun back _ ->
                            stopped <- stopped || not (asB (compare "<" (back 1) (F (float (k * 4)))))
                            if stopped then back 1 else plus (times (back 1) (F 2.0)) (F 1.0))))
          3, (fun () ->
                rec' mat "m" a "" (fun i -> $"prefix({i} - 1) * {k}.0 + {b}")
                    (fun env ->
                        let y = row env b
                        run 3 (rowOf (fun _ -> F 0.0)) env[a].Value (fun back _ -> let p = asA (back 1) in rowOf (fun j -> plus (times p[j] number) y[j]))))
          2, (fun () ->
                rec' mat "m" a "" (fun i -> $"(method_for(range<I>) <@> lambda(j) -> if j > 0 then prefix({i} - 1, j - 1) + prefix({i} - 1, j) else {b}(j) |> compute)")
                    (fun env ->
                        let y = row env b
                        run 3 (rowOf (fun _ -> F 0.0)) env[a].Value (fun back _ -> let p = asA (back 1) in rowOf (fun j -> if j > 0 then plus p[j - 1] p[j] else y[j]))))
          1, (fun () ->
                rec' mat "m" a "" (fun i -> $"(method_for(range<I>) <@> lambda(j) -> prefix({i} - 1, j) - prefix({i} - 2, j) + grid({i}, j) |> compute)")
                    (fun env ->
                        let grid = cells "grid" env
                        run 3 (rowOf (fun _ -> F 0.0)) env[a].Value (fun back i ->
                            let (p, q, g) = (asA (back 1), asA (back 2), asA grid[i])
                            rowOf (fun j -> plus (minus p[j] q[j]) g[j]))))
          2, (fun () ->
                let (f, u, v) = (fresh s "settle", fresh s "s", fresh s "s")
                (fixedStmt [ u; v ]
                    [ $"function {f}(x: Float64) -> Float64 = {{"
                      "    let rec state: Array<Float64 like I> ="
                      "        match state with"
                      "        | zero -> zero"
                      "        | zero :: i -> zero :: x"
                      $"        | prefix :: i -> prefix :: prefix(i - 1) * {k}.0 - {a}(i)"
                      "    state(4) + state(1)"
                      "}"
                      $"let {u} = {f}(1.0)"
                      $"let {v} = {f}({u})" ]
                    (fun env ->
                        let x = cells a env
                        let settle first = let st = asA (run 5 (F 0.0) first (fun back i -> minus (times (back 1) number) x[i])) in plus st[4] st[1]
                        let y = settle (F 1.0)
                        env |> bind u y |> bind v (settle y)),
                 s |> withVar u f64 false |> withVar v f64 false))
          1, (fun () ->
                let name = fresh s "s"
                let m = some mat
                (fixedStmt [ name ] [ $"let {name} = reduce({m}, (+), axes = 2) + {a}(4)" ]
                    (fun env -> bind name (plus (cells m env |> Array.collect asA |> Array.reduce plus) (Array.item 4 (cells a env))) env),
                 withVar name f64 false s)) ]

/// The arrays every program starts from.
let private inputs (s: Scope) : Stmt list * Scope =
    let floats n = List.init n (fun _ -> s.Rng.Next(-2, 5))
    let literal (ty: Ty) (xs: int list) = "[" + (xs |> List.map (fun x -> if isFloat ty then $"{x}.0" else string x) |> String.concat ", ") + "]"
    let vector (name: string) (axis: string) (el: Ty) =
        let xs = floats (extentOf axis)
        (fixedStmt [ name ] [ $"let {name}: Array<{tyText el} like {axis}> = {literal el xs}" ]
            (bind name (A (xs |> List.map (fun x -> if isFloat el then F (float x) else I (int64 x)) |> Array.ofList))),
         name, Arr ([ axis ], el))
    let grid =
        let rows = List.init 3 (fun _ -> floats 5)
        (fixedStmt [ "grid" ] [ $"""let grid: Array<Float64 like J, I> = [{rows |> List.map (literal f64) |> String.concat ", "}]""" ]
            (bind "grid" (A [| for r in rows -> A [| for x in r -> F (float x) |] |])),
         "grid", Arr ([ "J"; "I" ], f64))
    let points =
        let ps = List.init 3 (fun _ -> floats 3)
        (fixedStmt [ "pts" ] [ $"""let pts: Array<Pt like J> = [{ps |> List.map (fun p -> $"Pt {{ x = {p[0]}.0, y = {p[1]}.0, n = {p[2]} }}") |> String.concat ", "}]""" ]
            (bind "pts" (A [| for p in ps -> R ("Pt", [ "x", F (float p[0]); "y", F (float p[1]); "n", I (int64 p[2]) ]) |])),
         "pts", Arr ([ "J" ], Struct "Pt"))
    let packed (name: string) (anti: bool) =
        let first p = if anti then p + 1 else p
        let rows = List.init 3 (fun p -> floats (3 - first p))
        let cell p q = if p >= 3 || q < first p then 0.0 else float (List.item (q - first p) rows[p])
        let value p q = if p <= q then cell p q elif anti then -(cell q p) else cell q p
        (fixedStmt [ name ] [ $"""let {name}: {tyText (Packed anti)} = [{rows |> List.map (literal f64) |> String.concat ", "}]""" ]
            (bind name (Tri (anti, Array.init 3 (fun p -> Array.init 3 (fun q -> F (value p q)))))),
         name, Packed anti)
    let made =
        [ yield vector "xs" "I" f64
          yield vector "ys" "I" f64
          yield vector "ks" "I" i64
          yield vector "zs" "J" f64
          yield grid
          // (nor does it take an array of structs)
          if s.Class = "structs" && s.Rng.Next 2 = 0 then yield points
          if s.Class = "symmetric" then
              yield packed "sym" false
              yield packed "anti" true
          if s.Class = "filtered" then
              yield
                  (fixedStmt [ "held" ] [ "let held = mask(ys, lambda(v) -> v > 0.0)" ]
                      (fun env -> bind "held" (A (asA env["ys"].Value |> Array.map (fun y -> B (asF y > 0.0)))) env),
                   "held", Arr ([ "I" ], Boolean))
              yield
                  (fixedStmt [ "kept" ] [ "let kept = compound(xs, held)" ]
                      (fun env -> bind "kept" (A (Array.zip (asA env["held"].Value) (asA env["xs"].Value) |> Array.filter (fst >> asB) |> Array.map snd)) env),
                   "kept", Kept "held")
          if s.Class = "ragged" then
              yield
                  (fixedStmt [ "groups" ] [ "let keys = group_keys(ks)"; "let groups = group_by(xs, keys)" ]
                      (fun env ->
                          // the groups stand in the order of their first member; a negative key is in none
                          let pairs = Array.zip (asA env["ks"].Value |> Array.map asI) (asA env["xs"].Value)
                          let rows = [| for key in Array.distinct (Array.map fst pairs) do if key >= 0L then A (pairs |> Array.filter (fst >> (=) key) |> Array.map snd) |]
                          if rows.Length = 0 then raise OutOfRange
                          bind "groups" (A rows) env),
                   "groups", Ragged "keys")
              let rows = List.init 3 (fun _ -> List.init (s.Rng.Next(1, 4)) (fun _ -> s.Rng.Next(-2, 5)))
              yield
                  (fixedStmt [ "lens"; "uneven" ]
                      [ $"""let lens: Array<Int64 like J> = [{rows |> List.map (List.length >> string) |> String.concat ", "}]"""
                        $"""let uneven: Array<Float64 like J, RaggedIdx<lens>> = [{rows |> List.map (literal f64) |> String.concat ", "}]""" ]
                      (fun env ->
                          env
                          |> bind "lens" (A [| for r in rows -> I (int64 r.Length) |])
                          |> bind "uneven" (A [| for r in rows -> A [| for x in r -> F (float x) |] |])),
                   "uneven", Ragged "uneven") ]
    (made |> List.map (fun (st, _, _) -> st), made |> List.fold (fun s (_, n, t) -> withVar n t false s) s)

/// Program `k` of seed `seed`.
let generate (cls: string) (seed: int) (k: int) : Stmt list =
    let start =
        { Rng = Random(seed * 1000003 + k); Class = cls; Vars = []; Callees = []; Next = ref 0; Locked = Set.empty; Inside = false }
    let (first, s) = inputs start
    first @ fst (statements s (start.Rng.Next(3, 8)) [])

/// What the program prints by the model: each named binding and its value.
/// None: the program leaves the model's range, or (while shrinking) a name is
/// gone.
let modelOf (stmts: Stmt list) : (string * string) list option =
    try
        let env = runAll stmts Map.empty
        Some [ for n in stmts |> List.collect _.Names do
                match printed env[n].Value with
                | Some text -> yield (n, text)
                | None -> () ]
    with
    | OutOfRange | :? Collections.Generic.KeyNotFoundException -> None

/// The program text: the declarations it uses, its statements, and a pin for
/// every value the model knows.
let render (header: string) (stmts: Stmt list) (values: (string * string) list) : string =
    let body = stmts |> List.collect _.Lines
    let rec needed (names: Set<string>) =
        let more = prelude |> List.filter (fun (n, _) -> names.Contains n) |> List.map snd |> identifiers |> Set.union names
        if more = names then names else needed more
    let used = needed (identifiers body)
    let sb = StringBuilder()
    let line (l: string) = sb.Append(l).Append('\n') |> ignore
    line ("// TEST: " + header)
    for (n, text) in prelude do
        if used.Contains n || (n = "Reading" && not (Set.isEmpty (Set.intersect used (set [ "Valid"; "Both"; "Missing" ])))) then line text
    for l in body do line l
    // A waiting array only prints once forced. All generated axes are nonempty.
    // Index after the generated uses so these still exercise deferred execution.
    for n in stmts |> List.choose _.WaitingName do line $"let _ = {n}(0)"
    for (n, v) in values do line $"// EXPECT: {n} = {v}"
    sb.ToString()

// ---------------------------------------------------------------------------
// The lanes
// ---------------------------------------------------------------------------

/// What one lane made of a program.
type LaneResult =
    | Printed of (string * string) list
    /// It stopped at run time: the code.
    | Stopped of string
    /// An internal error, or generated code the back end's compiler rejects.
    | Broken of string
    /// The lane declines the program, or its tool is missing.
    | Declined of string

let laneNames = [ "interp"; "cpp"; "llvm"; "repro"; "nogates" ]

/// Keep the model's absolute/relative tolerance for floats. Integer tokens
/// and the surrounding text must agree exactly.
let private numbers = Regex(@"(?<![\w.])-?\d+(\.\d+)?([eE][-+]?\d+)?")

let sameValue (a: string) (b: string) : bool =
    let sameToken (x: string) (y: string) =
        match Blade.Tests.Expect.isFloatSpelled x, Blade.Tests.Expect.isFloatSpelled y with
        | false, false -> Blade.Tests.Expect.sameInteger x y
        | true, true ->
            let parse (s: string) = Double.Parse(s, Globalization.CultureInfo.InvariantCulture)
            let u, v = parse x, parse y
            Double.IsFinite u && Double.IsFinite v && abs (u - v) <= 1.0e-9 * max 1.0 (max (abs u) (abs v))
        | _ -> false
    let tokens (s: string) = numbers.Matches s |> Seq.map _.Value |> List.ofSeq
    a = b
    || (numbers.Replace(a, "#") = numbers.Replace(b, "#")
        && (let xs, ys = tokens a, tokens b
            xs.Length = ys.Length && List.forall2 sameToken xs ys))

let private withEnv (pins: (string * string option) list) (f: unit -> 'a) : 'a =
    let prior = pins |> List.map (fun (k, _) -> (k, Environment.GetEnvironmentVariable k))
    for (k, v) in pins do Environment.SetEnvironmentVariable(k, Option.toObj v)
    try f ()
    finally for (k, v) in prior do Environment.SetEnvironmentVariable(k, v)

let private reproPins = [ ("BLADE_FP_CONTRACT", Some "off"); ("BLADE_FP_REPRO", Some "1") ]

let private codeIn (text: string) =
    let m = Regex.Match(text, @"BL\d{4}")
    if m.Success then m.Value else "no code"

let private firstErrorLine (text: string) =
    let lines = text.Replace("\r\n", "\n").Split('\n')
    lines |> Array.tryFind (fun l -> l.Contains "error") |> Option.defaultValue lines[0] |> _.Trim()

/// Run one compiled lane of the harness's own pipeline.
let private compiledLane (name: string) (source: string) (dir: string) : LaneResult =
    let r = runFullTest name source dir true
    match r.IRResult, r.RunResult with
    | Error e, _ -> Broken $"the front end refuses it here only: {firstErrorLine e}"
    | Ok _, Ok (0, out) -> Printed (Blade.Tests.BorrowOracle.printedEntries out)
    | Ok _, Ok (_, out) -> Stopped (codeIn out)
    | Ok _, Error e when isSkipNote e -> Declined e
    | Ok _, Error _ when not r.GuardDiagnostics.IsEmpty ->
        Declined (Regex.Replace(r.GuardDiagnostics.Head, @"\(while emitting .*", ""))
    | Ok _, Error e ->
        match r.CompileResult with
        | Error ce when isSkipNote ce -> Declined ce
        | Error ce -> Broken (firstErrorLine ce)
        | Ok _ -> Broken (firstErrorLine e)

let private runLane (lane: string) (name: string) (source: string) (dir: string) : LaneResult =
    match lane with
    | "interp" ->
        withEnv reproPins (fun () ->
            let r = runFullTest name source dir false
            match r.IRResult with
            | Error e -> Broken $"the front end refuses it here only: {firstErrorLine e}"
            | Ok ir ->
                underPipelineLock (fun () ->
                    withLoweredPlans r.LoweredPlans (fun () ->
                        let i = Run.runProgramReading Value.ReadingToday ir name Value.defaultLimits
                        requirePlanTransport i
                        if i.ExitCode = 0 then Printed (Blade.Tests.BorrowOracle.printedEntries i.Stdout)
                        elif i.ExitCode = Run.ExitUnsupported then Declined i.Stderr
                        elif i.ExitCode = Run.ExitInterpBug then Broken (firstErrorLine i.Stderr)
                        else Stopped (codeIn i.Stderr))))
    | "llvm" ->
        setCorpusBackend LlvmBackend
        try compiledLane name source dir
        finally setCorpusBackend CppBackend
    | "repro" -> withEnv reproPins (fun () -> compiledLane name source dir)
    | "nogates" -> withEnv (Optimize.optimizerGates |> List.map (fun g -> (g, Some "0"))) (fun () -> compiledLane name source dir)
    | _ -> compiledLane name source dir

/// The verdict on one program.
type Outcome =
    /// Outside the model's range.
    | Discarded
    | Refused of string list
    /// The lanes that declined, with why.
    | Agrees of (string * string) list
    | AllDeclined of (string * string) list
    | CompilerBug of lane: string * why: string
    | Mismatch of lane: string * why: string
    | PrintSet of string

let private refusal (source: string) : string list option =
    underPipelineLock (fun () ->
        Blade.Runtime.runOnLargeStack (fun () ->
            match fst (Blade.Lowering.lowerFileDiag (Path.Combine(Directory.GetCurrentDirectory(), "__program_gen__.blade")) source) with
            | Error ds -> Some (ds |> List.map _.Code |> List.distinct)
            | Ok _ -> None))

/// The model determines the complete set of observations independently of
/// which lanes accepted the program. Never fold duplicate prints into a map.
let internal judgeLanes (values: (string * string) list) (results: (string * LaneResult) list) =
    let expected = Map.ofList values
    let names = Map.keys expected |> Set.ofSeq
    let wrong (lane, result) =
        match result with
        | Stopped code -> Some (Mismatch (lane, $"{lane} stops ({code}); the program has a value"))
        | Broken why -> Some (CompilerBug (lane, why))
        | Declined _ -> None
        | Printed entries ->
            let seen = entries |> List.map fst |> Set.ofList
            if seen.Count <> entries.Length then Some (PrintSet $"{lane} prints a binding more than once")
            elif names <> seen then
                Some (PrintSet $"""{lane} missing: {String.concat ", " (names - seen)}; unexpected: {String.concat ", " (seen - names)}""")
            else
                entries |> List.tryPick (fun (n, v) ->
                    let want = expected[n]
                    if sameValue want v then None
                    else Some (Mismatch (lane, $"`{n}` is `{v}` on {lane}, `{want}` by the model")))
    match List.tryPick wrong results with
    | Some issue -> issue
    | None ->
        let declined = results |> List.choose (fun (lane, r) -> match r with Declined why -> Some (lane, firstErrorLine why) | _ -> None)
        if declined.Length = results.Length then AllDeclined declined else Agrees declined

/// Judge one program on `lanes`.
let checkProgram (lanes: string list) (dir: string) (name: string) (stmts: Stmt list) : Outcome =
    match modelOf stmts with
    | None -> Discarded
    | Some values ->
        let source = render name stmts values
        match refusal source with
        | Some codes ->
            match codes |> List.tryFind _.StartsWith("BL9") with
            | Some code -> CompilerBug ("front end", code)
            | None -> Refused codes
        | None ->
            let results = lanes |> List.map (fun lane -> (lane, runLane lane name source dir))
            judgeLanes values results

/// Do two verdicts name the same kind of fault, in the same lane? For a
/// compiler bug the message must agree too, names and numbers apart: a shrink
/// must not walk from one bug to another.
let private sameFault (a: Outcome) (b: Outcome) : bool =
    let gist (s: string) = Regex.Replace(Regex.Replace(s, @"[‘'`][^’'`]*[’'`]", "_"), @"\d+", "#")
    match a, b with
    | CompilerBug (la, wa), CompilerBug (lb, wb) -> la = lb && gist wa = gist wb
    | Mismatch (la, wa), Mismatch (lb, wb) -> la = lb && wa.Contains "stops" = wb.Contains "stops"
    | PrintSet _, PrintSet _ -> true
    | Refused a, Refused b -> a = b
    | _ -> false

/// The smallest program the budget finds with the same fault.
let shrink (check: Stmt list -> Outcome) (found: Outcome) (stmts: Stmt list) (budget: int) : Stmt list =
    let mutable trials = 0
    let rec go (current: Stmt list) =
        shorter current
        |> Seq.takeWhile (fun _ -> trials < budget)
        |> Seq.tryFind (fun candidate ->
            modelOf candidate |> Option.isSome
            && (trials <- trials + 1
                sameFault found (check candidate)))
        |> function
            | Some smaller -> go smaller
            | None -> current
    go stmts

// ---------------------------------------------------------------------------
// The block
// ---------------------------------------------------------------------------

type Options =
    { Classes: string list
      Seed: int
      Count: int
      Only: int option
      Lanes: string list
      Out: string
      Emit: bool
      Refusals: bool }

/// The default run: every class five times, three lanes, a minute or two.
let defaults =
    { Classes = classes; Seed = 1; Count = 5 * classes.Length; Only = None; Lanes = [ "interp"; "cpp"; "llvm" ]
      Out = Path.Combine(Path.GetTempPath(), "blade_program_gen_findings"); Emit = false; Refusals = false }

let private classOf (o: Options) (k: int) = o.Classes[k % o.Classes.Length]

let private emitAll (o: Options) (ks: int list) : BlockResult =
    Directory.CreateDirectory o.Out |> ignore
    let mutable written = 0
    for k in ks do
        let stmts = generate (classOf o k) o.Seed k
        match modelOf stmts with
        | None -> ()
        | Some values ->
            written <- written + 1
            File.WriteAllText(Path.Combine(o.Out, $"{classOf o k}_s{o.Seed}_p{k}.blade"), render $"program-gen {classOf o k} seed {o.Seed} program {k}" stmts values)
    printfn "  wrote %d of %d programs to %s (the others leave the model's range)" written ks.Length o.Out
    { Block = "Program Generator"; Passed = 0; Failed = 0; Skipped = ks.Length; FailedNames = [] }

let runProgramGen (o: Options) : BlockResult =
    let ks = match o.Only with Some k -> [ k ] | None -> [ 0 .. o.Count - 1 ]
    printHeader $"""Program Generator (seed {o.Seed}, {ks.Length} programs, lanes {String.concat ", " o.Lanes})"""
    if o.Emit then emitAll o ks
    else
        Directory.CreateDirectory o.Out |> ignore
        let dir = Path.Combine(Path.GetTempPath(), $"blade_program_gen_{Diagnostics.Process.GetCurrentProcess().Id}")
        Directory.CreateDirectory dir |> ignore
        CodeGen.deployRuntimeHeaders dir
        let refused = Collections.Generic.Dictionary<string, int>()
        let declined = Collections.Generic.Dictionary<string, int>()
        let count (d: Collections.Generic.Dictionary<string, int>) key = d[key] <- (match d.TryGetValue key with | true, n -> n + 1 | _ -> 1)
        let mutable agree = 0
        let mutable unexecuted = 0
        let mutable refusals = 0
        let mutable discarded = 0
        let findings = ResizeArray<string * string * Stmt list>()
        for k in ks do
            let cls = classOf o k
            let name = $"program-gen {cls} seed {o.Seed} program {k}"
            let stmts = generate cls o.Seed k
            let check lanes st = checkProgram lanes dir name st
            let found = check o.Lanes stmts
            let report kind why lanes budget =
                let small = shrink (check lanes) found stmts budget
                let file = $"{cls}_s{o.Seed}_p{k}"
                let save (suffix: string) (st: Stmt list) =
                    File.WriteAllText(Path.Combine(o.Out, file + suffix), render name st (modelOf st |> Option.defaultValue []))
                save ".blade" stmts
                save "_min.blade" small
                findings.Add((name, $"{kind}: {why}", small))
                resultLine Fail name $"{kind}: {why}"
            match found with
            | Discarded -> discarded <- discarded + 1
            | Refused codes ->
                refusals <- refusals + 1
                for c in codes do count refused c
                if o.Refusals then
                    let small = shrink (check []) found stmts 400
                    printfn "  %s is refused (%s):" name (String.concat ", " codes)
                    for l in (render "" small []).TrimEnd('\n').Split('\n') |> Array.tail do printfn "        %s" l
            | Agrees lanes | AllDeclined lanes ->
                match found with
                | Agrees _ -> agree <- agree + 1
                | _ -> unexecuted <- unexecuted + 1
                for (lane, why) in lanes do count declined $"{lane}: {why}"
            // the faulty lane alone: a trial then costs one lane
            | CompilerBug (lane, why) -> report "COMPILER-BUG" why (if List.contains lane o.Lanes then [ lane ] else []) 150
            | Mismatch (lane, why) -> report "MISMATCH" why [ lane ] (if lane = "interp" then 400 else 150)
            | PrintSet why -> report "PRINT-SET" why o.Lanes 80
        (try Directory.Delete(dir, true) with :? IOException | :? UnauthorizedAccessException -> ())
        let table (d: Collections.Generic.Dictionary<string, int>) = d |> Seq.sortByDescending _.Value |> Seq.map (fun kv -> $"{kv.Value} x {kv.Key}")
        printfn ""
        if refusals > 0 then printfn "  refused by the front end: %s" (table refused |> String.concat ", ")
        if declined.Count > 0 then
            printfn "  declined by a lane:"
            for l in table declined |> Seq.truncate 20 do printfn "    %s" l
        if findings.Count > 0 then
            printfn "  findings, shrunk (saved under %s):" o.Out
            for (name, detail, small) in findings do
                printfn "    %s -- %s" name detail
                for l in (render "" small (modelOf small |> Option.defaultValue [])).TrimEnd('\n').Split('\n') |> Array.tail do printfn "        %s" l
        printFooter "Program Generator"
            [ $"{agree} passed"; $"{findings.Count} failed"; $"{refusals} refused"; $"{discarded} out of range"; $"{unexecuted} all lanes declined" ]
        { Block = "Program Generator"
          Passed = agree
          Failed = findings.Count
          Skipped = refusals + discarded + unexecuted
          FailedNames = [ for (n, _, _) in findings -> n ] }

/// The words after `test program-gen`. Returns the process exit code.
let dispatchProgramGen (args: string list) : int =
    let words (s: string) = s.Split(',', StringSplitOptions.RemoveEmptyEntries ||| StringSplitOptions.TrimEntries) |> List.ofArray
    let rec parse (o: Options) rest =
        match rest with
        | [] -> Ok o
        | ("--seed" | "--count" | "--only") as flag :: n :: tail ->
            (match flag, Int32.TryParse n with
             | "--seed", (true, v) -> parse { o with Seed = v } tail
             | "--count", (true, v) when v > 0 -> parse { o with Count = v } tail
             | "--only", (true, v) when v >= 0 -> parse { o with Only = Some v } tail
             | _ -> Error $"{flag} does not take '{n}'")
        | "--lanes" :: ls :: tail ->
            (match words ls |> List.filter (fun l -> not (List.contains l laneNames)) with
             | [] when not (words ls).IsEmpty -> parse { o with Lanes = words ls } tail
             | _ -> Error $"""--lanes takes some of {String.concat "," laneNames}, not '{ls}'""")
        | "--out" :: d :: tail -> parse { o with Out = d } tail
        | "--emit" :: tail -> parse { o with Emit = true } tail
        | "--refusals" :: tail -> parse { o with Refusals = true } tail
        | c :: tail when List.contains c classes ->
            parse { o with Classes = (if o.Classes = classes then [ c ] else o.Classes @ [ c ]) } tail
        | w :: _ -> Error $"""unrecognized argument '{w}' (the classes: {String.concat ", " classes})"""
    match parse defaults args with
    | Error e -> eprintfn "test program-gen: %s" e; 2
    | Ok o -> if (runProgramGen o).Failed = 0 then 0 else 1
