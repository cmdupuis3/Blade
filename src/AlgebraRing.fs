// Shared exact polynomial operations. The callers own their admission and work bounds.
module internal Blade.AlgebraRing

/// An exact rational (BigInteger numerator / positive denominator, reduced).
type Q = { Num: System.Numerics.BigInteger; Den: System.Numerics.BigInteger }

module Rat =
    let make (n: System.Numerics.BigInteger) (d: System.Numerics.BigInteger) : Q =
        let g = System.Numerics.BigInteger.GreatestCommonDivisor(n, d)
        let g = if g.IsZero then System.Numerics.BigInteger.One else g
        let s = if d.Sign < 0 then System.Numerics.BigInteger.MinusOne else System.Numerics.BigInteger.One
        { Num = s * n / g; Den = s * d / g }
    let ofInt (i: int64) = make (System.Numerics.BigInteger i) System.Numerics.BigInteger.One
    let zero = ofInt 0L
    let one = ofInt 1L
    /// A finite double is a dyadic rational: exact.
    let ofFloat (f: float) : Q option =
        if not (System.Double.IsFinite f) then None
        else
            let bits = System.BitConverter.DoubleToInt64Bits f
            let neg = bits < 0L
            let exp = int ((bits >>> 52) &&& 0x7FFL)
            let mant = bits &&& 0xFFFFFFFFFFFFFL
            if exp = 0 && mant = 0L then Some zero
            else
                let m, e = if exp = 0 then mant, -1074 else (mant ||| (1L <<< 52)), exp - 1075
                let mb = System.Numerics.BigInteger m
                let mb = if neg then -mb else mb
                if e >= 0 then Some (make (mb * System.Numerics.BigInteger.Pow(2I, e)) System.Numerics.BigInteger.One)
                else Some (make mb (System.Numerics.BigInteger.Pow(2I, -e)))
    let add (a: Q) (b: Q) = make (a.Num * b.Den + b.Num * a.Den) (a.Den * b.Den)
    let mul (a: Q) (b: Q) = make (a.Num * b.Num) (a.Den * b.Den)
    let neg (a: Q) = { a with Num = -a.Num }
    let isZero (a: Q) = a.Num.IsZero
    let inv (a: Q) = make a.Den a.Num
    let compare (a: Q) (b: Q) = sign (a.Num * b.Den - b.Num * a.Den)
    let render (a: Q) = if a.Den.IsOne then a.Num.ToString() else a.Num.ToString() + "/" + a.Den.ToString()

/// A polynomial: monomial (sorted atom keys with multiplicity) -> coefficient.
type Poly = Map<string list, Q>

module Pn =
    let constQ (q: Q) : Poly = if Rat.isZero q then Map.empty else Map.ofList [ ([], q) ]
    let atom (key: string) : Poly = Map.ofList [ ([ key ], Rat.one) ]
    let add (a: Poly) (b: Poly) : Poly =
        b |> Map.fold (fun acc m c ->
            let c' = match Map.tryFind m acc with Some c0 -> Rat.add c0 c | None -> c
            if Rat.isZero c' then Map.remove m acc else Map.add m c' acc) a
    let neg (a: Poly) : Poly = a |> Map.map (fun _ c -> Rat.neg c)
    let mul (a: Poly) (b: Poly) : Poly =
        Seq.fold (fun acc (KeyValue (ma, ca)) ->
            Seq.fold (fun acc (KeyValue (mb, cb)) ->
                add acc (Map.ofList [ (List.sort (ma @ mb), Rat.mul ca cb) ])) acc b) Map.empty a
    let size (a: Poly) = a |> Seq.sumBy (fun (KeyValue (m, _)) -> 1 + m.Length)
    /// Canonical text: monomials in key order (Map order is canonical).
    let render (a: Poly) : string =
        if a.IsEmpty then "0"
        else
            a |> Seq.map (fun (KeyValue (m, c)) -> Rat.render c + "*" + String.concat "*" m)
            |> String.concat " + "
    /// The canonical sign class of `a`: (a', s) with a = s * a', a' the
    /// smaller rendering of a and -a. An even function f has f(a) = f(a'),
    /// an odd one f(a) = s * f(a').
    let canonicalSign (a: Poly) : Poly * bool =
        let ra = render a
        let rn = render (neg a)
        if System.String.CompareOrdinal(ra, rn) <= 0 then (a, false) else (neg a, true)
    /// A non-zero constant.
    let isConstant (a: Poly) = a.Count = 1 && (Seq.head a).Key.IsEmpty
    /// The term counts past which the operations below give up.
    let private cap = 512
    let private times (a: Poly) (b: Poly) : Poly option =
        if a.Count * b.Count > 20000 then None
        else
            let p = mul a b
            if p.Count > cap then None else Some p
    let private power (a: Poly) (n: int) : Poly option =
        List.replicate n a |> List.fold (fun acc x -> acc |> Option.bind (fun p -> times p x)) (Some (constQ Rat.one))
    let private countOf (k: string) (m: string list) = m |> List.filter ((=) k) |> List.length
    /// Each monomial of `a` that holds `n` factors `k` multiplied by `f n`
    /// with those factors removed.
    let private replaceAtom (k: string) (f: int -> Poly option) (a: Poly) : Poly option =
        a |> Map.fold (fun acc m c ->
            acc |> Option.bind (fun sum ->
                let n = countOf k m
                let rest = Map.ofList [ (List.filter ((<>) k) m, c) ]
                f n |> Option.bind (times rest) |> Option.bind (fun p ->
                    let s = add sum p
                    if s.Count > cap then None else Some s))) (Some Map.empty)
    /// `a` over one common denominator: (N, M) with a = N / M, where neither
    /// holds an `inv[q]` factor (`reg` gives the q of each). None past the caps.
    let rec clearDenominators (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : (Poly * Poly) option =
        let rec go (n: Poly) (m: Poly) (fuel: int) =
            match n |> Seq.tryPick (fun kv -> kv.Key |> List.tryFind (fun k -> k.StartsWith "inv[" && reg.ContainsKey k)) with
            | None -> Some (n, m)
            | Some _ when fuel = 0 -> None
            | Some k ->
                // 1 / q = mq / nq once q itself is cleared.
                match clearDenominators reg reg[k] with
                | Some (nq, mq) when not nq.IsEmpty ->
                    let top = n |> Seq.map (fun kv -> countOf k kv.Key) |> Seq.max
                    let cleared =
                        replaceAtom k (fun c ->
                            match power mq c, power nq (top - c) with
                            | Some x, Some y -> times x y
                            | _ -> None) n
                    (match cleared, power nq top |> Option.bind (times m) with
                     | Some n', Some m' -> go n' m' (fuel - 1)
                     | _ -> None)
                | _ -> None
        go a (constQ Rat.one) 12
    /// `sqrt(p) * sqrt(p)` as p and `|p| * |p|` as p * p, everywhere in `a`.
    let private squares (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : Poly =
        let rec go (a: Poly) (fuel: int) =
            let twice =
                if fuel = 0 then None
                else
                    a |> Seq.tryPick (fun kv ->
                        kv.Key |> List.tryFind (fun k -> (k.StartsWith "sqrt[" || k.StartsWith "abs[") && reg.ContainsKey k && countOf k kv.Key >= 2))
            match twice with
            | None -> a
            | Some k ->
                let square = if k.StartsWith "sqrt[" then Some reg[k] else times reg[k] reg[k]
                match square |> Option.bind (fun s -> replaceAtom k (fun c -> power s (c / 2) |> Option.bind (fun p -> if c % 2 = 1 then times p (atom k) else Some p)) a) with
                | Some a' -> go a' (fuel - 1)
                | None -> a
        go a 8
    /// Is `a` zero as a rational function (wherever its denominators are not)?
    let vanishes (reg: System.Collections.Generic.Dictionary<string, Poly>) (a: Poly) : bool =
        let a = squares reg a
        a.IsEmpty
        || (match clearDenominators reg a with
            | Some (n, _) -> (squares reg n).IsEmpty
            | None -> false)
    /// `d` rewritten by the equation `eq = 0`: an atom that `eq` holds once,
    /// alone, with coefficient 1 or -1, is replaced by what it equals (and
    /// |u| = |v| also replaces u * u by v * v). `d` itself when there is none.
    let modulo (reg: System.Collections.Generic.Dictionary<string, Poly>) (eq: Poly) (d: Poly) : Poly =
        let unit (c: Q) = c = Rat.one || c = Rat.neg Rat.one
        // An atom, up to sign (its square is what counts).
        let single (p: Poly) =
            match List.ofSeq p with
            | [ kv ] when unit kv.Value -> (match kv.Key with [ k ] -> Some k | _ -> None)
            | _ -> None
        let byAbs (d: Poly) =
            match List.ofSeq eq with
            | [ x; y ] when x.Value = Rat.neg y.Value && unit x.Value ->
                (match x.Key, y.Key with
                 | [ kx ], [ ky ] when kx.StartsWith "abs[" && ky.StartsWith "abs[" && reg.ContainsKey kx && reg.ContainsKey ky ->
                     let replace (u: Poly) (v: Poly) =
                         single u |> Option.bind (fun k ->
                             times v v |> Option.bind (fun s ->
                                 replaceAtom k (fun c -> power s (c / 2) |> Option.bind (fun p -> if c % 2 = 1 then times p (atom k) else Some p)) d))
                     replace reg[kx] reg[ky] |> Option.orElseWith (fun () -> replace reg[ky] reg[kx]) |> Option.defaultValue d
                 | _ -> d)
            | _ -> d
        let solvable =
            eq |> Seq.tryPick (fun kv ->
                match kv.Key with
                | [ k ] when unit kv.Value && (eq |> Seq.sumBy (fun o -> countOf k o.Key)) = 1 -> Some (k, kv.Value)
                | _ -> None)
        let d = byAbs d
        match solvable with
        | None -> d
        | Some (k, c) ->
            let rest = Map.remove [ k ] eq
            let value = if c = Rat.one then neg rest else rest
            replaceAtom k (power value) d |> Option.defaultValue d
