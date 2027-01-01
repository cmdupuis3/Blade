/// Blade's own exp, log, sin, cos and pow (docs/formalism.md section 2.4): src/cpp/blade_math_body.h, operation for operation, for the
/// interpreter and for constants the compiler computes. The two files change together, and `blade test vector-math`
/// compares their bits. .NET fuses nothing by itself.
module Blade.BladeMath

open System
open Blade.BladeMathConstants

/// a b + c rounded once, in integers (blade_bm_softfma), for a processor without the instruction, where .NET would ask
/// the C runtime.
let softFma (a: float) (b: float) (c: float) : float =
    let part (x: float) : struct (uint64 * int * uint64) =
        let u = BitConverter.DoubleToUInt64Bits x
        let e = int (u >>> 52) &&& 2047
        let m = if e = 0 then u &&& 0x000fffffffffffffUL else (u &&& 0x000fffffffffffffUL) ||| 0x0010000000000000UL
        if m = 0UL then struct (0UL, 0, u >>> 63)
        else
            let z = Numerics.BitOperations.LeadingZeroCount m - 11
            struct (m <<< z, (if e = 0 then 1 else e) - 1075 - z, u >>> 63)
    let struct (ma, ea, sa) = part a
    let struct (mb, eb, sb) = part b
    let struct (mc, ec, sc) = part c
    if not (Double.IsFinite a && Double.IsFinite b && Double.IsFinite c) || ma = 0UL || mb = 0UL then a * b + c
    elif mc = 0UL then a * b
    else
        let u (x: uint64) = UInt128 (0UL, x)
        let one = u 1UL
        let mutable p = (u ma * u mb) <<< 20
        let mutable q = u mc <<< 72
        let mutable ep = ea + eb - 20
        let mutable eq = ec - 72
        let mutable sp = sa ^^^ sb
        let mutable sq = sc
        if ep < eq || (ep = eq && p < q) then
            let t = p in p <- q; q <- t
            let t = ep in ep <- eq; eq <- t
            let t = sp in sp <- sq; sq <- t
        let gap = ep - eq
        if gap > 126 then q <- one
        elif gap > 0 then q <- (q >>> gap) ||| (if (q &&& ((one <<< gap) - one)) <> UInt128.Zero then one else UInt128.Zero)
        let s = if sp = sq then p + q elif p >= q then p - q else (sp <- sq; q - p)
        if s = UInt128.Zero then 0.0
        else
            let msb = 127 - int (UInt128.LeadingZeroCount s)
            let cut = max (max (msb - 52) (-1074 - ep)) 0
            let r =
                if cut = 0 then uint64 s
                elif cut > 127 then 0UL
                else
                    let rest = s &&& ((one <<< cut) - one)
                    let half = one <<< (cut - 1)
                    let r = uint64 (s >>> cut)
                    if rest > half || (rest = half && r &&& 1UL = 1UL) then r + 1UL else r
            let x = ep + cut
            let scale =
                if x > 1023 then 0x7fe0000000000000UL
                elif x >= -1022 then uint64 (x + 1023) <<< 52
                else 1UL <<< (x + 1074)
            let y = float (int64 r) * BitConverter.UInt64BitsToDouble scale
            if sp = 1UL then -y else y

let inline private fma (a: float) (b: float) (c: float) : float =
    if Runtime.Intrinsics.X86.Fma.IsSupported || Runtime.Intrinsics.Arm.AdvSimd.IsSupported then Math.FusedMultiplyAdd (a, b, c)
    else softFma a b c
let inline private d (bits: uint64) = BitConverter.UInt64BitsToDouble bits
let inline private bitsOf (x: float) = BitConverter.DoubleToInt64Bits x
let inline private ofBits (i: int64) = BitConverter.Int64BitsToDouble i

/// 1.5 * 2^52: adding it rounds to an integer, whose low bits are then the sum's.
let private shift = 6755399441055744.0
let private shiftBits = 0x4338000000000000L

/// exp(x) = 2^(k/8) (1 + r + r^2 P(r)), k = 8 x / ln 2 rounded; `more` is what pow adds to x.
let private expsum (x: float) (more: float) (plain: bool) (far: bool) : float =
    let kd = fma x (d EXP_INVSTEP) shift
    let k = kd - shift
    let r = fma k (-(d EXP_STEPHI)) x
    let r = fma k (-(d EXP_STEPLO)) r
    let r = if plain then r else r + more
    let r2 = r * r
    let a = fma r (d EXP_C[1]) (d EXP_C[0])
    let b = fma r (d EXP_C[3]) (d EXP_C[2])
    let c = fma r (d EXP_C[5]) (d EXP_C[4])
    let p = fma r2 (fma r2 c b) a
    let q = bitsOf kd
    let i = int (q &&& 7L)
    let s = fma r2 p (r + d EXP_TLO[i])
    if not far then
        let t = ofBits (int64 EXP_T[i] + (q <<< 49))
        fma t s t
    else
        let t = ofBits (int64 EXP_T[i] + ((q &&& 7L) <<< 49))
        let u = ((q - shiftBits) + 2048L * 8L) >>> 3
        let h = u >>> 1
        fma t s t * ofBits ((h - 1L) <<< 52) * ofBits ((u - h - 1L) <<< 52)

let exp (x: float) : float =
    let far = not (abs x <= 708.0)
    let x = if far && x > 710.0 then 710.0 elif far && -746.0 > x then -746.0 else x
    expsum x 0.0 true far

/// log(x) = k ln 2 + log c + log1p(r), x = 2^k z, r = z / c - 1.
let log (x: float) : float =
    if Double.IsNaN x || x < 0.0 then nan
    elif x = 0.0 then -infinity
    elif Double.IsPositiveInfinity x then x
    else
        let small = x < 2.2250738585072014e-308
        let ix = if small then bitsOf (x * 4503599627370496.0) else bitsOf x
        let off = ix - 0x3fe6000000000000L
        let z = ofBits (ix - (off &&& 0xfff0000000000000L))
        let k = float (off >>> 52)
        let k = if small then k - 52.0 else k
        let i = int ((off >>> 46) &&& 63L)
        let r = fma z (d LOG_INVC[i]) -1.0
        let w = fma k (d LOG_LN2HI) (d LOG_LOGC[i])
        let hi = w + r
        let lo = fma k (d LOG_LN2LO) ((w - hi) + r)
        let r2 = r * r
        let r4 = r2 * r2
        let a = fma r (d LOG_C[1]) (d LOG_C[0])
        let b = fma r (d LOG_C[3]) (d LOG_C[2])
        let c = fma r (d LOG_C[5]) (d LOG_C[4])
        let p = fma r4 (fma r2 (d LOG_C[6]) c) (fma r2 b a)
        hi + fma r2 p lo

/// a = q pi/2 + r + t for a > 2^20 (blade_bm_reduce): the 192 binary digits of 2/pi that decide, times a's mantissa.
let private reduce (a: float) : struct (int64 * float * float) =
    let bits = bitsOf a
    let m = (uint64 bits &&& 0x000fffffffffffffUL) ||| 0x0010000000000000UL
    let skip = int (bits >>> 52) - 1075 + 62
    let word, sh = skip >>> 6, skip &&& 63
    let digit j =
        let w = SIN_2OPI
        if sh = 0 then w[word + j] else (w[word + j] <<< sh) ||| (w[word + j + 1] >>> (64 - sh))
    let struct (d0, d1, d2) = struct (digit 0, digit 1, digit 2)
    let mutable p1lo = 0UL
    let mutable p2lo = 0UL
    let p1hi = Math.BigMul (m, d1, &p1lo)
    let p2hi = Math.BigMul (m, d2, &p2lo)
    let l = p1lo + p2hi
    let h = m * d0 + p1hi + (if l < p1lo then 1UL else 0UL)
    let q = int64 (h >>> 62)
    let h, l = (h <<< 2) ||| (l >>> 62), (l <<< 2) ||| (p2lo >>> 62)
    let neg = h >>> 63 <> 0UL
    let q = if neg then q + 1L else q
    let l' = if neg then ~~~l + 1UL else l
    let h = if neg then ~~~h + (if l' = 0UL then 1UL else 0UL) else h
    let l = l'
    let z = if h <> 0UL then Numerics.BitOperations.LeadingZeroCount h else 63
    let h, l = if z > 0 then (h <<< z) ||| (l >>> (64 - z)), l <<< z else h, l
    let hd = float (int64 (h >>> 11)) * ofBits (int64 (1023 - 53 - z) <<< 52)
    let ld = float (int64 (((h &&& 0x7ffUL) <<< 42) ||| (l >>> 22))) * ofBits (int64 (1023 - 106 - z) <<< 52)
    let ph, pl = d SIN_PIO2_H, d SIN_PIO2_L
    let rh = hd * ph
    let rl = fma hd ph (-rh) + fma hd pl (ld * ph)
    let s = rh + rl
    let e = (rh - s) + rl
    if neg then struct (q, -s, -e) else struct (q, s, e)

/// sin (`turn` 0) or cos (`turn` 1) of a >= 0: a = q pi/2 + r + t.
let private sincos (a: float) (turn: int64) : float =
    let struct (q, r, t) =
        if a > 1048576.0 then reduce a
        else
            let kd = fma a (d SIN_INVPIO2) shift
            let n = kd - shift
            let r0 = fma n (-(d SIN_PIO2_1)) a
            let w = n * d SIN_PIO2_2
            let r = r0 - w
            struct (bitsOf kd, r, fma n (-(d SIN_PIO2_3)) ((r0 - r) - w))
    let q = q + turn
    let z = r * r
    let z2 = z * z
    let h = 0.5 * z
    let poly (c: uint64[]) = fma z2 (fma z2 (fma z (d c[5]) (d c[4])) (fma z (d c[3]) (d c[2]))) (fma z (d c[1]) (d c[0]))
    let y =
        if q &&& 1L = 0L then r + fma (r * z) (poly SIN_S) (fma (-h) t t)
        else
            let u = 1.0 - h
            u + fma z2 (poly SIN_C) (fma (-r) t ((1.0 - u) - h))
    if q &&& 2L = 0L then y else -y

let sin (x: float) : float =
    if Double.IsNaN x || Double.IsInfinity x then nan
    elif bitsOf x < 0L then -(sincos (-x) 0L)
    else sincos x 0L

let cos (x: float) : float =
    if Double.IsNaN x || Double.IsInfinity x then nan else sincos (abs x) 1L

/// y log(x) as a sum of two, for a normal positive x given by its bits (`extra`: added to its exponent).
let private ylogx (ix: int64) (extra: float) (y: float) : struct (float * float) =
    let off = ix - 0x3fe6000000000000L
    let z = ofBits (ix - (off &&& 0xfff0000000000000L))
    let k = float (off >>> 52) + extra
    let i = int ((off >>> 46) &&& 63L)
    let r = fma z (d POW_INVC[i]) -1.0
    let t1 = fma k (d LOG_LN2HI) (d POW_LOGC[i])
    let t2 = t1 + r
    let e1 = fma k (d LOG_LN2LO) (d POW_LOGCLO[i])
    let e2 = (t1 - t2) + r
    let m = -0.5 * r
    let m2 = r * m
    let e3 = fma m r (-m2)
    let t3 = t2 + m2
    let e4 = (t2 - t3) + m2
    let r2 = r * r
    let r4 = r2 * r2
    let a = fma r (d POW_C[1]) (d POW_C[0])
    let b = fma r (d POW_C[3]) (d POW_C[2])
    let c = fma r (d POW_C[5]) (d POW_C[4])
    let e = fma r (d POW_C[7]) (d POW_C[6])
    let p = fma r4 (fma r2 e c) (fma r2 b a)
    let e = (((e1 + e2) + e3) + e4) + (r * r2) * p
    let lh = t3 + e
    let ll = (t3 - lh) + e
    let hi = y * lh
    struct (hi, fma y ll (fma y lh (-hi)))

let pow (x: float) (y: float) : float =
    let ax, ay = abs x, abs y
    if y = 0.0 || x = 1.0 then 1.0
    elif Double.IsNaN x || Double.IsNaN y then nan
    elif Double.IsInfinity ay then
        if ax = 1.0 then 1.0 elif (ax < 1.0) = (y < 0.0) then infinity else 0.0
    else
        // every double from 2^53 on is an even integer
        let small = ay < 9007199254740992.0
        let whole = not small || float (int64 ay) = ay
        let odd = small && whole && int64 ay &&& 1L = 1L
        let sign = if odd && bitsOf x < 0L then -1.0 else 1.0
        if ax = 0.0 then sign * (if y < 0.0 then infinity else 0.0)
        elif Double.IsInfinity ax then sign * (if y < 0.0 then 0.0 else infinity)
        elif x < 0.0 && not whole then nan
        else
            // from 2^64 on every power overflows, underflows or is 1
            let v = if ay > 18446744073709551616.0 then (if y < 0.0 then -18446744073709551616.0 else 18446744073709551616.0) else y
            let sub = ax < 2.2250738585072014e-308
            let struct (hi, lo) = ylogx (bitsOf (if sub then ax * 4503599627370496.0 else ax)) (if sub then -52.0 else 0.0) v
            let far = not (abs hi <= 708.0)
            if hi > 710.0 then sign * expsum 710.0 0.0 false far
            elif hi < -746.0 then sign * expsum -746.0 0.0 false far
            else sign * expsum hi lo false far

let private ofOneArgument : (string * (float -> float)) list = [ "exp", exp; "log", log; "sin", sin; "cos", cos ]

/// The functions Blade defines itself.
let names : string list = List.map fst ofOneArgument @ [ "pow" ]

/// Blade's own function of one argument with that name, if it has one.
let tryFind (name: string) : (float -> float) option =
    ofOneArgument |> List.tryPick (fun (n, f) -> if n = name then Some f else None)

/// `x ^ y` with a floating exponent in a constant: what the running program computes in this build.
let powOfBuild (x: float) (y: float) : float =
    if y = 2.0 then x * x elif Blade.Toolchain.platformMath () then Math.Pow (x, y) else pow x y
