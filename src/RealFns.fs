/// The real functions the compiler itself evaluates -- a `let static`, a literal, a claim tried on samples, the
/// interpreter -- where .NET has no function that is the compiled program's: `erf`, `log2`, `log1p`, `expm1` and `hypot`
/// are the platform's C library (Platforms.ensureNativeResolver binds it), as formalism 2.4 says of every intrinsic
/// that is not Blade's own. The others are exact. Every table that names an intrinsic reads the maps at the end.
module Blade.RealFns

open System
open System.Runtime.InteropServices

module private Libm =
    [<Literal>]
    let Library = Blade.Platforms.libmImportName
    [<DllImport(Library, CallingConvention=CallingConvention.Cdecl)>]
    extern double erf(double x)
    [<DllImport(Library, CallingConvention=CallingConvention.Cdecl)>]
    extern double log2(double x)
    [<DllImport(Library, CallingConvention=CallingConvention.Cdecl)>]
    extern double log1p(double x)
    [<DllImport(Library, CallingConvention=CallingConvention.Cdecl)>]
    extern double expm1(double x)
    [<DllImport(Library, CallingConvention=CallingConvention.Cdecl)>]
    extern double hypot(double x, double y)

let private bound (f: 'a -> 'b) : 'a -> 'b = fun x -> Blade.Platforms.ensureNativeResolver (); f x

/// The nearest whole number, a half to the even neighbour (IEEE 754 roundToIntegralTiesToEven).
let round (x: float) : float = Math.Round (x, MidpointRounding.ToEven)
/// 1.0, -1.0, or the number itself where it is a zero or a NaN.
let sign (x: float) : float = if x > 0.0 then 1.0 elif x < 0.0 then -1.0 else x
/// IEEE 754-2019 minimum and maximum, which are .NET's: a NaN operand gives NaN, and -0.0 is below 0.0. Both are
/// commutative and associative exactly.
let minimum (a: float) (b: float) : float = Math.Min (a, b)
let maximum (a: float) (b: float) : float = Math.Max (a, b)
let hypot (a: float) (b: float) : float = bound (fun (a, b) -> Libm.hypot (a, b)) (a, b)

/// The one-argument functions by name (the double function; a Float32 is rounded once by the caller).
let unary : Map<string, float -> float> =
    Map.ofList [
        "erf", bound (fun x -> Libm.erf x); "log2", bound (fun x -> Libm.log2 x)
        "log1p", bound (fun x -> Libm.log1p x); "expm1", bound (fun x -> Libm.expm1 x)
        "round", round; "trunc", (fun (x: float) -> Math.Truncate x); "sign", sign ]

/// The two-argument ones.
let binary : Map<string, float -> float -> float> =
    Map.ofList [ "hypot", hypot; "min", minimum; "max", maximum ]

/// `min` and `max` of two integers, by name.
let integerPick (name: string) (a: int64) (b: int64) : int64 = if name = "min" then min a b else max a b
