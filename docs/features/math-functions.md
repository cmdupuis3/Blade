# Math functions: whose digits

Status: built. The rules are in [formalism.md](../formalism.md) §2.4. Tests: `blade test vector-math`,
`tests/corpus/intrinsics/7501`.

`exp`, `log`, `sin`, `cos` and `^` with a floating exponent are Blade's own functions. They give the same
bits in all three lanes, on every system, and at every place in an array, and a loop computes several cells
at once.

```blade
type I = Idx<100>
let x: Array<Float64 like I> = method_for(range<I>) <@> lambda(i) -> Float64(i) * 0.1 |> compute
let y = method_for(x) <@> lambda(u) -> exp(-u) * sin(u) |> compute      // in vectors
let one: Float64 = 1.0
let alone = exp(-one) * sin(one) == y(10)
// EXPECT: alone = true

function strict(u: Float64) where repro -> Float64 = exp(u)             // the platform's exp
```

## Who computes what

| Call | Value |
|---|---|
| `exp`, `log`, `sin`, `cos`, `x ^ y` with a floating `y`, of real numbers | Blade's own function |
| the same inside a `where repro` function, or under `BLADE_FP_REPRO=1` or `BLADE_MATH=libm` | the platform's C library |
| `log10`, `tan`, `sinh`, `cosh`, `tanh`, `asin`, `acos`, `atan`, `atan2` | the platform's C library |
| any of them of a complex number | the platform's C library |
| `x ^ 2.0`, `x ^ n` with an integer `n` | multiplications |

A Float32 argument is computed in Float64 and rounded once. A constant that the compiler folds
(`let static e = exp(1.0)`) is the value the program would compute; it follows the build, not the function
that reads it. `log_base(x, b)` is `log(x) / log(b)`. `blade plan` names the choice under `math-functions`.

## How far off

Largest error found, in units in the last place, against the 113-bit functions of libquadmath, over 60
million arguments in each of five ranges per function:

| Function | Worst found | Stated bound |
|---|---|---|
| `exp` | 0.606 | 0.65 |
| `log` | 0.755 | 0.8 |
| `sin` | 0.797 | 0.85 |
| `cos` | 0.796 | 0.85 |
| `x ^ y` | 0.628 | 0.7 |
| `exp` and `x ^ y`, subnormal results | 0.789 | 0.85 |

These are measurements, not proofs. A correctly rounded function would have 0.5.

## Not built

- Blade's own versions of the other functions and of the complex ones.
- Vectors on Windows and ARM64: the functions are the same there, one cell at a time.
