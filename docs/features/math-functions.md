# Math functions: whose digits

Status: built. The rules are in [formalism.md](../formalism.md) §2.4. Tests: `blade test vector-math`,
`tests/corpus/intrinsics/7501`,
`9510` to `9515`.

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
| `log10`, `log2`, `log1p`, `expm1`, `erf`, `hypot`, `tan`, `sinh`, `cosh`, `tanh`, `asin`, `acos`, `atan`, `atan2` | the platform's C library |
| `sqrt`, `abs`, `floor`, `ceil`, `round`, `trunc`, `sign`, `min`, `max` | exact, or correctly rounded |
| any of them of a complex number | the platform's C library |
| `x ^ 2.0`, `x ^ n` with an integer `n` | multiplications |

A Float32 argument is computed in Float64 and rounded once. A constant that the compiler folds
(`let static e = exp(1.0)`) is the value the program would compute; it follows the build, not the function
that reads it. `log_base(x, b)` is `log(x) / log(b)`. `blade plan` names the choice under `math-functions`.

The compiled programs of the C++ and LLVM lanes and the interpreter call the same library, so they agree on one
machine; another system's library may answer another last digit.

## Rounding, picking and `pi`

```blade
Unit meters
let x: Array<Float64 like Idx<4>> = [2.5, -1.5, 0.4, 7.0]
let whole = round(x)                    // a half goes to the even neighbour
let cells = Int64(round(x))             // the answer is a float: cast it to index with it
let clipped = min(max(x, 0.0), 3.0)     // two arguments, cell by cell
let largest = reduce(x, max)            // the largest of an array is a fold
let r: Float64<meters> = 2.0
let area = pi * r ^ 2                   // `pi` is the literal 3.141592653589793 by name
// EXPECT: whole = [2.0, -2.0, 0.0, 7.0]
// EXPECT: cells = [2, -2, 0, 7]
// EXPECT: clipped = [2.5, 0.0, 0.4, 3.0]
// EXPECT: largest = 7.0
```

| Name | Rule |
|---|---|
| `round`, `trunc` | to the nearest whole number, a half to the even one; towards zero. Both answer a float, as `floor` and `ceil` do |
| `sign` | -1.0, 1.0, or the zero itself; of a NaN, NaN. A quantity's sign has no unit |
| `min`, `max` | typed as `+` is: integers stay integers, units must agree, nothing converts. A NaN on either side is the answer, and -0.0 is below 0.0 (IEEE 754-2019 `minimum` and `maximum`) |
| `hypot(x, y)` | `sqrt(x^2 + y^2)` without overflow on the way; two lengths give a length |
| `erf`, `log2`, `log1p`, `expm1` | the platform's C library. `log1p(x)` is `log(1 + x)` and `expm1(x)` is `exp(x) - 1`, right for a small `x` |
| `pi` | the literal by name: it takes the width of what stands beside it, and is a Float32 alone. A module that binds or imports a `pi` has its own |

The sum of a row is `sum` of the standard library (`from arrays import sum`), `reduce(row, (+))` by name.

There is no `isnan`, by design. With the NaN rule on (`BLADE_NAN_POISON=on`, off by default; formalism §2.4) a program
stops with BL8018 where a NaN would be stored, shown or used to decide something, and `x != x` on a NaN is such a
decision. Test the operands instead: `if y == 0.0 then ... else x / y`. With the rule off a NaN is a number like any
other, and `x != x` finds it.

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

- Blade's own versions of the other functions and of the complex ones. `erf`, `log2`, `log1p`, `expm1` and `hypot`
  are one call per cell.
- In the LLVM lane, a `reduce(xs, max)` of floats in Blade's own vector form: it is a plain loop there.
- `max` or `min` of an array alone (`max(xs)`): write `reduce(xs, max)`.
- Vectors on Windows and ARM64: the functions are the same there, one cell at a time.
