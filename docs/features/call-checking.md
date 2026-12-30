# What a call checks

Status: built. Every call goes through one check: a direct call, a call through a module name
(`Lib.f(x)`), a call through an alias (`let g = f`), and the operands of `f >> g`. The rules for types,
units and index types themselves are in [formalism.md](../formalism.md) §2 and §3; this page says what
happens when an argument meets a parameter. Tests: `tests/corpus/functions/`, `diagnostics/`.

## The rules

An argument must already be what the parameter declares.

| Checked | If it fails |
|---|---|
| Rank: a `T^1` takes one axis, a `T^0` takes a scalar, a bare `T` any rank; one letter is one element type (BL3024) | BL3001. A call neither broadcasts nor reduces a parameter whose rank is declared |
| Element type | BL3001, or BL3020 where a cast would fix it. Nothing converts, not even Float32 to Float64: write `Float64(x)`. A literal takes the parameter's width |
| Units | BL3006, BL3010; BL3041 where nothing writes the unit of the result |
| Index type: a `Nat<Lon>` is not a `Nat<Lat>`, even at the same length | BL3001 |
| Fixed length: `Idx<5>` against `Idx<3>` | BL3016 |
| Two arguments the body walks together | BL3016 for different lengths, BL3027 for different named axes. Passing two such arrays at one `T^1` is no error by itself |
| `mut` parameters: writable, and not also passed as another argument | BL4005 |

```blade rejects
type Lat = Idx<3>
type Lon = Idx<3>
function pick(i: Nat<Lat>) -> Int64 = i
let r = pick((1 : Lon))
// ERROR: BL3001
```

The last two rows look inside the function. Here `cov` pairs up the cells of its two arguments, so a
series over days cannot be combined with one over hours just because both have three cells:

```blade rejects
type Day = Idx<3>
type Hour = Idx<3>
let d: Array<Float64 like Day> = [1.0, 2.0, 3.0]
let h: Array<Float64 like Hour> = [1.0, 2.0, 4.0]
function mean(x: T^1) -> T^0 = reduce(x, (+)) / Float64(extents(x))
function cov(a: T^1, b: T^1) = mean((a - mean(a)) * (b - mean(b)))
let r = cov(d, h)
// ERROR: BL3027
```

`prodsum`, `gram` and `gram_apply` in a function's body are such operations too. A kernel is checked the same way,
lengths included, as in `method_for(R, H) <@> cov`.

## Generic functions

Each call gets its own copy of the function's type variables, so one call never decides the types of the
next. Two arguments that share a variable must agree on the element type, but not on the length: a
`T^k` parameter reads its length when the program runs.

```blade
function first(a: T^1, b: T^1) -> T^0 = a(0) + b(0)
let a: Array<Float64 like Idx<4>> = [1.0, 2.0, 3.0, 4.0]
let b: Array<Float64 like Idx<2>> = [1.0, 2.0]
let n: Array<Int64 like Idx<2>> = [1, 2]
let x = first(a, b)
let g = first            // an alias is checked as the function itself
let y = g(n, n)
// EXPECT: x = 2.0
// EXPECT: y = 2
```

A generic function named as an argument gets its own copy too. The call decides it from the other
arguments, in any order. The function's rank must fit the arrow it is given to.

```blade
function total(row: T^1) = reduce(row, (+))
function apply_to(f: (T^1) -> T^0, x: T^1) = f(x)
let w: Array<Float64 like Idx<2>> = [1.5, 2.0]
let s = apply_to(total, w)
let k = apply_to(total, [1, 2, 3])
// EXPECT: s = 3.5
// EXPECT: k = 6
```

A pack of arrays, `args: Poly<T^1>`, takes each argument as one element. A tuple, a scalar or an array of
another rank there is refused (BL3002, BL3001).

A variable is generic only if the declaration spells it. An unannotated parameter has one type, fixed
where the function is defined.

## The same check outside calls

Fixed lengths are also compared wherever a value meets a declared type: a `let`, a return value, the
arms of `if` and `match`. These too are BL3016:

```blade rejects
let a: Array<Float64 like Idx<3>> = [1.0, 2.0, 3.0]
let b: Array<Float64 like Idx<5>> = a
// ERROR: BL3016
```

Lengths are not part of a type's identity, so this is a comparison of two numbers. When only the run knows
one of them, the comparison is made as the value arrives, and a difference stops the program with BL8011:

```blade
let xs: Array<Float64 like Idx<4>> = [100.0, 200.0, 300.0, 400.0]
let n = reduce(Int64(mask(xs, lambda(x) -> x > 50.0)), (+))
let d = Float64(0..n) |> compute
let b: Array<Float64 like Idx<3>> = d        // stops here: 4 cells, not 3
```

The same comparison is made for a parameter (also of a method, of a kernel, and in a function type such as
`Array<Float64 like Idx<3>> -> Float64`), a struct field, a constructor's payload, a declared result, a
component of a tuple parameter, a call through a function value, and a later arm of an `if` or `match` whose
first arm has a fixed length. A row of an array literal gives BL8006.

```blade sketch
let xs = [3, 1, 3, 1, 3]
let s: Array<Int32 like Idx<4>> = unique(xs)   // two values
// stops the program: BL8011
```

An assignment to a `let mut` must match what compile time knows of it: the element type, the rank, and the
length when the binding fixed one. A written type fixes a length, and so does a first value whose length is
known at compile time, such as a literal. (When both lengths are known, the refusal is BL3016.)

```blade sketch
let mut s = Float64([1.0, 1.0, 2.0, 2.0])   // four cells from here on
s = unique(Float64([1.0, 1.0, 2.0]))        // two values
// stops the program: BL8011
```

A length known only at run time is not part of what an assignment must match. A `let mut` that starts with
such an array may take one of another length:

```blade sketch
let n = 2
let mut p = Float64(0..n) |> compute
p = Float64([1.0, 2.0, 3.0, 4.0])           // four cells now
```

A filtered array (`compound`, a sparse one) is taken by a parameter of open length (`Float64^1`, `T^1`, or no
type): the function is checked again at the array's own type, its folds and maps walk the kept cells, and a
subscript in it is a key lookup (formalism 3.5).
A filtered array is not a dense array: under a dense type it is refused (BL3001),
and so is one handed to a parameter that declares a dense array of a fixed length.
Where nothing fixes a length, nothing is compared: a `let` without a type has the length of its value.
