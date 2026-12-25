# `match`

Status: built. Matching on values, with guards, and on the number of arguments or the rank of an
array. Tests: `tests/corpus/basic/`, `sum-types/`, `arity/`. The `match` inside a `let rec` is a
separate form, described in [formalism.md](../formalism.md) §7.5 and
[recursive-array-storage.md](recursive-array-storage.md).

```blade
type Reading = Valid : Float64 | Missing
function describe(r: Reading) -> Int64 = match r with
    | Valid(v) if v > 100.0 -> 2
    | Valid(_) -> 1
    | Missing -> 0
let a = describe(Valid(150.0))
let b = describe(Missing)
// EXPECT: a = 2
// EXPECT: b = 0

let t = (Int64(1), (Int64(2), Int64(3)))
let s = match t with
    | (0, _) -> Int64(0)
    | (x, (y, z)) -> x + y * z
// EXPECT: s = 7
```

## Patterns

| Pattern | Example |
|---|---|
| Anything; anything, with a name | `_`; `x` |
| An integer, Bool or String | `3`, `true`, `"north"` |
| A tuple, to any depth | `(a, (b, _))` |
| The first member of a tuple and the rest | `head :: tail` |
| A struct | `P { x, y: q }` |
| A constructor of a sum type | `Valid(v)`, `Missing` |
| A constructor whose value is a tuple | `Pt((u, v))` |

Add `if <condition>` after a pattern to test more. If the condition is false, the next arm is tried.

- All arms must have the same type, and a guard must be a Bool (BL3001).
- A constructor that carries a value must be written with one: `Valid(_)`, not `Valid`.
- There are no float patterns. Compare in a guard.
- An arm after a catch-all, or for a constructor that is already handled, is the warning BL3022.
- A match on a sum type that misses a constructor is the warning BL3023. If no arm applies when the
  program runs, it stops with BL8002. Numbers, Strings and Bools get no such warning.
- A type name is not a type test. `| Float64 -> ...` is a variable called `Float64` that matches
  everything; BL3022 on the arm after it is the sign.

## Matching on rank and on the number of arguments

```blade
function describe(x: T^r) -> Int64 = match rank(x) with
    | 0 -> 100
    | 1 -> 200
    | _ -> 300
let scalar = describe(Float64(4.0))
let vector = describe(Float64([1.0, 2.0]))
// EXPECT: scalar = 100
// EXPECT: vector = 200
```

`rank(x)` and `arity(args)` are known when the function is compiled for its arguments, so only the
chosen arm is left in the program. Arms of such a match must be plain integers and at most one
catch-all. A guard is refused (BL3021), because the choice is made before any value exists; put the
condition inside the arm. All arms still have one type.

A function can peel one array off a pack with this and call itself on the rest
([quickstart-1](../quickstart-1.md)). Peeling the rank of an array the same way, by calling itself with
a lower rank, is not built.

## Why it is this way

- **`match` is about values.** A `match` on rank is an ordinary match that the compiler can decide
  early. Behaviour that depends on types belongs in signatures.
- **There is no test for symmetry or equivariance.** `match` can branch on what you declare, through
  the parameter types a function accepts. It cannot branch on what the compiler deduces. If it could,
  every gap in the deduction would change answers instead of only speed.
- **One function per name.** A second `function` with the same name used to hide the first silently. It
  is now BL2009.

## Not built

- Several patterns in one arm, `| 1 | 2 ->`, and ranges, `| 0..9 ->`.
- Coverage warnings for Bool matches and for repeated literals.
- One function written as several clauses, chosen by the rank of the argument:
  `function total(x: T^0) = x` beside `function total(x: T^r) = total(reduce(x, (+)))`. This is the
  chosen design for recursion over rank.
