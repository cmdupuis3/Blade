# `subset` and `split`

Status: built, in the interpreter, the C++ and the LLVM back end, and under `ad.grad` and `ad.jvp`.
Tests: `tests/corpus/stack-join/` and `tests/corpus/ad-jvp-comb/`. The meaning is in
[formalism.md](../formalism.md) §2.6, the subscript spelling in §4.3.

`join` puts arrays end to end; these two take an array apart again.

```blade
let v: Array<Float64 like Idx<6>> = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
let inner = subset(v, 0, 1..4)      // positions 1, 2 and 3 of axis 0
let (l, r) = split(v, 0, 2)         // the positions before 2, and those from 2 on
let same = join(l, r, 0)
// EXPECT: inner = [2.0, 3.0, 4.0]
// EXPECT: l = [1.0, 2.0]
// EXPECT: r = [3.0, 4.0, 5.0, 6.0]
// EXPECT: same = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
```

| Form | Result |
|---|---|
| `subset(A, d, lo..hi)` | the positions `lo`, ..., `hi - 1` of axis `d` |
| `let (l, r) = split(A, d, i)` | `l = subset(A, d, 0..i)`, and `r` the positions from `i` to the end |

- The axis `d` is an integer literal, counted from 0. Every other axis stays whole and keeps its name.
- The axis taken from gets a new length and **no name**, as the joined axis of a `join` does. It may be
  given one by an annotation.
- The bounds are integers. Those known at compile time (literals, `let static` names, arithmetic over
  them) are checked by the compiler. The others are checked when the program runs, and the result then
  has a length only the run knows.
- Both are copies. Writing to `v` later does not change `inner`, nor the reverse.
- Elements keep their type and unit.

## As a subscript

`v(1..4)` is `subset(v, 0, 1..4)`. A subscript may be any array of positions, and there may be several:

```blade
let v = [1.0, 2.0, 3.0, 4.0]
let m = [[1, 2, 3], [4, 5, 6]]
let inner = v(1..3)                 // a stretch
let row = m(1, 0..2)                // a stretch of one row
let block = m(0..2, 1..3)           // one axis per range
let picked = v([3, 0, 3])           // a gather
// EXPECT: inner = [2.0, 3.0]
// EXPECT: row = [4, 5]
// EXPECT: block = [[2, 3], [5, 6]]
// EXPECT: picked = [4.0, 1.0, 4.0]
```

- It means the read at each position: `method_for(1..3) <@> lambda(i) -> v(i) |> compute`.
- `m(ix, iy)` pairs every position of `ix` with every one of `iy`. To walk them together, write
  `method_for(zip(ix, iy)) <@> lambda(i, j) -> m(i, j)`.
- Each position is checked: one outside the axis stops the program (BL8006). Plain integers into a named axis are the
  warning BL4003, as with `v(i)`.
- It is a copy, so `v(1..3) = w` is refused (BL4005).

## Bounds known only when the program runs

```blade
function drop_first(w: T^1) = {
    let (head, rest) = split(w, 0, 1)
    rest
}
function first(w: T^1, n: Int64) = w(0..n)
let a = drop_first([1, 2, 3])
let b = first([1.5, 2.5, 3.5], 2)
let c = first([1.5, 2.5, 3.5], 0)
// EXPECT: a = [2, 3]
// EXPECT: b = [1.5, 2.5]
// EXPECT: c = []
```

- An empty range is legal here and reads nothing. A range that reaches past the axis stops the program,
  BL8006.
- `split` works over an axis of any length. A call in its position runs once.
- The LLVM back end leaves such a program to the C++ one.

## A layout in one place

Named offsets keep the layout of a parameter vector in one place:

```blade
let static N_W = 4
let static N_B = 2
let params: Array<Float64 like Idx<6>> = [1.0, 2.0, 3.0, 4.0, 0.5, 0.25]
let weights = subset(params, 0, 0..N_W)
let biases = subset(params, 0, N_W..N_W + N_B)
let total = reduce(subset(params, 0, 0..N_W), (+))
// EXPECT: weights = [1.0, 2.0, 3.0, 4.0]
// EXPECT: biases = [0.5, 0.25]
// EXPECT: total = 10.0
```

A grid comes apart into blocks, one axis at a time:

```blade
type T = Idx<2>
let g: Array<Float64 like T, Idx<4>> = [[1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0]]
let (west, east) = split(g, 1, 2)
let corner = subset(east, 0, 1..2)
// EXPECT: west = [[1.0, 2.0], [5.0, 6.0]]
// EXPECT: east = [[3.0, 4.0], [7.0, 8.0]]
// EXPECT: corner = [[7.0, 8.0]]
```

## Derivatives

Both work in forward and in reverse mode, on any axis. The gradient lands on the positions read, and the
others stay zero:

```blade
import ad
type P = Idx<5>
let static CUT = 3
function loss(p: Array<Float64 like P>) -> Float64 = {
    let (w, b) = split(p, 0, CUT)
    reduce(w * w, (+)) + 10.0 * reduce(b, (+))
}
let p: Array<Float64 like P> = [1.0, 2.0, 3.0, 4.0, 5.0]
let mut g: Array<Float64 like P> = [0.0, 0.0, 0.0, 0.0, 0.0]
let l = ad.grad(loss)(p, g)
// EXPECT: g = [2.0, 4.0, 6.0, 10.0, 10.0]
```

## Reserved words

`subset` and `split` are reserved, as `join` and `stack` are. A program that names something so is refused
(BL1001, or BL1999 for a `let`).

## What is refused

| Program | Refusal |
|---|---|
| A range past the end of a known axis, an axis the array does not have | BL4004 |
| A range past the end of an axis, where a bound or the length is known only to the run | BL8006 when it runs |
| A store into a subscript by a range, `v(1..3) = w` | BL4005 |
| An empty or backward range with known bounds, `split(A, d, 0)`, `split(A, d, n)` | BL3039 or BL4004: a dimension with no content is never written |
| A packed, ragged, compound or sparse array | BL4004. `decompact` it first |
| `split` anywhere but as the whole value of `let (l, r) = ...` | BL4004 |

```blade rejects
let v: Array<Float64 like Idx<6>> = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
let w = subset(v, 0, 4..8)
// ERROR: BL4004
```

## Not built

- Open ranges, `v(1..)`, and steps.
- Views: a subset is always a copy.
- A free axis beside a range, `m(_, 0..2)`. Write `m(0..n, 0..2)`.
- Derivatives with bounds known only when the program runs, and of a gather `v(ix)`.
