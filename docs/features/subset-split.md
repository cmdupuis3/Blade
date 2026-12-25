# `subset` and `split`

Status: built, in the interpreter, the C++ and the LLVM back end, and under `ad.grad` and `ad.jvp`.
Tests: `tests/corpus/stack-join/` and `tests/corpus/ad-jvp-comb/`. The meaning is in
[formalism.md](../formalism.md) §2.6.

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
- The bounds are known at compile time: literals, `let static` names and arithmetic over them.
- Both are copies. Writing to `v` later does not change `inner`, nor the reverse.
- Elements keep their type and unit.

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

## Your own `subset`

The two words are not reserved. A program that names something `subset` or `split` keeps its meaning: where
that name is in scope, the call is yours.

## What is refused

| Program | Refusal |
|---|---|
| A bound known only when the program runs | BL4004. Map over the range: `method_for(lo..hi) <@> lambda(i) -> A(i)` |
| A range past the end of a known axis, an axis the array does not have | BL4004 |
| A range past the end of an axis whose length only the run knows | BL8006 when it runs |
| An empty or backward range, `split(A, d, 0)`, `split(A, d, n)` | BL3039 or BL4004: a dimension with no content is never written |
| A packed, ragged, compound or sparse array | BL4004. `decompact` it first |
| `split` anywhere but as the whole value of `let (l, r) = ...` | BL4004 |
| `split` along an axis whose length is not known at compile time | BL4004: the second part would have no known length |

```blade rejects
let v: Array<Float64 like Idx<6>> = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0]
let w = subset(v, 0, 4..8)
// ERROR: BL4004
```

## Not built

- The subscript spelling `v(1..4)` (BL4003), open ranges, steps, and bounds computed at run time.
- Views: a subset is always a copy.
