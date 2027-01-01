# Automatic differentiation

Status: built. Three transforms: `ad.grad` (reverse mode), `ad.jvp` (forward mode) and `ad.vjp`
(reverse mode for functions that return an array). Tests: `tests/corpus/ad/`, `ad-jvp/`,
`ad-jvp-comb/`, `ml-e2e/`. How derivatives relate to equivariance is in
[equivariant-nn.md](equivariant-nn.md) §11.

```blade
import ad as ad
type W = Idx<2>
function f(w: Array<Float64 like W>, x: Float64) -> Float64 = w(0) * w(0) * w(1) + x * w(1)

let w0: Array<Float64 like W> = [1.0, 2.0]
let mut dw: Array<Float64 like W> = [0.0, 0.0]
let (value, dx) = ad.grad(f)(w0, Float64(3.0), dw)
// EXPECT: value = 8.0
// EXPECT: dx = 2.0
// EXPECT: dw = [4.0, 4.0]

let dir: Array<Float64 like W> = [1.0, 0.0]
let (same, slope) = ad.jvp(f)(w0, Float64(3.0), dir, Float64(0.0))
// EXPECT: same = 8.0
// EXPECT: slope = 4.0
```

## Calling them

| Call | Arguments | Returns |
|---|---|---|
| `ad.grad(f)`, `f` returns a float | those of `f`, then one `mut` buffer per float array | the value, or `(value, dx, ...)` with one entry per float scalar |
| `ad.jvp(f)` | those of `f`, then one direction per float argument, in the same order | `(value, directional derivative)` |
| `ad.vjp(f)`, `f` returns an array | those of `f`, then a weight `w` shaped like the result, then the buffers | the value; `Jᵀ w` is added to the buffers |

- The buffers are added to, not overwritten. Zero them before each call.
- Integer arguments, such as sizes and edge lists, have no derivative and get no buffer or direction.
- `f` must be a top-level function of the same module. Data that is not being differentiated can be
  read from the module instead of passed.
- To hold an argument fixed in forward mode, pass a zero direction.
- Everything is computed at the width of the function's signature. A signature that mixes Float32 and
  Float64 is refused.
- Units carry through: a direction has the unit of its argument.

`ad.jvp` costs one evaluation per direction and `ad.grad` one per output, so use `grad` for a loss
over many parameters, and `jvp` for few inputs with many outputs. `jvp` and `vjp` together apply a
Jacobian and its transpose without forming it (`ad-jvp-comb/110`).

They compose. `ad.jvp(ad.grad(f))` is a Hessian-vector product, which returns `H v` in the buffer that
pairs the gradient's (`ad-jvp/021`). `ad.jvp(ad.jvp(f))` is a second directional derivative.

## What can be differentiated

Both modes take arithmetic, the math intrinsics that have a derivative rule, `reduce(..., (+))`,
array reads at computed positions, recursive arrays, and calls to other functions that qualify.
Forward mode takes more, because its derivatives run in program order.

| Construct | Forward | Reverse |
|---|---|---|
| Elementwise and outer-product maps, `zip`, `halo` | yes | yes, bound to a `let` and computed |
| A fold in the kernel of a map, `reduce(method_for(range<J>) <@> lambda(j) -> a(i, j) * x(j), (+))` | an array fold only: `reduce(row, (+))` | yes |
| Arrays written as arithmetic: `2.0 * x`, `-x`, `x ^ 2`, `exp(x)`, `x [*] y` | yes | yes |
| `transpose`, `stack`, `sequence`, `replicate`, `join`, `subset`, `split`, `guard`, `sort`, `gram`, `gram_apply` | yes | yes |
| LU solves, `m.lu_solve` | yes | yes |
| Pipelines, `>>@`, `@>>`, `<$>` | yes | yes |
| Sums and means over the groups of `group_by` | yes | yes |
| A map whose kernel has a `where` clause; `reynolds(...)` | yes | no |
| Kernels that take whole rows, or a pack `Poly<T^k>` | yes | no |
| `if` / `else`, blocks with locals, `match` | yes; in the kernel of a map only an `if` of plain expressions | yes |
| Overwriting a number, a cell or a whole array: `s = s * x`, `a(0) *= x`, `y = 3.0 * y` | yes | yes, in straight-line code |
| `reduce(..., (*))` | yes | no |
| `compound`, `<\|:>` | yes, except a fold over the compacted array | no |
| Joins `<&>`, `<&!>`; `>>=`; a `while`-guarded recursive array | no | no |
| `<\|>` | never | never |

A refusal is BL5500 in reverse mode and BL5501 in forward mode, and most name a spelling that works.
A join, for example, is written as one `let` per leg. `<*>` works in reverse; in forward mode write
the combined list, `method_for(A, B)`.

`<|>` is refused for good. It picks the first non-zero value, so its result jumps where the left side
reaches zero, and the arrays it is used on are meant to reach zero. Use `guard`, whose condition you
write yourself.

### `if` and `match`

```blade
import ad as ad
type I = Idx<4>
type S = Array<Float64 like I>
// 0.5 a^2 near 0, and a line outside: a robust loss
function robust(a: Float64) -> Float64 =
    if a > 1.0 then a - 0.5 else if a < -1.0 then -a - 0.5 else 0.5 * a * a
function loss(x: S, power: Int64) -> Float64 = {
    let y = method_for(x) <@> lambda(a) -> robust(a) |> compute
    let total = reduce(y, (+))
    match power with
    | 1 -> total
    | 2 -> total * total
    | _ -> { let t = total + 1.0
        1.0 / t }
}
let x0: S = [3.0, 0.5, -2.0, -0.5]
let mut dx: S = [0.0, 0.0, 0.0, 0.0]
let v = ad.grad(loss)(x0, 1, dx)
// EXPECT: v = 4.25
// EXPECT: dx = [1.0, 0.5, -1.0, -0.5]
```

The derivative is that of the arm that ran, and the arms that did not run are not evaluated at all.
`if x > 0.0 then sqrt(x) else 0.0` has the slope 0 at 0, not nan. On the boundary it is the derivative of the arm
the condition picks. The condition has no derivative, also where it reads a differentiated value: a loss that
jumps when a condition changes has a gradient that does not see the jump.

What works, in reverse mode:

- a choice as the value of a `let`, inside arithmetic, as an argument, as the returned value, or in the
  condition or an arm of another;
- in the kernel of a map (decided for each cell), of a stencil, and in the step of a `let rec`;
- arms with locals, function calls, maps and folds of their own;
- a choice between arrays of one shape;
- an `if` or `match` of writes, `if c then { s = s * x } else { }`;
- patterns with literals, guards, `_`, names, and tuples written in place, `match (n, x) with`. A name in such a
  pattern is the matched number and carries its derivative;
- a tuple taken apart where it is written, `let (a, b) = (x * x, y)`;
- a `match` on an argument that is a sum type, a struct or a tuple. What it holds is held fixed: such an argument
  has no gradient, as an integer has none.

What is refused, with BL5500: a choice or a block in a position that is not always evaluated (`guard(c, if ..)`,
`a && ..`, a sort key; bind it to a `let` first), and a `match` that takes apart a constructor or a tuple which the
function itself built from differentiated numbers. In forward mode a `match` or a block in the kernel of a map is
refused (BL5501); at statement level it works.

**The sweep takes the arm the value took.** In a loop, and for the locals of an arm, the reverse sweep computes
values a second time instead of storing them. A second computation may round differently: the C++ compiler joins
`a * b + c` into one rounding in one loop and not in another. So a condition with floating-point arithmetic is
decided once, in the forward pass, and stored: one integer for each cell or step. A
condition over positions, literals and stored cells, `x(i) > 0.0`, comes out the same every time and is not stored.
At function level each condition is one `let`. The condition of a `guard` is not stored, so that the many small guards
of a model cost nothing: it is computed again, and within rounding of its threshold the default build may decide it
differently. Under `where repro` it does not. Write an `if` where the body does not go to zero at the threshold.

Tests: `tests/corpus/ad/9900-9915`, `9930-9936`.

### A matrix times a vector as loops

```blade
import ad as ad
type I = Idx<2>
type J = Idx<3>
type M = Array<Float64 like I, J>
type X = Array<Float64 like J>
function f(a: M, x: X) -> Float64 = {
    let y = method_for(range<I>) <@> lambda(i) ->
        reduce(method_for(range<J>) <@> lambda(j) -> a(i, j) * x(j), (+)) |> compute
    reduce(y * y, (+))
}
let a0: M = [[1.0, 2.0, 3.0], [4.0, 5.0, 6.0]]
let x0: X = [1.0, -1.0, 2.0]
let mut da: M = [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0]]
let mut dx: X = [0.0, 0.0, 0.0]
let v = ad.grad(f)(a0, x0, da, dx)
// EXPECT: v = 146.0
// EXPECT: da = [[10.0, -10.0, 20.0], [22.0, -22.0, 44.0]]
// EXPECT: dx = [98.0, 130.0, 162.0]
```

In reverse mode a map is a loop, and its kernel is a body of statements in it. So the kernel may fold, bind locals,
choose, and hold another map. A fold over a map in a kernel is one sum in the inner loop, forward and in reverse,
and builds no array. A map may have any number of cells; an outer-product map of more than 65,536 was refused before.

Tests: `tests/corpus/ad/9950`, `9951`.

### Arrays written as arithmetic

```blade
import ad as ad
type I = Idx<3>
type S = Array<Float64 like I>
function loss(x: S, a: Float64) -> Float64 = {
    let y = a * x + a
    let z = y * y - x
    reduce(z, (+))
}
let x0: S = [1.0, 2.0, 3.0]
let mut dx: S = [0.0, 0.0, 0.0]
let (value, da) = ad.grad(loss)(x0, Float64(2.0), dx)
// EXPECT: value = 110.0
// EXPECT: da = 116.0
// EXPECT: dx = [15.0, 23.0, 31.0]
```

An array may be written with operators and intrinsics instead of a map. It may be read by element, by row,
by a map or by a fold, and it may be the result of a helper function. The derivative is the one of the
cell, `a * x(i) + a`, taken once per cell. A number beside an array meets every cell, so in reverse mode its
derivative is the sum over the cells.

The transform needs the extents of such an array. It reads them from the operands, from the annotation of
the `let`, or from the body of the helper. Without them it refuses and asks for the annotation. A read of
an array it cannot follow is refused in both modes; it is never treated as a constant.

Not built: assigning a whole array (`y = 2.0 * y`) in reverse mode. Adding to one (`y = y + x`) works.

Tests: `tests/corpus/ad/320-323`, `tests/corpus/ad/327`, `tests/corpus/ad-jvp-comb/219-221`.

### Symmetric results keep their storage

A `comm` kernel applied to the same array twice has symmetric output, and so does its derivative.
Forward mode computes and stores one triangle of both (`ad-jvp-comb/013`). The licence is to swap the
pairs `(a, da)` and `(b, db)` together; swapping values and directions separately would be wrong. Both
facts are proved, in `proofs/BladeJacobian.v` and `proofs/BladeCore.v`.

### Groups

A loss that sums or averages within groups is rewritten to one loop over the rows, so the groups are
never stored. Only kernels that are sums over the rows of a group qualify: a sum, a mean or a count.
Products, maxima and variances of a group are refused. So is a mean over keys that may have empty
groups, which would be 0/0. See [sql.md](sql.md) for the grouping itself.

## Recurrences

```blade
import ad as ad
function f(x: Float64) -> Float64 = {
    let rec s: Array<Float64 like Idx<4>> =
        match s with
        | zero -> zero
        | zero :: n -> zero :: x
        | prefix :: n -> prefix :: prefix(n - 1) * 0.5 + x
    reduce(s, (+))
}
let (value, dx) = ad.grad(f)(Float64(2.0))
// EXPECT: value = 12.25
// EXPECT: dx = 6.125
```

The reverse pass is the same loop run backwards, so a gradient through N steps costs O(N). It carries
one number, the derivative of the loss with respect to the current state: at each step it adds the
loss's direct use of that state and multiplies by the step's derivative. The stored trajectory serves
as the record of the forward values. For long recurrences the compiler can keep checkpoints instead of
the trajectory (`BLADE_AD_CHECKPOINT`).

What reverse mode accepts: a rank-1 floating-point recursive array of literal extent, with a
`zero :: n` seed arm, whose step reads only the previous value, `prefix(n - 1)`. The step may be
nonlinear, may fold an array, and may choose with `if` or `match`: the arm is decided from the stored
trajectory. Refused, each with BL5500 and the reason:

- deeper lags, `prefix(n - 2)`: they rely on reads before the start being zero, which the loop
  cannot express yet;
- a `while` guard: the number of steps would depend on the values;
- slices of rank 1 or more, and recurrences over product keys.

Summing the reverse contributions from the last step to the first can move the last digit of a scalar
parameter's gradient compared with a forward-order sum.

Tests: `tests/corpus/ad/008`, `027-029`, `034-036`, `047-065`.

## Stencils

```blade
import ad as ad
type H = Idx<5>
function g(a: Array<Float64 like H>) -> Float64 = {
    let d = method_for(halo<H, [-1, 0, 1]>) <@> lambda(w) -> a(w(1)) - a(w(-1)) |> compute
    reduce(d, (+))
}
let a0: Array<Float64 like H> = [0.0, 1.0, 2.0, 3.0, 4.0]
let mut da: Array<Float64 like H> = [0.0, 0.0, 0.0, 0.0, 0.0]
let v = ad.grad(g)(a0, da)
// EXPECT: v = 6.0
// EXPECT: da = [-1.0, -1.0, 0.0, 1.0, 1.0]
```

A stencil's output cell reads a few input cells. In reverse, each input cell collects from the output
cells that read it, and a window that does not exist at the edge contributes nothing. Written this way
every iteration owns the cell it writes. The alternative, each output cell scattering into its inputs,
gives the same bits; `BLADE_AD_HALO_GATHER=0` selects it, and it is also what a computed offset
such as `w(0 - i)` and an `if` in the kernel use.

The collecting is one pass over the input. Between the edges it has no condition and reads each value it
needs once. An array that is only summed, like `d` here, costs nothing in reverse: its derivative is the
same number in every cell, so there is no buffer for it, and the forward sum runs inside the stencil.

Both directions read one record of the window, `HaloAccess` in `src/Types.fs`: which inputs an output
range needs, and which outputs read an input. The extent checks and the stencil's rolling buffer use
the same record. An access it cannot describe is "unknown", which every user of it must decline; it is
never treated as "reads nothing".

A literal offset outside the declared window is refused (BL4019), because the output was shrunk for
the declared reach only and the read would land past the array.

Tests: `tests/corpus/ad/030-033`, `tests/corpus/ad-jvp-comb/108`, `tests/corpus/loops/202`,
`blade test access`.

## How it works

The transforms rewrite the source of `f` before type checking (`src/Grad*.fs`). The derivative is an
ordinary Blade function, so it is checked, optimized and run like any other, and the interpreter runs
it too. The cost of this choice is that a rule exists only where Blade can already write its result.

- **Pipelines** are composed into one kernel first, then differentiated. A stage that names its
  parameter k times evaluates the stage before it k times.
- **`sort`** carries its permutation as data, so the reverse pass is a read at computed positions.
- **Reverse mode through a map** expands the map into the loop that builds it. That loses symmetric
  storage, which is why a `where` clause is refused there.
- **`grad` and `jvp` check each other.** For any direction, the gradient's product with it must equal
  the directional derivative. The tests of each rule pin that difference at zero.

- **A choice is a statement.** Before the sweeps run, every `if` and `match` is lifted out of the expression
  it stands in (`src/GradBranches.fs`), its condition bound to a name ahead of it. The reverse sweep answers with
  an `if` or a `match` of its own, whose arms hold the adjoints of the arms.
- **Reverse mode evaluates forward expressions again**, after the whole body has run. So before a
  statement that overwrites a number, a cell or a whole array which was read, it keeps the old value in
  a `let` (`GradNormalize.saveOverwritten`). It cannot do that for a row (`let r = a(0)`, then a store
  into `a`) or for a read inside a loop, a kernel or a condition: those are refused, BL5500.

## Not built

- Joins in either mode; `compound` and `<|:>` in reverse; `match` and blocks in a kernel in forward mode.
- The derivative of a payload: a constructor, struct or tuple built from differentiated numbers.
- A fold with any kernel but an operator section: `reduce(x, max)` and a lambda are refused (BL5500).
- Reverse mode through `reynolds` and through kernels over a pack.
- Choosing which arguments get a gradient in reverse mode.
- Complex arguments. They need a convention for complex derivatives.
- Deeper lags. Needs the first k - 1 steps written out separately, or a choice on the step's number, which reverse
  mode now has.
- Wrap-around, clamped or reflected stencil edges, in either direction.
- The reverse rule for reads through symmetric or antisymmetric storage inside a stencil. A cell that
  is read as both `A(i, j)` and `A(j, i)` must receive both contributions, with the sign of the swap.
- Using the window record for data exchange between processes and for tile reuse (which output tiles a
  changed chunk touches). The two functions those need already exist.
