# Differentiating recurrences and stencils

Status: built. How `ad.grad` and `ad.vjp` go backwards through the two structures that are not plain
elementwise maps. The rest of automatic differentiation is in
[equivariant-nn.md](equivariant-nn.md) §11.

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

What is accepted: a rank-1 floating-point recursive array of literal extent, with a `zero :: n` seed
arm, whose step reads only the previous value, `prefix(n - 1)`. The step may be nonlinear. Refused,
each with BL5500 and the reason:

- deeper lags, `prefix(n - 2)`: they rely on reads before the start being zero, which the loop
  cannot express yet;
- `if` / `else` inside the step;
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
such as `w(0 - i)` uses.

Both directions read one record of the window, `HaloAccess` in `src/Types.fs`: which inputs an output
range needs, and which outputs read an input. The extent checks and the stencil's rolling buffer use
the same record. An access it cannot describe is "unknown", which every user of it must decline; it is
never treated as "reads nothing".

A literal offset outside the declared window is refused (BL4019), because the output was shrunk for
the declared reach only and the read would land past the array.

Tests: `tests/corpus/ad/030-033`, `tests/corpus/ad-jvp-comb/108`, `tests/corpus/loops/202`,
`blade test access`.

## Not built

- Deeper lags. Needs either `if` in the reverse subset or the first k - 1 steps written out separately.
- Wrap-around, clamped or reflected stencil edges, in either direction.
- The reverse rule for reads through symmetric or antisymmetric storage inside a stencil. A cell that
  is read as both `A(i, j)` and `A(j, i)` must receive both contributions, with the sign of the swap.
- Using the window record for data exchange between processes and for tile reuse (which output tiles a
  changed chunk touches). The two functions those need already exist.
