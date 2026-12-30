# Constrained index domains

Status: built, all three lanes. Semantics: [formalism](../formalism.md) §3.5. Tests:
`tests/corpus/domains/`, `tests/corpus/index-types/260-267` and `487-490`.

A band, a triangle or a selection rule is an index type in Blade: declare the fields and what must
hold between them, and iterate exactly the cells that satisfy it.

```blade
static struct Band {
    i: Int32<min=0, max=8>,
    j: Int32<min=0, max=8>
} where abs(i - j) <= 2

let static cells = idx_card(Band)
let R = method_for(range<Band>) <@> lambda(i, j) -> i * 10 + j |> compute
let total = reduce(R, (+))
let corner = R((8, 6))
// EXPECT: cells = 39
// EXPECT: total = 1716
// EXPECT: corner = 86
```

- `range<Band>` visits the solutions in lexicographic order, first field outermost. The kernel takes
  one parameter per field, in declaration order.
- `Array<T like Band>` stores only the solutions. Read a cell with its key, `R((i, j))`; a wildcard
  key `R((2, _))` gives a row. A key that is not a solution aborts (BL8006).
- `idx_card(Band)` is the number of solutions, at compile time.
- The clause reads unsigned fields, and the unsigned statics it names, as signed Int64: `a - b <= 1` over
  two `Nat` fields admits `a = 1, b = 2`. This holds for the domain, for a `let static` value and for a value
  built at run time. A static or a field bound that Int64 does not hold is refused in a clause (BL3043).
- A field is `Int32<min=.., max=..>`, `Int64<..>`, `Nat`, or `Nat<X>` for a named index type `X`,
  which takes X's range and hands the kernel an index of type `X`, so `a(i)` needs no cast.
- A domain is the whole iteration space: `range<Band, J>` is refused.

## Two ways to enumerate

**Closed form.** When every condition is a linear inequality on the fields, the compiler emits nested
loops whose bounds are affine in the outer fields. No excluded cell is visited and no table is built,
so the size of the surrounding box does not matter. These all qualify:

| Shape | Condition |
|---|---|
| band | `abs(i - j) <= w` |
| triangle, ordering | `i <= j`, `i < j` |
| triangle inequality | `l3 <= l1 + l2` |
| conservation law | `m1 + m2 == m_out` |

**Table.** Any other condition (`%`, a product of fields, `||`, `!=`, a function call) is enumerated
once at compile time and stored as a key table. That is allowed up to a box of 100,000 cells, with the
advisory BL4010. Above the cap it is refused (BL4020), because the only alternative would be to scan
the box at run time, which is what a domain exists to avoid.

An empty domain is an error at its declaration (BL3040).

## Folding a domain

A fold written directly over the map streams the loops and stores nothing:

```blade
let static n: Int64 = 101
let static w: Int64 = 4
type Pts = Idx<n>
static struct Near {
    i: Int32<min=0, max=n-1>,
    j: Int32<min=0, max=n-1>
} where abs(i - j) <= w

let x = Float64(0..n)
let s = reduce(method_for(range<Near>) <@> lambda(i, j) -> x((i : Pts)) * x((j : Pts)), (+))
// EXPECT: s = 2944180.0
```

- A licensed `+` or `*` fold over a band walks it diagonal by diagonal, which keeps the inner loop
  contiguous. The C++ lane takes four diagonals to a run when the kernel is small. `where omp` on the fold kernel also runs it on a thread team in the C++ lane. The
  conditions are in formalism §3.5 ("Diagonal order of a licensed band fold").
- A table-enumerated domain cannot be folded unforced (BL7004); write `|> compute` first.
- A cast such as `(i : Pts)` costs nothing here: the fields' bounds prove it, so it is not checked
  (`[range-proof v1]` in `blade plan`). A cast they do not prove, `(i + 1 : Pts)`, is checked in every cell. A
  parameter of a named function has the range that all calls in the program give it.
- `blade plan` prints one `[domain-enum v1]` line per use: the bounds, the cell count, whether it
  streams or fills, and the order with its reason.

## Why it is built this way

- **The struct is the declaration.** One predicate serves the construction check, `idx_card` and the
  iteration. A separate `BandIdx<I, w>` family would have needed no recognizer, but would have covered
  one shape.
- **A constrained domain never licenses symmetric storage.** Storing one triangle of a constrained
  symmetric array is sound only when the condition itself is unchanged by swapping the coordinates:
  `abs(i - j) <= w` qualifies, `i - j <= w` does not, and a read of the missing mirror cell would
  return a plausible wrong number. That check is designed but not built, so a domain array has no
  symmetry today.

## Not built

- A closed form for congruences (`i % 2 == 0`); they take the table.
- The symmetry check above, and with it symmetric storage over a constrained domain.
- A field bound that names another field (`max=i`); write it as a condition.
