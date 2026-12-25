# Random numbers

Status: built. Every distribution comes in two forms: one that fills an array from a seed, and one that
gives each sample its own address. Widths are in [formalism.md](../formalism.md) §2.4. Tests:
`tests/corpus/rand/`, `blade test rand-mirror`.

```blade
import rand as r
let all  = r.uniform_at(42, 0, 0, 6)      // key 42, stream 0, samples 0 to 5
let tail = r.uniform_at(42, 0, 4, 2)      // samples 4 and 5 of the same stream
let same = tail(0) == all(4) && tail(1) == all(5)
// EXPECT: same = true
```

`r.uniform_at(key, stream, offset, shape)` puts sample `offset + i` in cell `i`. A sample depends only on
its address, so it is the same whether samples are drawn at once, in pieces, in another order, or after a
restart. Give draws that should be independent different stream numbers, also when they come from
different distributions: at one address, all distributions start from the same random bits.

`r.uniform(key, shape)` numbers its samples in the order they are drawn. Changing the shape or the order
changes the values. Use it when nothing will ever be split.

| Family | Parameters, before the shape |
|---|---|
| `uniform`, `normal` | none |
| `exponential` | the rate |
| `poisson` | the mean |
| `gamma` | the shape and the rate |
| `beta` | `a` and `b` |
| `bernoulli` | the probability |
| `categorical` | the weights; it draws positions |

A stream number must fit in 32 bits, and an offset cannot be negative (BL8001).

## What is guaranteed

- The compiled program and the interpreter draw the same bits. The generator is Philox 4x32-10, checked
  against its authors' published values.
- Distributions that reject candidates, such as `gamma`, count attempts for each sample separately. One
  rejected candidate does not shift the others.
- The same samples do not make the same total: a sum may still be reordered
  ([fast-folds.md](fast-folds.md)).
- A program's run record names the generator when it draws ([input-records.md](input-records.md)).
