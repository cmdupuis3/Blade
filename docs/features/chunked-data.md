# Chunked data: segments and tile reuse

Status: built. Two features that both follow the chunk grid of a stored array: consuming it one chunk
at a time, and skipping the chunks that did not change since the last run.

## Segments

`Chunked<I, spec>` is the axis `I` together with how it is cut into runs. `segments`, `files` and
`group_by` consume it run by run, and `ungroup` puts the axis back.

```blade
type I  = Idx<10>
type CI = Chunked<I, 4>
let a: Array<Float64 like CI> = Float64(0..10)
let seg = segments(CI)
let g = group_by(a, seg)
let sums = method_for(g) <@> lambda(r) -> reduce(r, (+)) |> compute
// EXPECT: sums = [6.0, 22.0, 17.0]
```

| `spec` | The runs |
|---|---|
| `K` | a regular grid of edge `K`, the last run possibly short |
| `store` | the chunk grid of the store the axis comes from (Zarr) |
| `[[s1, store], [s2, 2]]` | several stores laid end to end, each with its own grid |

[sql.md §7c](sql.md#7c-segmentsa-filesa-ungroup--structural-groupings-of-a-segmented-axis) is the
reference: every form, what streams, the refusals and what is missing.
Tests: `tests/corpus/segments/`, `blade test zarr` sections 10c to 10i.

The decisions behind it:

- **The alias is the axis.** Arrays over `CI` and over `I` have one type. Chunking never makes two
  arrays incompatible.
- **Coordinates are never consulted.** The declared order of the files is the order of the axis.
  Whether that matches the time values inside them is a statement about the data, which the user makes.
- **Nothing is reassociated.** `reduce` over a chunked axis is the plain fold, read block by block, so
  it gives the same bits. A fold per segment is written as one, through `group_by`.
- **`ungroup` restores the axis; `join` makes a new one.** They stay separate operations.
- **Slot order is fixed.** The tile grouping is `segments(C0, C1)` in the array's own slot order; the
  reverse is refused, not transposed.

## Tile reuse across snapshots

An Icechunk checkout is an immutable snapshot, and every chunk in it has an identity that changes only
when its content is rewritten. With `BLADE_TILE_CACHE` set, a program keeps the output of each chunk
on disk and, on a later snapshot, recomputes only what a changed chunk feeds.

```
BLADE_TILE_CACHE=1                  %LOCALAPPDATA%\Blade\tile-cache (~/.cache/blade/tile-cache off Windows)
BLADE_TILE_CACHE=<absolute path>    that directory
BLADE_TILE_CACHE_VERBOSE=1          what was admitted, and the hits and reads of the run
```

It is off unless set. Set it for the compile and for the run. The key's exact contents and the
declines are in [knob-notes](../reference/knob-notes.md) (`BLADE_TILE_CACHE`).

**What is reused.** A top-level elementwise map, or a co-iteration, whose inputs are whole dense
Icechunk variables on one chunk grid, with a pure scalar kernel that captures nothing. One tile is one
chunk of the leading axis with all of the trailing axes. Everything else runs as it always did.

**Why a hit is safe.** A tile's key covers the computation, the output's shape, the compiler and its
flags, and the identity of every chunk the tile reads. Equal identity implies equal bytes, so a wrong
hit would need a hash collision or a damaged file; a rewritten but identical chunk only costs a miss.
A tile is stored after it completes, so a computation that aborts is never cached. Output is identical
cold, warm and in the interpreter.

**When it pays.** A tile is as large as the chunk it replaces, so what a hit saves is the computation.
Measured 2026-09-07 on a 4000 x 4000 field, time of the executable, everything unchanged:

| Kernel | Without | Warm | Ratio |
|---|---|---|---|
| `x * 2.0 + 1.0` | 259 ms | 211 ms | 1.23x |
| `exp`, `sin`, `log`, `sqrt` | 522 ms | 211 ms | 2.47x |

With 1 chunk of 64 changed, 1 of 8 tiles was recomputed and 8 of 64 chunks were read. Two things hide
the gain: a new snapshot always recompiles the program (2.6 s here), and printing the input array
reads all of it, so select what prints with `--print`.

Tests: `blade test icechunk` section 22.

**Not built:** tiles cut on more than the leading axis; stencils; captured scalars; inputs that are
themselves computed; stores without a content identity (Zarr, NetCDF, CSV). Reusing part of a
reduction is excluded on purpose: it would change the order of the fold.
