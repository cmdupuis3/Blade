# Icechunk stores

Status: built for reading. [Icechunk](https://icechunk.io) keeps the history of a Zarr store: branches,
tags and snapshots that never change. Blade opens any version of a store, and lets two versions be
compared only where their axes agree. Local files only. Tests: `blade test icechunk`. A worked notebook:
`examples/station_temps.bladenb`.

## Reading a version

```blade sketch
import icechunk as ic

let repo = ic.load("data/station_temps.icechunk")

let now  = repo.checkout("main")                                // any unique name
let v1   = repo.checkout("v1.0", ic.tag)                        // or say which kind it is
let same = repo.checkout("9ZDMT4JXK0A92JRXYXRG", ic.snapshot)

let temp_now = now.vars.temp |> ic.read
let temp_v1  = v1.vars.temp |> ic.read
let drift = temp_now - temp_v1
```

`ic.branch`, `ic.tag` and `ic.snapshot` say what a name refers to. Without one, the name must be unique
in the store. The path, relative to the source file, and the name are string literals, and a checkout
must be a top-level binding, because the store is read while compiling.

**The version is fixed at compile time.** The compiler finds the snapshot and writes the location of
every chunk into the program. The compiled program opens plain files and needs no library. A branch
that moves later does not change it, and every phase of one compilation sees the same snapshot. If
Icechunk has since deleted that snapshot's files, the program stops at the missing file.

## Which versions can be combined

`temp_now - temp_v1` compiles only if both arrays are over the same axes. An axis of two checkouts is the
same when its name and length match and its coordinate array has not been rewritten. The compiler decides
this from the store's records, without reading data. So:

- new data on an unchanged grid can be compared;
- a new grid cannot, even at the same length. The error (BL3027) names the axis and what changed;
- two different stores never share an axis;
- a type alias (`type Lat = now.index.lat`) keeps the axis's identity.

A packed symmetric array has no coordinate array, so its axis is the same while the variable itself is
unchanged.

The test can refuse axes that are really equal, for instance after Icechunk has rewritten its files with
the same contents. It never accepts axes that differ. If two axes are one and the compiler cannot see
it, drop the index annotation.

One gap: a function whose parameters name no axis accepts arrays whose axes differ, as it does for any
two named axes of equal length.

## What is read, and what is refused

Dense arrays of any rank from 1, and Blade's packed symmetric and wreath arrays stored as one pool. Small
arrays can be read at compile time with `let static`. `BLADE_TILE_CACHE` reuses results across snapshots
([chunked-data.md](chunked-data.md)).

A problem with the store is BL2008 at the `load` or `checkout`, already under `blade check`: a missing
store, an unknown or ambiguous name (with the store's names listed), a deleted tag, a store marked
offline. Also refused by name:

| Refused | Instead |
|---|---|
| Compressed chunks | write the store without a codec |
| Remote stores (`s3://`) | copy the store to disk |
| Version 1 stores, chunks that live in other files, arrays inside groups, scalar arrays | |
| More than 100,000 chunks, or 4 MiB of chunks kept inside the store's index | larger chunks |

## Not built

- **Writing.** A write to an Icechunk store is a commit: new chunks, a new snapshot, and a safe swap of
  the store's one changing file. How the reference library makes that swap safe on a local disk is not
  settled.
- **`read_window`, and arrays in the blocked triangular layout.** Their readers for Zarr sit outside the
  part the two providers share.
- **`.stream` and `load_compound`.**
- Chunks that live in other files, remote stores, and listing a store's branches and tags as values.
