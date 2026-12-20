# myPi in Blade

The two pi algorithms of [robert-e-roy/myPi](https://github.com/robert-e-roy/myPi)
written in Blade, and timed against that repository's C programs on one machine.

| File | What it is |
|---|---|
| `pi_serial.blade` | The plain Rabinowitz-Wagon spigot (`c/pi.c`), one digit a pass, as its carry chains: integer arithmetic, one division a cell, one recurrence per position over the passes. |
| `pi_wave.blade` | The same cells, reordered: a recurrence over anti-diagonals (pass + position), so that each step is one elementwise row. |
| `pi_wave9.blade` | The optimized algorithm (`c-mt/pi.c`): nine digits a pass, as the same wavefront, on one thread. It computes every cell; it does not have the C version's shrinking array. |
| `pi_product.blade`, `pi_product9.blade` | The plain and the nine-digit spigot as a recurrence over the cells (pass, position) themselves. The order is the compiler's, and the domain is the triangle of cells that matter (the C version's shrinking array). |
| `pi_tiles.blade` | The same algorithm cut into tiles, on threads. It skips the tiles too far right to matter, which is the C version's shrinking array in steps of a tile. |
| `bench.py` | Builds the C programs and the Blade programs, runs them interleaved, checks every output. |
| `win_shim.h` | Windows stand-ins for the three POSIX calls the C sources use outside their loops (`fsync`, `aligned_alloc`, a replacing `rename`). The C sources are compiled unmodified. |

None of the Blade programs is restartable: the checkpoint file is not ported.

## Results

AMD Ryzen 7 5800HS (8 cores, 16 threads), Windows 11, gcc / g++ 16.2 (MSYS2
ucrt64), 2026-12-17, Blade at master e9442688 with the fixes G515 to G522. Wall
time of the whole process, median of 5 interleaved runs. Every output was
compared with digits computed independently (Machin's formula on Python
integers). The last column is the first measurement, at master d14a1437.

10,000 digits, one digit a pass:

| Program | Time | vs C | 2026-12-10 |
|---|---:|---:|---:|
| C, `gcc -O2` (`c/pi.c`) | 1.09 s | 1.0x | 1.10 s |
| C, `gcc -O3 -march=native` | 1.09 s | 1.0x | 1.10 s |
| Blade `pi_serial` | 1.07 s | level | 1.85 s |
| Blade `pi_wave` | 0.31 s | 3.5x faster | 0.73 s |
| Blade `pi_product` (2026-12-19) | 0.11 s | 9.6x faster | |

100,000 digits, nine digits a pass:

| Threads | C (`c-mt/pi.c`) | Blade `pi_tiles` | Blade is faster by |
|---:|---:|---:|---:|
| 1 | 7.54 s | 2.34 s | 3.2x |
| 4 | 1.91 s | 0.92 s | 2.1x |
| 8 | 1.00 s | 0.61 s | 1.6x |
| 16 | 0.59 s | 0.51 s | 1.2x |

`pi_wave9` takes 2.80 s on its one thread (7.03 s on 2026-12-10), and `pi_product9`
1.09 s (2026-12-19, beside 2.68 s for `pi_wave9` and 2.78 s for `pi_tiles` on one
thread in the same session; the C programs were not run again that day).

- **The wavefront programs beat single-threaded C** because the cells of an
  anti-diagonal do not depend on one another, so a row vectorizes. The C loop
  is one dependency chain. C could be reordered the same way by hand.
- **In the C loop's own order the two are level** (`pi_serial`): the difference
  is inside the spread of the runs.

### Why C gains more from threads

C goes from 7.54 s to 0.59 s on 16 threads (12.8x), Blade from 2.34 s to 0.51 s
(4.6x). Two causes, the first measured with independent copies that do not
coordinate at all:

| Copies at once | 1 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|
| C, total throughput | 1.0x | 3.9x | 7.4x | 7.4x |
| `pi_tiles`, total throughput | 1.0x | 3.1x | 4.9x | 5.1x |

1. One Blade thread divides four numbers at a time and nearly fills its core's
   divider. A C thread waits for one division after another and leaves most of
   the core idle, so it has more to gain.
2. The tiles of a diagonal wait for the slowest thread. With these tile counts
   that caps 4 threads at about 2.8x and 8 at 5.3x.

## Running it

```
python bench/mypi/bench.py --mypi <a checkout of myPi> [--work <scratch dir>] [-r 5]
```

`n` is a `let static` at the top of each program.

## What the port found in the compiler

All of these are fixed. The rows are in `bench/notes/gap-register.md`.

| Finding | Row |
|---|---|
| `floor` and `if` around float arithmetic did not vectorize | G427 |
| the ring needed a literal final row | G428 |
| a module scalar read in one arm of an `if` kept the loop scalar | G429 |
| index-taking maps and `halo` ran slow | G432 |
| an `omp` licence on a short row was a large loss, also with a checked subscript | G430, G516 |
| BL9001 on a bare name of a recursion's result | G426 |
| a column of a trajectory, or its final row beside a column, stored all of it | G431, G517 |
| a step that gathers (`prev(p - 1)`) was built in a pool and copied into its row | G520 |
| a step that yields an array literal allocated it every time | G521 |
| memory leaks: arrays a kernel captures, rows and arrays made by calls inside a kernel, a returned recursion | G515, G518, G519, G522 |

## What remains

1. **Threads.** `pi_product9` runs on one thread; `pi_tiles` is the one to use
   on several.
2. **Narrow leftovers of the leak fixes**, each recorded in its ledger row: a
   run-time-sized `join` returned under a name, through an `if` or in a tuple
   still leaves its shape table (G515); an early fixed row beside the folds of a
   THREADED step still stores the trajectory (G517); the CUDA row sites free a
   row from an `if` only when both sides are new arrays (G518).

`pi_wave9` computes every cell of the rectangle, about twice the work, because
the rows of a `let rec` have one fixed extent. `pi_product9` states the triangle
in its key type and has no such rows; how the compiler finds its order is in
`docs/plans/plan-scheduled-recurrences.md`.
