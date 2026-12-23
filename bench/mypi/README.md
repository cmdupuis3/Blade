# myPi in Blade

The two pi algorithms of [robert-e-roy/myPi](https://github.com/robert-e-roy/myPi)
written in Blade, and timed against that repository's C programs on one machine.

| File | What it is |
|---|---|
| `pi_serial.blade` | The plain Rabinowitz-Wagon spigot (`c/pi.c`), one digit a pass, as its carry chains: integer arithmetic, one division a cell, one recurrence per position over the passes. |
| `pi_wave.blade` | The same cells, reordered: a recurrence over anti-diagonals (pass + position), so that each step is one elementwise row. |
| `pi_wave9.blade` | The optimized algorithm (`c-mt/pi.c`): nine digits a pass, as the same wavefront, on one thread. It computes every cell; it does not have the C version's shrinking array. |
| `pi_product.blade`, `pi_product9.blade` | The plain and the nine-digit spigot as a recurrence over the cells (pass, position) themselves. The order is the compiler's, and the domain is the triangle of cells that matter (the C version's shrinking array). |
| `pi_bands9.blade` | `pi_product9.blade` with `where omp` on its step: the same recurrence on threads. The compiler cuts the passes into bands and hands them from thread to thread. |
| `pi_tiles.blade` | The same algorithm cut into tiles by hand, on threads. It skips the tiles too far right to matter, which is the C version's shrinking array in steps of a tile. |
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

100,000 digits, nine digits a pass (2026-12-19, Blade at master 0b91f71e with the banded
ring of G532; median of 5 interleaved runs, every output checked):

| Threads | C (`c-mt/pi.c`) | Blade `pi_tiles` | Blade `pi_bands9` | `pi_bands9`, one thread a core | Blade is faster by |
|---:|---:|---:|---:|---:|---:|
| 1 | 7.49 s | 2.35 s | 1.22 s | | 6.1x |
| 2 | 3.77 s | 1.70 s | 0.82 s | 0.61 s | 4.6x |
| 4 | 1.90 s | 0.96 s | 0.42 s | 0.36 s | 4.5x |
| 8 | 1.00 s | 0.80 s | 0.26 s | 0.22 s | 3.8x |
| 16 | 0.58 s | 0.55 s | 0.22 s | | 2.7x |

`pi_product9`, the same program without the licence, takes 1.07 s on its one thread, and
`pi_wave9` 2.68 s. The fifth column pins the process to one logical processor of each core
(`SetProcessAffinityMask`, median of 7): see "Why C gains more from threads". On
2026-12-17 `pi_tiles` took 2.34, 0.92, 0.61 and 0.51 s at 1, 4, 8 and 16 threads; its
middle rows vary from session to session for the same reason.

- **The wavefront programs beat single-threaded C** because the cells of an
  anti-diagonal do not depend on one another, so a row vectorizes. The C loop
  is one dependency chain. C could be reordered the same way by hand.
- **In the C loop's own order the two are level** (`pi_serial`): the difference
  is inside the spread of the runs.

### Why C gains more from threads

C goes from 7.49 s to 0.58 s on 16 threads (12.8x), `pi_bands9` from 1.22 s to 0.22 s
(5.6x). The difference is the chip, not the schedule. Independent copies of the
one-thread programs, which do not coordinate at all:

| Copies at once | 1 | 2 | 4 | 8 | 16 |
|---|---:|---:|---:|---:|---:|
| C, total throughput | 1.0x | 2.0x | 3.9x | 7.3x to 7.7x | 13.3x |
| `pi_product9`, total throughput | 1.0x | 1.8x | 3.3x | 5.0x | 5.7x |

1. One Blade thread divides four numbers at a time and nearly fills its core's divider. A
   C thread waits for one division after another and leaves most of the core idle. So a
   second thread on the same core gives C most of another core and gives Blade nothing:
   two threads pinned to one core take 1.06 s, two on two cores 0.61 s.
2. Eight cores running Blade's loop give 5.0 times one core's work (the processor slows
   under that load), and `pi_bands9` on eight threads is 4.7 to 5.5 times faster than on
   one. It is at the ceiling; C is at its own.
3. libgomp on Windows cannot bind threads to cores ("Affinity not supported on this
   configuration"), so with fewer threads than cores Windows sometimes puts two of them
   on one core. That is the spread between the last two columns of the table, and why
   single runs at 2, 4 and 8 threads vary.

How the bands work: `docs/plans/plan-scheduled-recurrences.md`, sections 5 and 8.4. The
licence costs 12 to 14% on one thread (1.22 s against 1.07 s): a band is 224 passes of a
front, and every start of a band on a front costs about 20 ns.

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

1. **Threads on one core.** A compiled program cannot bind its threads on Windows
   (libgomp), so below one thread a core the times vary; and the licence costs 12 to 14% on
   one thread.
2. **Narrow leftovers of the leak fixes**, each recorded in its ledger row: a
   run-time-sized `join` returned under a name, through an `if` or in a tuple
   still leaves its shape table (G515); an early fixed row beside the folds of a
   THREADED step still stores the trajectory (G517); the CUDA row sites free a
   row from an `if` only when both sides are new arrays (G518).

`pi_wave9` computes every cell of the rectangle, about twice the work, because
the rows of a `let rec` have one fixed extent. `pi_product9` states the triangle
in its key type and has no such rows; how the compiler finds its order is in
`docs/plans/plan-scheduled-recurrences.md`.
