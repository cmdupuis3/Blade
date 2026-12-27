# Slow runs at 4 threads: whose are they?

Lane c3, 26 Dec 2026, 21:15 to 21:50 UTC, the bench stage's own executables (final compiler 1f34b57, baseline 2750139, gfortran 16.2), on the
otherwise idle machine, 4 cores. The plan was fixed before the first run.

**Verdict: the machine together with g++'s thread runtime (libgomp), in the baseline, the final build and gfortran alike, and not the final
build. One thing is the final build's own: when it happens to `gram`, `gram` loses about twice as much time as on master.**

## What happens

At the start of a program the system sometimes puts two of the four threads on one core. The threads of libgomp wait for each other by
spinning, so both look busy, and the system swaps them in slices of 4 ms. Until it moves one of them away, each parallel region costs up to 8
ms more, 16 at the worst, however little it computes. Then the program runs normally.

A library in front of `GOMP_parallel` timed each region and thread in the same executables, 1050 runs. In 16 of the 16 slow runs that came
from threads, two threads shared a core in the FIRST region. Of the 1006 other runs 8 had that.

So it is a cost of short programs with 4 threads on 4 cores. The timed regions here last 5 to 60 ms. A program that runs for seconds should
lose the same few hundredths of a second once; I did not time one.

## Slow runs, clean machine

An event is a run 10 ms or more over the median of its own arm. 130 rounds, random order, 21:32 to 21:37.

| kernel | arm | median, 4 threads | events, 4 | largest loss | events, 3 |
|---|---|---|---|---|---|
| haloadjoint | final | 9.65 ms | 4 of 130 | 24 ms | 0 of 130 |
| | baseline | 53.4 | 0 | 9 | 2 |
| | gfortran | 4.26 | 3 | 28 | 0 |
| gram | final | 13.7 | 2 | 26 | 0 |
| | baseline | 16.3 | 1 | 36 | 0 |
| | gfortran | 27.9 | 6 | 21 | 21 (at most 15 ms over; not the same thing) |
| stencil | final | 4.73 | 2 | 22 | 0 |
| | baseline | 6.83 | 4 | 25 | 0 |
| | gfortran | 5.73 | 0 | 8 | 0 |
| **together** | final | | **8 of 390** | | **0 of 390** |
| | baseline | | **5 of 390** | | 2 of 390 |
| | gfortran | | **9 of 390** | | 21 of 390 |

The difference between 8 and 5 is chance (p = 0.6).

- **Stolen time:** none beside any of the 22 events at 4 threads. The host did not take the core.
- **Involuntary switches:** median 6 to 14 in a slow run, 1 to 4 in a normal one.
- **CPU time:** 1.6 to 4 times that of a normal run. The other threads spin while they wait.
- **Page faults and huge pages:** no failed or compacted huge page in any run.

## What makes it go away

**A passive wait policy.** `OMP_WAIT_POLICY=passive` lets a waiting thread sleep, and the core goes to the one that has work:

| 4 threads, 390 runs an arm | final | baseline | gfortran |
|---|---|---|---|
| libgomp's default | 8 | 5 | 9 |
| passive | 0 | 1 | 1 |

22 of 1170 against 2 of 1170, p < 0.0001. The medians were 0 to 13% higher under it, but in another job, so part of that is the core's speed.
This is no proposal for a default: what sleeping costs a program with many short regions was not measured.

**No switch of the final build.** 110 rounds, three kernels, events of 330: default 11, `BLADE_POOL_HUGE=0` 7, `BLADE_POOL_ALIGN=0` 8,
`BLADE_POOL_MID=0` 10, `BLADE_VECTOR_WIDTH=256` 9, `BLADE_SIGN_FREE_DIVISION=0` 5; `BLADE_FOLD_TERMS=0` 5 of 220 (default 7 of the same 220; it
changes nothing in stencil). None differs from the default by more than chance (11 against 5: p = 0.2). `BLADE_COLLAPSE_ROWS=0` and
`BLADE_BLOCKED_SWEEP=0` give the identical program in all three. The row chunks of 118ac835 have no switch, and none of these kernels uses them.

## Taking a core away on purpose

An endless loop beside the program, 4 threads, 40 rounds, medians in ms:

| kernel | final | baseline | final, passive | baseline, passive |
|---|---|---|---|---|
| haloadjoint | 71.3 | 111.8 | 12.6 | 60.2 |
| stencil | 31.6 | 31.4 | 8.1 | 13.0 |
| **gram** | **195.5** | **87.4** | 19.2 | 24.0 |

haloadjoint and stencil lose about the same in both builds (62 against 58 ms, 27 against 25). gram does not: 182 ms against 71.

**Cause.** Lane a4's 997e1290 cut the column block of the triangle tile, `TRI_NC` in `blade_packed_gemm.hpp`, from 2048 to 240 columns, so that the packed
block stays in L2. The driver opens a team for each column block and each K block. For 1601 x 1001 that is 7 x 3 = 21 teams where it was 3
(24 regions in the whole program against 6, as counted). Each start and each barrier is a chance to wait for a thread that is not running.

**Proof.** The final compiler with `TRI_NC` = 2048, nothing else changed: 87.3 ms, the baseline's time, same checksum.

On a free machine it did not make events more frequent (2 against 1). It makes them longer.

**PROPOSED, not built** (gap G1308 is the same question for the matmul tile): open the team once around both loops, or keep the wide block when
there is a team. The first still has the barriers. What the wide block costs on four free cores was not measured.

## A second kind of slow run

In the traced job the baseline's haloadjoint had 28 events of 150, of which 27 lie in no parallel region: its serial part, 50 ms, took 10 to
33 ms longer, with the thread on its core all the time. So the core, or the memory behind it, was slower. The final build has almost no such part.
The bench stage saw the same (79 to 93 ms against 66). I did not look for the cause; it came and went (none in the job before).

## Why the bench stage saw it in the final build

Its rule stops a block at the second run over 3 times the median. A loss of 25 to 60 ms is over 3 times a median of 5 to 20 ms and not over 3 times one
of 66 ms. The faster arm is flagged for a loss that the slower arm hides. Medians of 21 rounds do not move with two or three such runs.

## What to know about these numbers

- **The first two jobs were not on an idle machine and are not used above.** From 21:17 to 21:18 and from 21:22 to 21:26 other work ran. In those
  minutes events rose in all three programs together, to 80% and more. The clean job replaces them (130 rounds, not the 240 planned).
  In their undisturbed minutes: final 12 of 337, baseline 7 of 336, gfortran 11 of 334 at 4 threads, which agrees.
- Events are few, so a difference between the builds of less than about 3 percentage points would not show here.
- `ifx` was not run. Its runtime is another one (libiomp5), and it had no events in the bench stage.
- Samples, traces and the driver: `/home/user/perf/lanes/c3/spikes/` on the measuring machine, not in the repository.
