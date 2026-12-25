# Planet search in radial velocities, with the star modelled jointly

Spots on a rotating star shift its spectral lines and imitate a planet. They also move the
star's activity indicators, which a planet does not. This program models all the series at
once, scans for a sinusoid that appears in the velocities alone, and reports the best one.

| File | What it is |
|---|---|
| `rvsearch.blade` | the search |
| `rvsearch.f90` | the same algorithm in Fortran, with the same random numbers |
| `reference.py` | an independent dense O(N^3) reference in NumPy, and the synthetic star |
| `check.py` | builds and runs both programs once and tests them against the reference |
| `PROVENANCE.md` | the source of every algorithm, what was checked, what was not |
| `data/star200.csv` | 200 nights over 17 months: RV, log R'HK, BIS and their errors |

    python check.py

## Method

1. Fit the noise model (rotation period, coherence, mixing amplitudes, jitters) by
   likelihood, each evaluation linear in the number of epochs [P1-P4, P8].
2. Absorb the activity series, leaving four numbers of state per frequency [P6].
3. Scan 4096 frequencies from 200 d to 22 d: refit offsets and slope, add a sinusoid to the
   velocities, record the gain in log likelihood z0 [P5, P7].
4. Report the peak, its amplitude and a false-alarm bound [P9].

## On the synthetic star

The star rotates in 25.0 d and has a planet at 37.3 d with amplitude 1.1 m/s.

| | Peak | z0 |
|---|---:|---:|
| Velocities alone, white noise (`reference.py`) | 23.55 d, near the rotation | 15.5 |
| This search, fitted noise model | 37.45 d, 1.06 m/s | 40.3 |
| This search, true noise model | 37.44 d | 74.0 |

The fitted rotation period is 24.3 d. The noise fit stops short of the best solution on this
star: log likelihood 56.7, where 63.4 can be reached (see Known limits). This is one star, generated from the same family of
models the search assumes, so it shows that the program works, not how often it finds planets.

## Agreement

Blade and Fortran match the dense reference to 3e-13 in likelihood, chi^2, peak and summed
power, and each other to 4e-15 in every output. The amplitude and the false-alarm bound are
compared between the two programs only.

## Known limits

- **Slower than Fortran.** Median process time on a Ryzen 5800HS, 7 interleaved runs, 25 Dec
  2026 (label `rvsearch` in `bench/results/stats.csv`):

  | | 1 thread | 8 threads |
  |---|---:|---:|
  | Blade | 2.70 s | 0.64 s |
  | gfortran 16 | 0.31 s | 0.09 s |
  | ifx 2026.1 | 0.32 s | 0.09 s |

  These runs used the earlier search rule; the present one takes the same time within 2%
  (Blade, 1 thread). Compile with a print list, as `check.py` does: printing every array
  adds about 1.4 s. Three compiler fixes made since bring Blade on 1 thread to 1.54 s, from
  2.81 s in the same session. The last section says where the time goes.
- **The noise fit can stop at the wrong solution**, in both programs. Each candidate is
  pulled toward a random one of the best 6. On 200 synthetic stars with two seeds each, 9 of
  400 fits ended more than 3 below the best known log likelihood; pulling toward the single
  best left 56. Detection rates did not change. The committed star with the program's own
  seed is one of the bad cases, and the only one in 40 seeds on that star. The seed is kept:
  choosing a luckier one would hide the limit.
- The noise is fitted with no planet in the model, so it absorbs part of the signal (z0
  drops from 74.0 to 40.3). Refitting with the candidate included did **not** find more
  planets on the same 400 stars (44% against 49% at 10% false alarms): z0 rises, but so does
  the threshold.
- Rounding is not a limit here: about 13 digits or better at 200, 600 and 1000 nights. It
  would be for data about 1000 times more precise than the activity signal, where the joint
  3 x 3 inverse keeps 3 to 5 digits and handling one series at a time about 9 (tested in a
  Python model of the filter, not in these programs).
- One planet, circular orbit, one instrument. The false-alarm bound treats the fitted noise
  as known.
- Sizes are compile-time constants: change every `SIZE` line in both programs together.
- `Point` in `rvsearch.blade` uses a plain index where the named one (`Par`) would read
  better. The search needs the position of each coordinate, to address its random numbers,
  and a label of `Par` is text: `Int64(i)` of one is refused (BL3019).

## Where Blade loses the time

The noise fit alone (earlier search rule), 1 thread, medians of 5 to 7 runs, 25 Dec 2026. Each row
removes one more thing from the generated C++; the answer agrees to 13 digits throughout.

| | Time |
|---|---:|
| As generated before the fixes | 2.2 s |
| `side`, a local function used inside a recursion, called directly instead of through `std::function` | 1.85 s |
| and the matrices `transition` and `precision` return, written as literals, kept off the heap | 1.55 s |
| and no call record for error messages | 1.35 s |
| and freed blocks reused instead of returned to the system heap | 1.0 s |
| and S^-1 and K computed once per epoch, not twice, by a rewritten source | 0.87 s |
| gfortran, same algorithm | 0.31 s |

The compiler now does the first two itself (gaps G1152 and G1153), and a third
cause, outside the generated code, is gone too: a pragma in Blade's header made g++ compile
the program less well when it read the header precompiled (gap G1154). The fit takes 1.43 s.

About 40% of the time before the fixes was the system heap. The last 0.55 s has no single cause
found: it is spread over the small matrix sums, with no line above 10%. These were not the
cause: the disabled GCC pass (`BLADE_GCC_PERM_GUARD`) and the rounding of each product in
a short sum. `BLADE_POOL_RETAIN=small`, which needs no change, gave 1.87 s before the fixes and 1.48 s
after them. The program keeps
its readable form: the rewrite packs three matrices into one 37-cell row.
