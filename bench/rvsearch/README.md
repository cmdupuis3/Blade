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

Blade and Fortran match the dense reference to 6e-13 in likelihood, chi^2, peak and summed
power, and each other to 7e-15 in every output. The amplitude and the false-alarm bound are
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
  adds about 1.4 s. Five compiler fixes made since cut the time on 1 thread. The first three:
  2.81 to 1.54 s. The fourth, in a later session with the machine running slower: 2.03 to
  1.47 s by the program's own clock, Fortran 0.38 s. The fifth, with the machine back at its
  earlier speed: 1.11 to 0.97 s, Fortran 0.33 s. Blade is then about 3 times slower. The last
  section says where the time goes.
  Master of 26 Dec 2026, merged since, made this program slower: 1.09 s where the tree before
  the merge took 0.96 s (built by `blade compile`, medians of 9 interleaved runs). Its sums over
  32 interleaved chains lose on a sum whose terms are sums themselves (gap G1158). Such a sum
  now keeps one accumulator: 0.985 s, Fortran 0.325 s. Master's other new rules change nothing
  measurable here. The printed values moved in the last one or two digits.
  By threads, 27 Dec 2026, medians of 7 interleaved runs, the laptop under its `Silent` power
  plan (both programs gain less from threads than on 25 Dec):

  | | 1 thread | 2 | 4 | 8 |
  |---|---:|---:|---:|---:|
  | Blade | 1.02 s | 0.74 s | 0.48 s | 0.31 s |
  | gfortran 16 | 0.32 s | 0.23 s | 0.17 s | 0.12 s |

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

In the noise fit: the scan takes Fortran 3 ms. The fit alone (earlier search rule), 1 thread,
medians of 9 interleaved runs, 25 Dec 2026, after three compiler fixes made that day (gaps G1152
to G1154; before them 2.2 s). Each row removes one more thing from the generated C++ by hand; the
answer agrees to 13 digits throughout. What a row saves depends on the order. The second row has
since been built into the compiler (G1155), and most of the fourth (G1157: the functions that
fail only at their own checks keep no record, 1.13 to 0.95 s), so Blade now starts near there.

| | Time |
|---|---:|
| Blade as generated | 1.48 s |
| one block for the row pointers of a rank-3 array, not one per epoch (gap G1155) | 1.12 s |
| and freed blocks of every size reused | 1.12 s |
| and no call record for error messages (gap G1157) | 0.91 s |
| and every call inlined | 0.83 s |
| and rows found by arithmetic, and products free to fuse (gap G1156) | 0.60 s |
| gfortran, doing the same arithmetic as the Blade source | 0.46 s |
| gfortran, the committed program | 0.30 s |

The last two rows differ by the source, not the compiler. The Blade program computes S^-1 and K
twice an epoch, P H' five times, and S^-1 e for each of 25 pairs of columns; the Fortran one
computes each once, in one pass. By hand count that is some 1,170 multiplications an epoch against
640. The 0.14 s between 0.60 and 0.46 s has no cause found.

Computing S^-1 and K once in Blade means packing three matrices into one 37-cell row, so the
program keeps its readable form. That rewrite saves 0.1 s as generated and nothing after the
other changes. `BLADE_POOL_RETAIN=small` does not help: an earlier version of this page said it
did, but it only bypassed the precompiled header of gap G1154.
