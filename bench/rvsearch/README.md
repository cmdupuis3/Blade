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
| This search, fitted noise model | 37.45 d, 1.06 m/s | 39.8 |
| This search, true noise model | 37.44 d | 74.0 |

The fitted rotation period is 24.8 d. This is one star, generated from the same family of
models the search assumes, so it shows that the program works, not how often it finds planets.

## Agreement

Blade and Fortran match the dense reference to 4e-14 in likelihood, chi^2, peak and summed
power, and each other to 6e-15 in every output. The amplitude and the false-alarm bound are
compared between the two programs only.

## Known limits

- **Slower than Fortran.** Median process time on a Ryzen 5800HS, 7 interleaved runs, 25 Dec
  2026 (label `rvsearch` in `bench/results/stats.csv`):

  | | 1 thread | 8 threads |
  |---|---:|---:|
  | Blade | 2.70 s | 0.64 s |
  | gfortran 16 | 0.31 s | 0.09 s |
  | ifx 2026.1 | 0.32 s | 0.09 s |

  Nearly all of it is the noise fit. Keeping small matrices on the stack and writing short
  sums in place made Blade 2.3 times faster than without them; the rest is not explained yet.
- **The noise fit can stop at the wrong solution**, in both programs. On 400 synthetic stars
  (half with a 0.30 m/s planet) 84 fits ended more than 3 below the best known log
  likelihood, the worst by 34; more generations did not help. Pulling each candidate toward a
  random one of the best 6, instead of the single best, left 14 at the same cost. Detection
  rates did not change. Not adopted yet.
- The noise is fitted with no planet in the model, so it absorbs part of the signal (z0
  drops from 74.0 to 39.8). Refitting with the candidate included did **not** find more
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
