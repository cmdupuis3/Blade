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

- **Not benchmarked.** The timings the programs print are not a comparison. In single
  untuned runs of 22 Dec 2026 Blade was much slower, nearly all of it in step 1. The first
  suspect was that the 3 x 3 and 4 x 4 matrices of each epoch were allocated on the heap,
  where the Fortran uses fixed local arrays. Since 25 Dec the compiler keeps most of them on
  the stack; the 3 x 3 result of `precision` is still allocated at every epoch. The effect
  on the time has not been measured.
- The noise is fitted with no planet in the model, so it absorbs part of the signal (z0
  drops from 74.0 to 39.8). Refitting with the candidate included is the usual cure.
- One planet, circular orbit, one instrument. The false-alarm bound treats the fitted noise
  as known.
- Sizes are compile-time constants: change every `SIZE` line in both programs together.
- `Point` in `rvsearch.blade` uses a plain index where the named one (`Par`) would read
  better. The search needs the position of each coordinate, to address its random numbers,
  and a label of `Par` is text: `Int64(i)` of one is refused (BL3019).
