# Blade examples

Eleven self-contained programs, each solving a realistic problem with the
idioms that fit it. They are a tour of the language's surface at working
scale (~150-250 lines each), not feature probes — for those see
`tests/corpus/`.

Run any of them from the repo root (needs g++ on PATH):

```
dotnet run -- run examples/01_weather_stations.blade
dotnet run -- check examples/01_weather_stations.blade   # typecheck only
```

Each file keeps the corpus conventions — a unique `// TEST:` first line and
`// EXPECT: name = value` comments documenting the verified output — so any
of them can be promoted into a suite category unchanged. Expected values
were derived independently of the compiler (exact hand arithmetic, plus
PowerShell reference implementations for cumulants, quadrature, and the
Euler simulation), and several examples also pin internal cross-checks.

| File | Problem | Idioms on display |
| --- | --- | --- |
| `01_weather_stations.blade` | Sensor-network QC and aggregation | unit-annotated columns (`Float<meters>`/`Float<celsius>` element types surviving the whole SQL surface), `mask`/`compound` WHERE, semijoin via `contains`, `group_by` + per-group `reduce` (the bare partial fold, no row kernel) and stdlib `mean` as a row kernel, foreign-key re-broadcast of computed aggregates, key-extractor `sort`, positional mask AND/OR, `intersect`/`union`, single-pass multi-statistic sweep (`<&!>`-fused `reduce`) |
| `02_portfolio_moments.blade` | Two-asset return analytics | `moments`/`comoments`/`cumulants` formers, the fused pool == `gram` == pooled-covariance three-way pin, `where comm` + `reynolds` packed symmetric storage, `decompact`, `independent()` + `where indep` licensed `Dist` algebra, `dist_affine` hedging pushforward |
| `03_signal_conditioning.blade` | Multi-channel DAQ conditioning | deferred `object_for` stages composed `>>@`, `@>>`, the duality identity, 3-way `<&!>` single-pass RMS/peak/mean, `<$>` dB post-map, `guard` gating, `<|>` failover, `object_for(<@>)`/`object_for(<&>)` sections with `|@>` chains, 3-way `zip`, `>>=`, `sequence`, `replicate`, `range`/`reverse` (with a `Float<seconds>`-annotated time axis) |
| `04_trajectory_sensitivity.blade` | Projectile with drag | unit-checked kinematics (derived `velocity`/`acceleration` units) both scalar and lifted to arrays (broadcasts compose unit signatures elementwise; the `Float<meters>` result annotation is checked, not trusted), `grad()` over a quadrature carried as a recursive array (an additive prefix sum through a named panel helper that grad inlines) with in-file finite-difference cross-checks, and the drag-coupled Euler dynamics as a recursive array — a genuine sequential recurrence expressed by structural induction on extent, not an imperative loop — whose inductive-arm `while` guard freezes the state at touchdown (the extent is a budget) |
| `05_streaming_telemetry.blade` | Distributed latency telemetry | `mstate` sufficient-statistic states, chained `mstate_merge` (monoid), merged == batch cumulant pin, `comoments_merge` pooled covariance, `dist_affine` KPI transform, `moments(d, k)` Wick/Isserlis reconstruction |
| `06_cg_selection_rules.blade` | Clebsch-Gordan selection rules | dependent record with range-refined fields and a named static `where` predicate — the record guards ARE the selection rules; construction outside the valid set panics; the same rules (sharing the predicate) as an enumerable constrained `static struct` domain whose solutions `idx_card` counts at compile time |
| `07_subgrid_closure_discovery.blade` | Learning a subgrid stress closure (3-D, rotational) | `sgs.grad`/`sgs.box_filter`/`sgs.stress` field formers (the exact stress IS a comoment; the divergence is a trace of partial-indexed gradient views), `ml.tensor_to_irreps`/`ml.sym_to_irreps` Cartesian bridges, a `where ml.equiv(O3)` CERTIFIED closure (`derive_tp` → `gated` → `derive_linear`) trained with `ad.grad`, and the trained model's baked-Wigner rotation certificate — inadmissible closures are unwritable |
| `08_burgers_les.blade` | Burgers DNS→LES closure discovery (a posteriori, Galilean) | in-language DNS truth (one recursive array over every time level), box filter as `Chunked<XD, 4>` segments + the per-run partial `reduce`, exact subgrid stress, least-squares Smagorinsky coefficient (a comoment ratio), a `where ml.galilean(...)` CERTIFIED Smagorinsky shape and closure (frame-dependent closures are BL4009), and the payoff pin: the learned closure beats the no-model LES 4× against filtered DNS |
| `09_qg_atmosphere.blade` | Quasigeostrophic atmosphere (pyqg port) | pseudo-spectral solver on `sp.fft2`/`sp.ifft2`, NOMINAL axes (`type Y`/`type X`, per-axis wavenumber arrays, typed-literal probes, `RF`/`CF` whole-array aliases), spectral tables as unary data-driven maps + `[+]` outer sums, every pyqg stage a named function, `for (A, B) in range<Y, X>` rank-2 co-iteration kernels, an `object_for` \|z\|² kernel reused across diagnostics, reductions as towers of bare partial `reduce` folds and `prodsum` row kernels, each time integration a recursive array whose slice is the `stack`ed AB3 state (the lag rotation IS the stack), block-local trajectories that hand out tuples of diagnostics, `import zarr` ICs + baked filter — no imperative loops; three verified regimes (Rossby wave vs analytic phase speed, McWilliams-84 selective decay, two-layer baroclinic growth), every pin mirrored to the ulp by `tools/qg_reference.fsx` |
| `10_pairwise_normalized_sums.blade` | Normalized pairwise sums without the pairwise array | kernel smoothing, two-pass softmax rows, the one-pass tuple-state online form, and matrix-valued rows -- each a per-row kernel whose body names a DEFERRED producer and folds it with a reduction join (`object_for(<&!>) <@> (reduce(w, (+)), prodsum(w, v))`), so the only allocation is the output; differential pins against the materialized M x N reference ([streaming-reductions](../docs/features/streaming-reductions.md)) |
| `11_storm_ring_assimilation.blade` | A miniature weather prediction centre on Lorenz-96 (a twin experiment) | the model's tangent-linear (`ad.jvp`) and adjoint (`ad.grad`) checked against each other and against central differences; the full Lyapunov spectrum from 40 tangent vectors re-orthogonalised by a Gram-Schmidt `let rec`; a localised ensemble Kalman filter over `let rec` cycles that estimates state AND forcing, its draws addressed with `r.normal_at`; `m.lu` once and `m.lu_solve` per right-hand side; error, spread, CRPS (a `where comm` pair kernel) and the rank histogram; incremental 4D-Var whose inner conjugate gradients stop on a `while` guard over a budget extent; the third-order comoment tensor in packed symmetric storage (`where comm(a, b, c)`), summed over every logical cell with `reduce(.., (+), axes = 3)`. The answers are chaotic in their last digits, so the pins are verdicts on checks with an independent right answer; the gaps met while writing it are gap-register rows G830 to G837 |
| `12_counting_symmetries.blade` | How many rotations does a data set have? | `lie.discover` on four seeded samples: a round cloud (3), a spindle (1), a box (0), and too few points to tell (-1) |
| `13_invented_symmetry.blade` | Can an encoder invent a symmetry the data do not have? | an invertible encoder trained with `ad.grad` and Adam, `lie.discover` before (1) and after (3), and a check against known facts that tells the real symmetry from the invented ones; about 80 s |
| `14_symmetries_of_dynamics.blade` | Which symmetries can a law of motion have, and which does it have? | `lie.allowed` caps the count from the fixed point, through any smooth distortion; `lie.discover_steps` counts on pairs of a state and the next |
| `15_position_and_velocity.blade` | Which symmetries of space can a motion with position and velocity have? | `lie.allowed_motion` reads the Jacobian block by block; `lie.discover_motion` counts, with no centre for velocities; `ad.jvp` carries velocities through a lens |

Beyond the numbered tour: `lsdft.blade` and `lswosa.blade` are full Lomb-Scargle
paper pipelines (the largest single programs in the repo), `lseof.bladenb` is their
notebook-form EOF sibling, and `physics/` is a separate 47-program corpus of short
physics derivations with its own README.

Four notebooks show equivariant networks whose symmetry is in the types
(`where ml.equiv(O3)` clauses the compiler verifies), each running in about a
minute in the notebook interpreter and illustrated throughout with plots:
`tetris_shapes.bladenb` (the deduction suite: refusals, a compiler-written clause,
chirality as a compile error, then a frozen certified body whose pseudoscalar
separates the mirror pair before training), `aspirin_energy.bladenb` (MD17 aspirin
CCSD: a certified energy model whose `ad.grad` forces rotate with the molecule to
1e-15), `matched_moments.bladenb` (clouds identical per sample through second
moments, and the rung x class confusion staircase predicted from representation
theory) and `cod_crystals.bladenb` (the same theorem on 1104 real crystal shells
from COD). Cells introduced as failing on purpose are the refusals; the
`// EXPECT:` pins hold for the other code cells concatenated into one program. `tools/` holds the `.fsx` reference
implementations the pins above cite; `data/` is the committed zarr store for `09`.
`tools/check_pins.ps1 <file.blade>` verifies one example's `// EXPECT:` pins in place (it runs
the program from its own directory and applies the harness's comparison rule), since
the examples are not part of a plain `blade test`; `blade test examples` runs all of them, this folder and
`physics/`, with the harness's own checker (`blade test --examples` adds them to the full suite).
