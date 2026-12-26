# Performance review, 2026-12-26

Twelve lanes compared Blade's emitted code with C and Fortran and built what they could. Baseline:
master 2750139. Branch: `claude/quirky-meitner-lxwt95`. Each lane's notes are `<lane>.md` in this
folder, its programs `bench/perf-review/<lane>/`. The gap rows are in `bench/notes/gap-register.md`,
section "Performance review, 2026-12-26".

STATUS OF THIS FILE: draft. Sections 1 and 2 wait for the measurement on the idle machine; no number
in a lane's notes is final (they were taken on a machine shared by fifteen agents, on a core whose
speed moved in phases).

## 1. Result

To be written from the idle run: baseline against final, serial and threaded, with gfortran 16.2,
ifx 2026.3, gcc 16.2 and clang 18, the rivals also with 512-bit vectors allowed.

## 2. Measurement

Method, store audit and tables: to be written from `/home/user/perf/final/` (driver `measure.sh`,
`store-audit.md`). Three default rows are not comparable with Fortran and are timed a second time
with the output stored: recur (`BLADE_REC_FOLD=0`), hashjoin (`BLADE_JOIN_AGG=0`), haloadjoint
(`BLADE_GATHER_ELIDE=0`).

## 3. Decided by the owner on 2026-12-26

| Decision | Commit | What it costs |
|---|---|---|
| Native C++ bodies for lu, lu_solve, solve, det, inv, cholesky, qr and the transforms, default on, as a stopgap | cb23170f | Two definitions per function. LU agrees with the source bit for bit; the others to rounding. Goes when Blade can subtract a contraction in place from a block of a `mut` array (`b4-native.md`). |
| The one-pass per-group fold is the default (G71) | 9d465f44 | Sums equal the interpreter's; prodsum differs in the last place in some groups. Two value pins of the cli cancellation fixture moved (1.0 to 5.0, and 1.0 to 2.0). |
| Blade's own exp, log, pow, sin, cos in the default regime; the platform libm's bits under `where repro`, `BLADE_FP_REPRO=1` and `BLADE_MATH=libm` | ba2e7da0 | Printed values of these functions may change in the last bit. The list of moved pins is in `b1.md`. |

Left to the owner: the pool band for blocks of 1 KB to 16 KB (acba1ee2), a commit of its own that
reverts alone.

## 4. Decided by the reviewer

- **Copy elision is opt-in** (97cdff5d). The pass left out copies that something still held: a name
  inside a type, a kernel shared by two instances, a closure that outlives the scope, a loop object
  that writes the original. The last two printed wrong values. Its escape rule is now stated once
  and it stays tested with the switch on. What a default-on version needs: `c4.md`, row G1319.
- **Range proofs keep caller facts.** A named function's parameter takes its bounds from every call
  in the program. This is sound only because Blade compiles whole programs. The assumption and the
  paths where a caller arrives later (sessions, the notebook's render lane, a second module) are
  written in the pass's header and pinned by tests.
- **The LLVM lane's unroll note is removed** (0cd10625). It cost up to 6.6 times on short sums.
- **Not built:** arrays without a row table (`c1-row-table.md`); check replay as one transformation
  of the shared IR instead of two text passes (`c2.md` section 12).

## 5. Faults the gates found in this branch, and their fixes

| Fault | Found by | Fixed in |
|---|---|---|
| Tiles fused multiply-adds inside `where repro` functions (partly a defect of master) | review | fdfa8ffb |
| Eight optimize text pins failed on the merged tree; one decline test had stopped testing anything | optimize | d6222f2b, 94cd37a0 |
| The blocked sweep no longer applied in a serial join | optimize | 94cd37a0 |
| Short folds read a fresh temporary with wider loads than its stores: 2.0 times master on a 45-cell sum | lane c2 | b04ffa35 |
| 23 generated names were not reserved: a program naming an array `__cj` failed with BL9002 | emitter-names | 48005fff |
| Folds over several axes handed a row to a scalar kernel: six programs failed to compile | full suite | 79053f5e |
| Copy elision: one compile failure, two wrong values | full suite, lane c4 | b21eee6d, 97cdff5d |
| lu, lu_solve and solve inside a `where repro` function ran the native body | lane b4 | cb23170f |

Defects of master found on the way: tiles fusing inside `where repro` (G1238); `prodsum` under
`where repro` (G1250); a row-kernel map followed by a map over `(m, m)` is refused with BL4005 though
nothing writes; the paper draft pinned BL3001 where the compiler gives BL3027; `syrk_tile_tests` ran
17 to 36 s a row because of subnormal inputs.

## 6. Open

To be completed from the register: the rows that are OPEN, PARTLY or PROPOSED, the known regression
left (a polynomial over a plain copy where the fold is a statement), the Windows name list, and what
was not tested.

## 7. Gates on the final tree

To be written: the full suite, `interp`, `opt-diff`, `llvm all`, `docs`, with their TOTAL lines.
