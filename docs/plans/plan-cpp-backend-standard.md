# The C++ standard, and what the backend should fix first

Status: PLAN 2026-12-22. Built by 2026-12-23: items 1 to 7 (4 and 7 not measured in Blade's own output)
and item 10. Open: items 8 and 9. The text below is the plan as written. Reviewed master `b6c8aec1` with three Opus reviewers (runtime
headers; emitter; build and portability); the lead re-measured the claims marked **checked**.
g++ 16.2, nvcc 13.2, cl 14.51. Timings are compiler CPU seconds on a shared box.

## Verdict

**Stay on C++17. C++23 gains nothing measurable and slows every compile.** The review did find real
speed, but in what Blade emits, and all of it is available at C++17. If a later feature needs a newer
standard, the target is C++20 in every lane; nvcc 13.2 rejects C++23.

## What C++23 would change (checked)

30 emitted programs (12 examples, 18 corpus) compiled with the main lane's flags at 17 and 23:

- 25 give identical assembly. The other five have the same number of floating-point instructions
  (one swaps two FMA operand forms); the differences sit in `std::string`, `std::sort` and `std::vector`.
- Compile cost rises:

| | C++17 | C++20 | C++23 |
|---|---|---|---|
| Prelude, parse only | 1.81 | 2.83 | 3.53 |
| Smallest program, precompiled prelude | 1.48 | 1.84 | 2.42 |
| Precompiled prelude, MB | 77 | 113 | 121 |

### Features considered

| Feature | Finding |
|---|---|
| `[[assume]]`, unreachable, `[[likely]]` | g++ accepts them, or a builtin, at C++17 |
| `std::mdspan`, `a[i, j]` | Larger code; cannot carry `restrict`; no layout for packed triangles |
| Standard-library modules | Work, with identical assembly, but no faster than plain C++17 includes and slower than the precompiled prelude (08_burgers: 4.00 at C++20, 4.25 plain, 2.91 precompiled) (checked) |
| `std::print`, `std::format` | Printed text must stay byte-exact; the custom printer stays |
| Deducing `this` | Tidier recursive lambdas; a C++17 lambda gives the same code |
| Concepts, `bit_cast`, `std::endian` | About 20 clearer lines; C++20 is enough |
| Designated initializers | Blade already emits them, which C++17 does not allow (item 6) |
| `std::expected`, `generator`, `flat_map`, `<stdfloat>`, consteval tables | No use found, or a loss |

### Why not a C++23 host with C++20 CUDA

On Windows the split CUDA build sends the whole host `.cpp` through nvcc (`Build.fs:1668`), so the
host text is also capped at C++20 unless that build is redesigned.

## Work, in order (all at C++17)

### Stage 1: wrong results

1. **`gram(A, A)` returns garbage when A has zero columns at run time and BLAS is on** (checked;
   exit 0). `blade_linalg.hpp`, `blade_gram_same_{s,d,c,z}`: BLAS leaves the staging buffer unwritten
   and it is copied out. Return zeros when n = 0. `blade_gemv_*` / `blade_gemv_t_*` have the same gap
   at header level (reviewer); fix them together. `blade test` pins BLAS off, so the witness must run
   in a block that turns it on.
2. **CUDA ignores `BLADE_FP_CONTRACT=off`.** No nvcc line passes `-fmad=false` (checked), and nvcc
   fuses by default (reviewer, from PTX). Add the flag to all nvcc lines when contraction is off.
3. **The LLVM cache keeps stale programs after a clang upgrade** when clang is found on PATH:
   `resolveClang` returns the bare name, so `clangStamp` is always `clang:missing` (read, not run).
   Resolve the full path first.

### Stage 2: speed

4. **Read a loop's bound once.** `for (...; __i0 < xs.extents[0]; ...)` with Int64 stores never
   vectorizes, because the store may change the extent. A `const size_t` bound made a reduced loop
   **3.5 to 4.1x faster** at n = 1900 and 100300 (checked). Affects Int64 maps over a non-literal
   extent. The constants must go above the whole nest: a declaration between `collapse` loops is an
   error, and ivdep must stay next to its `for`. `genLoopBoundExpr` has about 20 callers, so the
   change belongs in the nest renderer, not in that function.
5. **Emit captured functions as plain lambdas.** A function that reads a module binding becomes a
   `std::function`, an indirect call per cell. `auto` made a reduced loop **3.6 to 5.1x faster**
   (checked). The safe rule exists (`setPlainCallables`, `CodeGen.fs:3370`: only called, never a
   value, not recursive) but is limited to readers of deferred maps; drop that limit. Let-bound
   lambdas (`CodeGenBinding.fs:11292`) need the same treatment. No example calls one per cell today,
   so expect gains in user programs, not in the examples.
6. **Drop dead functions, make the rest `static`.** With items 5 and 6 approximated by a text patch,
   compile CPU fell **44% on example 05 and 26% on example 02** (checked). Functions exported to DLL
   and CUDA builds stay external. In the same change, emit struct literals positionally
   (`CodeGenExpr.fs:499`): cl.exe rejects the current form at C++17 (reviewer).
7. **Convert small indices through `int32_t`.** `Float64(i)` does not vectorize on AVX2 from Int64 but
   does from Int32 (reviewer). Only for extents proved below 2^31.

### Stage 3: make a later move cheap

8. One definition of the standard. It is spelled in 38 places; add `Build.hostStd` / `deviceStd` and a
   self-test against new spellings. Add it to the tile-cache key, which omits it today.
9. `blade doctor` should check a minimum g++ version; it only prints the version now.
10. Turn the precompiled prelude on for Linux. It is Windows-only and roughly halves small compiles.

Not planned: replacing string-based emission with structured statements. Decisions made by re-reading
emitted text do cause recurring bugs (one contrived leak shown), but that is a project of its own.

## Checks

- Items 4 to 7: assembly witnesses that the loop vectorizes, `test interp`, `test opt-diff`,
  `--omp` (item 4 touches `collapse`), and an A/B on `bench/` for items 4 and 5.
- Item 1: runs with BLAS on, all four element types, zero rows and zero columns.
- Items 2 and 6: `test cuda`. One full suite at the end.

## When to reopen this

Move to C++20 when a feature with a measured gain needs it. First regenerate the reserved-name table
and remove `<chrono>` from the prelude, the largest single C++20 cost (reviewer: 98.6k to 79.5k lines).
Reconsider C++23 when nvcc accepts it on Windows and g++ stops calling it experimental.
