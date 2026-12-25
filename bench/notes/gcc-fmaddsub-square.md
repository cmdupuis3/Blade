# g++ 15.0 to 15.2: a permuted product taken for a multiplication (G1066)

Found on 2026-12-25 from the red runs of CI's Linux smoke lane: `ubuntu-latest` had become Ubuntu 26.04, whose g++ is
15.2.0. The generated C++ is not at fault. It is GCC PR 124802, fixed in 15.3 and 16.1. It is another fault than G780's
([gcc-vec-perm-blend.md](gcc-vec-perm-blend.md)), and G780's guard does not help.

One complex butterfly `x0 + w * x1, x0 - w * x1` is enough. The vectorizer's pattern for an alternating
`a * b - c, a * b + c` (`addsub_pattern::recognize` in `tree-vect-slp-patterns.cc`) asks `vect_match_expression_p` whether
an operand is a multiplication. In 15.1 and 15.2 that answers yes for a permutation OF a multiplication, and the program
computes `(a * b) * (a * b) -+ c`, without a message. 15.3 adds one test (`SLP_TREE_CODE (node) == VEC_PERM_EXPR`: no).
The pattern is tried under `-ffp-contract=fast` only, which is g++'s default, and needs a target with FMA.

```c
__attribute__ ((noipa)) void
butterfly (double *__restrict x, const double *__restrict w)
{
  double tr = x[2] * w[0] - x[3] * w[1];
  double ti = x[2] * w[1] + x[3] * w[0];
  double ar = x[0], ai = x[1];
  x[0] = ar + tr;
  x[1] = ai + ti;
  x[2] = ar - tr;
  x[3] = ai - ti;
}

int
main (void)
{
  double x[4] = { 1, 2, 3, 4 }, w[2] = { 5, 7 };
  butterfly (x, w);
  if (x[0] != -12 || x[1] != 43 || x[2] != 14 || x[3] != -39)
    __builtin_abort ();
}
```

| g++ | `-O2 -mfma` | with `-ffp-contract=on` |
|---|---|---|
| 14.2.0 (Ubuntu) | right | not run |
| 15.1.0, 15.2.0 (conda-forge) | Aborted | right |
| 15.3.0, 16.1.0, 16.2.0 (conda-forge) | right | right |

`-O3` and `-march=x86-64-v3` give the same. `-fno-tree-forwprop` does not help. `-fno-tree-slp-vectorize` helps in this
case, but the loop vectorizer reaches the same pattern. 15.0 (a development version) was not run.

The guard, for 15.0 to 15.2: `-ffp-contract=on` after `fast` on Blade's command line (`Build.contractGuardFlagsFor`) and
`#pragma GCC optimize ("-ffp-contract=on")` in `src/cpp/blade_portability.hpp` for programs compiled by hand. `on` still
makes a fused multiply-add inside one expression, but not across statements. Its cost was not measured.
`BLADE_GCC_PERM_GUARD=off` drops both guards.

Not examined: 15.3 also changes the pattern for a whole complex product (`vect_validate_multiplication`), which 15.1 and
15.2 try whatever the contraction mode is. x86-64 has no instruction for it at Float32 or Float64, but AArch64 with FCMA has.
