# g++ 15 and 16: a blended permutation placed ahead of its operand (G780)

Found on 2026-12-24 while closing G780 (`sp.ifft2` wrong at 2 x n). The generated C++ is not at fault. The guard
is `#pragma GCC optimize ("no-tree-forwprop")` in `src/cpp/blade_portability.hpp` and `-fno-tree-forwprop` in
`Build.optFlags`, both for g++ 15 and later (Blade's own builds use the option alone, gap G1154); `BLADE_GCC_PERM_GUARD=off` drops both. The register row has the runs.

Not filed upstream. A web search on 2026-12-24 found no Bugzilla PR for this route. Trunk commit 69a4682,
"forwprop: Fix the checks for blending vec perm sequences" (2026-12-08), rewrites the check
(`vec_perm_simplify_seq_v_in_before_p` compares both statements; the release branches compare one in
`can_blend_vec_perm_simplify_seqs_p`). The gcc-15 and gcc-16 release branches of 2026-12-24 do not have it.
That trunk fixes this case is read from the source, not run. Remove the guard when a fixed release is known.

Standalone test case, laid out for an upstream report (component tree-optimization, wrong-code, 15/16 regression, x86_64-pc-linux-gnu):

```c
/* Two butterflies {x0 + x1, x0 - x1} on two vectors.  The last-instance
   forwprop pass blends the two permutation sequences and emits the blended
   VEC_PERM_EXPR before the load that defines its second operand.
   gcc -O1 gcc-vec-perm-blend.c && ./a.out   aborts with 15.3.0, 16.1.0, 16.2.0
   (x86_64), not with 14.2.0 nor with -O0 or -fno-tree-forwprop.  */
typedef double v2 __attribute__ ((vector_size (16)));
typedef long long m2 __attribute__ ((vector_size (16)));

__attribute__ ((noipa)) void
butterflies (v2 *__restrict a, v2 *__restrict b)
{
  v2 la = *a;
  v2 x1 = __builtin_shuffle (la, la, (m2){ 1, 1 });
  v2 lb = *b;
  v2 y1 = __builtin_shuffle (lb, lb, (m2){ 1, 1 });
  v2 x0 = __builtin_shuffle (la, la, (m2){ 0, 0 });
  v2 y0 = __builtin_shuffle (lb, lb, (m2){ 0, 0 });
  v2 ra = __builtin_shuffle (x0 + x1, x0 - x1, (m2){ 0, 3 });
  v2 rb = __builtin_shuffle (y0 + y1, y0 - y1, (m2){ 0, 3 });
  *a = ra;
  *b = rb;
}

int
main (void)
{
  v2 a = { 1.0, 2.0 }, b = { 30.0, 10.0 };
  butterflies (&a, &b);
  if (a[0] != 3.0 || a[1] != -1.0 || b[0] != 40.0 || b[1] != 20.0)
    __builtin_abort ();
}
```

```
$ gcc -O1 gcc-vec-perm-blend.c && ./a.out                      # 15.3.0, 16.1.0, 16.2.0: Aborted
$ gcc -O1 -fno-tree-forwprop gcc-vec-perm-blend.c && ./a.out   # right
$ gcc -O2 -fchecking=2 gcc-vec-perm-blend.c                    # error: definition in block 2 follows the use
$ gcc -O1 -fdump-tree-forwprop1-details gcc-vec-perm-blend.c   # "Vec perm simplify sequences have been blended."
  x1_8 = VEC_PERM_EXPR <la_7, lb_10, { 1, 3 }>;
  lb_10 = *b_9(D);
```
14.2.0 (Ubuntu) is right at -O1, -O2 and -O3.
