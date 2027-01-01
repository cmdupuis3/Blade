#!/usr/bin/env python3
"""The hand edits behind the QG table in section 16 of the review. edit.py IN.cpp OUTDIR writes A.cpp (no BL8006 checks) and B.cpp (A, and the
AB3 sum of ab3_fold as one loop). IN.cpp is `blade emit` of bench/micro/programs/qg.blade by the compiler of the review's branch at 5cd71795;
the names of the temporaries (v3797 ..) are that text's, so another compiler's output stops here with a KeyError-like message."""
import re, sys
s = open(sys.argv[1]).read(); out = sys.argv[2]
A, n = re.subn(r'\(\[&\]\(\)\{ if \(!\([^{}]*?\)\) \{ blade_rt::panic\("BL8006",[^;{}]*\); \} return 0; \}\)\(\)', '0', s)
print('range checks removed:', n); open(f'{out}/A.cpp', 'w').write(A)
def drop(t, v, rhs):
    b = f'        BLADE_IVDEP\n        for (size_t __fk = 0; __fk < __fp_cells; __fk++)\n            __fp___{v}[__fk] = {rhs};\n'
    if t.count(b) != 1: sys.exit(f'the loop of {v} is not in this text')
    return t.replace(b, '')
a = '__fp___v3797[__fk] = (d1 * __fp_h0[__fk]);'
if A.count(a) != 1: sys.exit('the first AB3 loop is not in this text')
i = A.index(a); st = A.rindex('        BLADE_IVDEP', 0, i); z = 'const std::complex<double>* BLADE_RESTRICT'; pb = 'nested_array_utilities::pool_base'
t = A[:st] + f'        {z} Fq = {pb}(q.data); {z} F1 = {pb}(h1.data); {z} F2 = {pb}(h2.data); const double* BLADE_RESTRICT Ff = {pb}(filt.data);\n' \
  + A[st:].replace(a, '__fp___v3797[__fk] = Ff[__fk] * (((Fq[__fk] + d1 * __fp_h0[__fk]) + d2 * F1[__fk]) + d3 * F2[__fk]);', 1)
for v, r in [('v3798', '(__fp_q[__fk] + __fp___v3797[__fk])'), ('v3799', '(d2 * __fp_h1[__fk])'), ('v3800', '(__fp___v3798[__fk] + __fp___v3799[__fk])'),
             ('v3801', '(d3 * __fp_h2[__fk])'), ('v3802', '(__fp___v3800[__fk] + __fp___v3801[__fk])'), ('ret1073741833', '(__fp_filt[__fk] * __fp___v3802[__fk])')]:
    t = drop(t, v, r)
open(f'{out}/B.cpp', 'w').write(t)
