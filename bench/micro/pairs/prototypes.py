#!/usr/bin/env python3
"""prototypes.py <case> <emitted.cpp> <out dir>: the hand edits of the emitted C++ behind section 10 of the review, one .cpp per form.

Cases: pairkernel (emitted with BLADE_DIRECT_ROWS=0), pairaction (BLADE_DIRECT_ROWS=1), gs (gs_product.blade, 50 x 3000).
Each edit asserts the text it replaces, so a compiler that emits something else fails here and is not measured as if it
were the form named. `exp` is called under names of this file: proto_sexp is the scalar libm function, proto_vexp has a simd
clone that g++ may take, libmvec's.
"""
import os, re, sys
case, src, out = sys.argv[1:4]
s = open(src).read()
os.makedirs(out, exist_ok=True)
DECL = '''#include <immintrin.h>
extern "C" double proto_sexp(double) __asm__("exp") __attribute__((const, nothrow));
extern "C" __attribute__((simd("notinbranch"))) double proto_vexp(double) __asm__("exp") __attribute__((const, nothrow));
extern "C" { __m256d _ZGVdN4v_exp(__m256d); __m256d _ZGVdN4v_proto_vexp(__m256d x) { return _ZGVdN4v_exp(x); }
__m512d _ZGVeN8v_exp(__m512d); __m512d _ZGVeN8v_proto_vexp(__m512d x) { return _ZGVeN8v_exp(x); } }
'''
def once(t, a, b):
    assert t.count(a) == 1, f"{t.count(a)} times: {a[:80]}"
    return t.replace(a, b)
def quiet(t):  # print the checksum and leave: the timed region ended above
    m = re.search(r'    cout << "\w+ completed in " .*?;\n', t); assert m
    return t[:m.end()] + '    cout << "checksum = " << checksum << endl; if (checksum != 0.0) return 0;\n' + t[m.end():]
def save(name, t): open(os.path.join(out, name + '.cpp'), 'w').write(t)
def with_exp(t, kind): return once(t, 'blade_libm::exp(', f'proto_{kind}(')

if case in ('pairkernel', 'pairaction'):
    k = s.index('static double lcg('); s = quiet(s[:k] + DECL + s[k:])

if case == 'pairkernel':
    m = re.search(r'\{ (\w+)\.data\[__i1 \+ __i0\], \1\.extents \+ 1 \}', s); assert m, 'no row-table read'
    pts, table = m.group(1), m.group(0)
    direct = once(s, table, f'{{ {pts}.data[0] + (__i1 + __i0) * {pts}.extents[1], {pts}.extents + 1 }}')
    save('table_sexp', with_exp(s, 'sexp')); save('direct_sexp', with_exp(direct, 'sexp'))
    save('table_vexp', with_exp(s, 'vexp')); save('direct_vexp', with_exp(direct, 'vexp'))
    # strips of 256 cells: the arguments, the scalar calls, the rest
    o = re.search(r'double\* BLADE_RESTRICT (__orow_\w+) = [^\n]*\n\s*BLADE_IVDEP\n\s*for \(size_t __i1 = 0; __i1 < 2503 - __i0; __i1\+\+\) \{\n.*?\n        \}\n', s[s.rindex('for (size_t __i0', 0, m.start()):], re.S)
    assert o
    whole, row = o.group(0), o.group(1); decl = whole[:whole.index('\n') + 1]
    for name, read in (('strip_table', f'{pts}.data[__i1 + __i0]'), ('strip_direct', f'{pts}.data[0] + 3 * (__i1 + __i0)')):
        strip = decl + f'''        {{ const double* p = {pts}.data[__i0]; const double p0 = p[0], p1 = p[1], p2 = p[2]; const size_t cnt = 2503 - __i0;
        alignas(64) double A[256], E[256];
        for (size_t s = 0; s < cnt; s += 256) {{ const size_t m = cnt - s < 256 ? cnt - s : 256;
          BLADE_IVDEP
          for (size_t k = 0; k < m; k++) {{ const size_t __i1 = s + k; const double* q = {read}; const double x = p0 - q[0], y = p1 - q[1], z = p2 - q[2]; A[k] = std::sqrt(5.0 * (x * x + y * y + z * z)) / 0.7; }}
          for (size_t k = 0; k < m; k++) E[k] = proto_sexp(-A[k]);
          BLADE_IVDEP
          for (size_t k = 0; k < m; k++) {{ const double a = A[k]; {row}[s + k] = ((1.0 + a) + (a * a) / 3.0) * E[k]; }} }} }}
'''
        save(name, once(s, whole, strip))

elif case == 'pairaction':
    # (`exp` is left as the compiler calls it: since 6a5017ed that is Blade's own vector body)
    assert 'pts.data[0] + (__i1 + __i0) * pts.extents[1]' in s
    save('four_actions', s)
    blocks = re.findall(r"    \{\n        /\* orbit action.*?\n    \}\n", s, re.S); assert len(blocks) == 4
    t = s
    for b in blocks[:-1]: t = once(t, b, '')
    names = ('z', 'u0', 'u1', 'u2')
    zero = 'for (size_t i = 0; i < 2503; i++) { ' + ' '.join(f'{n}.data[i] = 0;' for n in names) + ' }\n'
    body = '''{ double *R0 = z.data, *R1 = u0.data, *R2 = u1.data, *R3 = u2.data; const double *V0 = v0.data, *V1 = v1.data, *V2 = v2.data;
 const double p0 = V0[i], p1 = V1[i], p2 = V2[i]; const size_t m = 2503 - i;
 double c0 = R0[i] + x[0], c1 = R1[i] + x[0] * p0, c2 = R2[i] + x[0] * p1, c3 = R3[i] + x[0] * p2;
 double* BLADE_RESTRICT r0 = R0 + i; double* BLADE_RESTRICT r1 = R1 + i; double* BLADE_RESTRICT r2 = R2 + i; double* BLADE_RESTRICT r3 = R3 + i;
 const double* BLADE_RESTRICT q0 = V0 + i; const double* BLADE_RESTRICT q1 = V1 + i; const double* BLADE_RESTRICT q2 = V2 + i;
 #pragma omp simd reduction(+:c0, c1, c2, c3)
 for (size_t j = 1; j < m; j++) { const double w_ = x[j]; r0[j] += w_; r1[j] += w_ * p0; r2[j] += w_ * p1; r3[j] += w_ * p2;
   c0 += w_; c1 += w_ * q0[j]; c2 += w_ * q1[j]; c3 += w_ * q2[j]; }
 R0[i] = c0; R1[i] = c1; R2[i] = c2; R3[i] = c3; }
'''
    save('one_pass', once(t, blocks[-1], zero + '{ const double* x = nested_array_utilities::pool_base(w.data); for (size_t i = 0; i < 2503; i++) { ' + body + ' x += 2503 - i; } }\n'))
    u, moved = once(t, blocks[-1], ''), ''
    for n in names:
        m = re.search(rf"    static constexpr const size_t {n}_extents\[1\].*?\n    Array<double, 1> {n} = .*?;\n", u, re.S); assert m
        moved += m.group(0); u = once(u, m.group(0), '')
    u = once(u, '    double* __opool_w =', moved + zero + '    double* __opool_w =')
    j = u.index('\n        }\n', u.index('__orow_w[__i1] =')) + len('\n        }\n')
    save('behind_rows', u[:j] + '{ const size_t i = __i0; const double* BLADE_RESTRICT x = __orow_w; ' + body + '}\n' + u[j:])

elif case == 'gs':
    # (emitted with BLADE_VECTOR_WIDTH=256: the text as it was before the loop asked for its width)
    save('emitted', s)
    i = s.index('BLADE_IVDEP\n', s.index('for (int64_t __kv')); j = s.index('for (int64_t __kv', s.index('for (int64_t __kv', i) + 5)
    m = re.match(r'BLADE_IVDEP\s*for \(int64_t (\w+) = (\w+); \1 < (\w+); \1\+\+\)', s[i:j]); assert m
    lo, hi = m.group(2), m.group(3)
    ring, slot = re.search(r'(__v\d+)\[(__v\d+)\]\[\(static_cast<int64_t>\(__v\d+\) - [^\]]*\]\[\(static_cast<int64_t>\(\(__v\d+ - 1LL', s[i:j]).groups()
    dest = re.findall(rf'\n\s*{ring}\[(__v\d+)\][^\n]*= __v\d+;', s[i:j])[-1]
    loops = re.findall(r'for \(int64_t (__kv\d+) =', s[:i]); front, sweep = loops[-3], loops[-2]
    def rows(cell):
        old = f'({slot} < 0 ? 0 : {slot})'
        return f'''{{ const double* BLADE_RESTRICT P = &{ring}[{old}][{sweep}][0]; const double* BLADE_RESTRICT M = {sweep} > 0 ? &{ring}[{old}][{sweep} - 1][0] : P;
double* BLADE_RESTRICT O = &{ring}[{dest}][{sweep}][0]; const int64_t r = {front} - 2 * {sweep};
BLADE_IVDEP
for (int64_t k = {lo}; k < {hi}; k++) O[k] = 0.25 * (P[k-1] + P[k] + M[k+1] + M[k] + scale * ({cell})); }}
'''
    for name, cell in (('row_pointers', '(blade_arith::i64_to_f64(k) + 1.0) * (blade_arith::i64_to_f64(r - k) + 1.0)'),
                       ('row_pointers_int32', '((double)(int32_t)k + 1.0) * ((double)(int32_t)(r - k) + 1.0)'),
                       ('row_pointers_int32_plus1', '(double)(int32_t)(k + 1) * (double)(int32_t)(r - k + 1)')):
        save(name, s[:i] + rows(cell) + s[j:])
    for pad in (3024, 3056, 3100):
        save(f'ring_{pad}', once(s, f'{ring}_extents[3] = {{ 2, 50, 3000 }}', f'{ring}_extents[3] = {{ 2, 50, {pad} }}'))
else:
    sys.exit(f'unknown case {case}')
