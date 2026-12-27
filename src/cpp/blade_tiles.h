/* blade_tiles.h -- the PURE arithmetic core of Blade's packed tiles.
 *
 * C99 AND C++ (no templates, no allocation, no threads, no TLS), so ONE copy of
 * the arithmetic serves both lanes: the C++ lane's driver (blade_packed_gemm.hpp,
 * blade_pgemm::dsyrk_tri) includes it today; the LLVM lane's serial driver
 * (bench/notes/microkernel-sketches-review.md item M6) is meant to compile the
 * same header as a C translation unit. Everything here works on caller-provided
 * buffers and row pointers, so neither driver's array representation leaks in:
 * a driver hands the pack the W source ROWS it wants and the tile the MR output
 * ROW POINTERS it owns.
 *
 * THE OPERATION. Same-array row contraction over Blade's packed triangle,
 *     C(i, j) = sum_s X(i, s) * X(j, s),   i + S <= j < p,
 * S = 0 the inclusive (SymIdx) triangle, S = 1 the strict one. Output row i is
 * LEFT-JUSTIFIED row-major: crow_i[j - i - S] is cell (i, j) -- exactly the row
 * footprint `allocate<>` builds for a packed rank-2 group, so the tile writes the
 * pool in place.
 *
 * THE ARITHMETIC CONTRACT (bench/notes/phase2-microkernel-plan.md section 3).
 * Every output cell is ONE chain: seeded +0.0 (the serial prodsum's `__ps = 0`),
 * then `acc += X(i, s) * X(j, s)` for s ASCENDING, the product in source factor
 * order (row i -- the broadcast -- first). The sample loop runs OUTSIDE the
 * register tile and is never peeled, split or padded; a K block stores the exact
 * partial and the next block reloads it as its initial accumulator
 * (never `C += block`), which adds no rounding. Hence:
 *   - under -ffp-contract=off the tile is bitwise the serial per-cell dot by
 *     construction (no operation may fuse in either);
 *   - under -ffp-contract=fast it is written in VECTOR EXTENSIONS (`c += a * b`),
 *     never FMA intrinsics, so contraction is governed by the same flag as the
 *     scalar `__ps += a[t] * b[t]` -- both fuse, verified per compiler by the
 *     raw-bit tests (cpp/syrk_tile_tests.cpp) and a vfmadd count.
 * Zero padding (rows past the edge, columns past p) feeds only lanes that are
 * computed and never stored; below-diagonal lanes of a tile that straddles the
 * diagonal are likewise computed and never stored.
 *
 * TILE: MR broadcast rows (the smaller index i) x NR = NV vectors of VL lanes
 * (the larger index j, contiguous in the output row). ONE text, its shape a
 * property of the target:
 *   32-byte vectors: 6 x 8  (12 accumulators + 2 B + 1 broadcast = 15 of 16
 *                    ymm; 8 loads per 12 vector FMAs, vs 2 per FMA for the
 *                    per-cell dot);
 *   AVX-512:         8 x 24 (24 accumulators + 3 B + 1 broadcast = 28 of 32
 *                    zmm; 11 loads per 24).
 * Those are the double shapes. Float32 has the same registers and twice the
 * lanes: 6 x 16 and 8 x 48. The tile's text is in blade_tile_core.h, once.
 * The shape is speed only: a cell is one chain in either, so the two store the
 * same bits. -DBLADE_TILE_32BYTE keeps 6 x 8 on an AVX-512 target (tests, A/B).
 * The expert Fortran (bench/kernels/gram/expert.f90) vectorizes over i because
 * ITS triangle is column-packed; Blade's is row-packed, so the same tile is
 * transposed onto j.
 */
#ifndef BLADE_TILES_H
#define BLADE_TILES_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(__AVX512F__) && !defined(BLADE_TILE_32BYTE)
#define BLADE_TILE_VBYTES 64
#define BLADE_TILE_NV 3
#define BLADE_TILE_MR 8
#else
#define BLADE_TILE_VBYTES 32
#define BLADE_TILE_NV 2
#define BLADE_TILE_MR 6
#endif
/* Lanes per vector and columns per tile, for double (blade_tile_core.h takes its own). */
#define BLADE_TILE_VL (BLADE_TILE_VBYTES / 8)
#define BLADE_TILE_NR (BLADE_TILE_VL * BLADE_TILE_NV)

#if defined(__GNUC__) || defined(__clang__)
#define BLADE_TILES_VECTOR 1

#if BLADE_TILE_VBYTES == 64
#include <immintrin.h>    /* masked loads and stores only: they move cells, never compute */
#endif

/* The paired 4 x 4 antisym tile's vector. */
typedef double blade_tile_v4d __attribute__((vector_size(32)));

/* clang splits 64-byte vectors in two under its 256-bit preference unless the
 * function says it needs them; the attribute survives inlining. */
#if defined(__clang__) && BLADE_TILE_VBYTES == 64
#define BLADE_TILE_WIDE __attribute__((min_vector_width(512)))
#else
#define BLADE_TILE_WIDE
#endif
#define BLADE_TILE_INLINE static inline __attribute__((always_inline)) BLADE_TILE_WIDE

#define BLADE_TILE_SCALE_NONE 0
#define BLADE_TILE_SCALE_DIV 1
#define BLADE_TILE_SCALE_MUL 2

/* L_h for vector h (VL lanes) of an edge tile (blade_tile_core.h). Signed: j0 + w - i0 - S may be
 * negative (a vector wholly below the diagonal); no unsigned underflow. */
BLADE_TILE_INLINE size_t blade_tri_live_rows(size_t i0, size_t j0, size_t mr, size_t nr,
                                             size_t S, size_t h, size_t VL) {
    const size_t w = nr < VL * (h + 1) ? nr : VL * (h + 1);   /* lanes of this vector's end */
    long long t;
    if (nr <= VL * h) return 0;
    t = (long long)j0 + (long long)w - (long long)i0 - (long long)S;
    if (t <= 0) return 0;
    return (size_t)t < mr ? (size_t)t : mr;
}

/* The lanes q0 <= q < nr of a row that fall in vector h (VL lanes), as a mask. */
BLADE_TILE_INLINE unsigned blade_tile_lanes(size_t q0, size_t nr, size_t h, size_t VL) {
    const size_t lo = q0 > VL * h ? q0 - VL * h : 0, hi = nr > VL * h ? nr - VL * h : 0;
    const unsigned all = (1u << VL) - 1u;
    return (hi >= VL ? all : (1u << hi) - 1u) & (lo >= VL ? 0u : all << lo);
}

/* THE BLOCK TRANSPOSE under every transposing pack: for r < rows and q < cnt,
 *     dst[q * W + r] = src[r][s + q],
 * times scale[s + q] when there is a scale (scale first: the simplex's W panel),
 * and zero for rows <= r < BLADE_TILE_TB, so a ragged panel's padding costs
 * nothing. rows, cnt <= BLADE_TILE_TB: 8 with AVX-512, else 4. It moves cells and
 * computes only the one product. */
#if BLADE_TILE_VBYTES == 64
#define BLADE_TILE_TB 8
static inline void blade_tile_transpose(const double* const* src, size_t rows, size_t s, size_t cnt, const double* scale,
                                        double* dst, size_t W) {
    __m512d a[8], t[8], u[8];
    const __mmask8 m = (__mmask8)((1u << cnt) - 1u);
    size_t r;
    for (r = 0; r < 8; r++) {
        a[r] = r < rows ? _mm512_maskz_loadu_pd(m, src[r] + s) : _mm512_setzero_pd();
        if (scale) a[r] = _mm512_mul_pd(_mm512_maskz_loadu_pd(m, scale + s), a[r]);
    }
    for (r = 0; r < 8; r += 2) { t[r] = _mm512_unpacklo_pd(a[r], a[r + 1]); t[r + 1] = _mm512_unpackhi_pd(a[r], a[r + 1]); }
    for (r = 0; r < 8; r += 4) {
        u[r] = _mm512_shuffle_f64x2(t[r], t[r + 2], 0x88); u[r + 1] = _mm512_shuffle_f64x2(t[r + 1], t[r + 3], 0x88);
        u[r + 2] = _mm512_shuffle_f64x2(t[r], t[r + 2], 0xdd); u[r + 3] = _mm512_shuffle_f64x2(t[r + 1], t[r + 3], 0xdd);
    }
    for (r = 0; r < 4; r++) {
        if (r < cnt) _mm512_storeu_pd(dst + r * W, _mm512_shuffle_f64x2(u[r], u[r + 4], 0x88));
        if (r + 4 < cnt) _mm512_storeu_pd(dst + (r + 4) * W, _mm512_shuffle_f64x2(u[r], u[r + 4], 0xdd));
    }
}
#ifdef __cplusplus
static inline void blade_tile_transpose(const float* const* src, size_t rows, size_t s, size_t cnt, const float*,
                                        float* dst, size_t W) {
    __m256 t[8], u[8];
    size_t r;
    for (r = 0; r < 8; r++) {
        if (r >= rows) t[r] = _mm256_setzero_ps();
        else if (cnt == 8) t[r] = _mm256_loadu_ps(src[r] + s);
        else {
            float e[8] = {0};
            memcpy(e, src[r] + s, cnt * sizeof(float));
            t[r] = _mm256_loadu_ps(e);
        }
    }
    for (r = 0; r < 8; r += 2) { u[r] = _mm256_unpacklo_ps(t[r], t[r + 1]); u[r + 1] = _mm256_unpackhi_ps(t[r], t[r + 1]); }
    for (r = 0; r < 8; r += 4) {
        t[r] = _mm256_shuffle_ps(u[r], u[r + 2], 0x44); t[r + 1] = _mm256_shuffle_ps(u[r], u[r + 2], 0xee);
        t[r + 2] = _mm256_shuffle_ps(u[r + 1], u[r + 3], 0x44); t[r + 3] = _mm256_shuffle_ps(u[r + 1], u[r + 3], 0xee);
    }
    for (r = 0; r < 4; r++) {
        if (r < cnt) _mm256_storeu_ps(dst + r * W, _mm256_permute2f128_ps(t[r], t[r + 4], 0x20));
        if (r + 4 < cnt) _mm256_storeu_ps(dst + (r + 4) * W, _mm256_permute2f128_ps(t[r], t[r + 4], 0x31));
    }
}
#endif
#else
#define BLADE_TILE_TB 4
#define BLADE_TILE_TRANSPOSE4(REAL)                                                                            \
static inline void blade_tile_transpose(const REAL* const* src, size_t rows, size_t s, size_t cnt, const REAL* scale, \
                                        REAL* dst, size_t W) {                                                 \
    REAL t[4][4];                                                                                              \
    size_t r, q;                                                                                               \
    if (rows == 4 && cnt == 4) {   /* the compiler's own 4 x 4 */                                              \
        for (q = 0; q < 4; q++) for (r = 0; r < 4; r++) t[q][r] = src[r][s + q];                               \
        for (q = 0; q < 4; q++) for (r = 0; r < 4; r++) dst[q * W + r] = scale ? scale[s + q] * t[q][r] : t[q][r]; \
    } else                                                                                                     \
        for (q = 0; q < cnt; q++)                                                                              \
            for (r = 0; r < 4; r++) dst[q * W + r] = r >= rows ? (REAL)0 : scale ? scale[s + q] * src[r][s + q] : src[r][s + q]; \
}
#ifdef __cplusplus
BLADE_TILE_TRANSPOSE4(float)
#endif
BLADE_TILE_TRANSPOSE4(double)
#undef BLADE_TILE_TRANSPOSE4
#endif

#ifdef __cplusplus
#undef BLADE_TILE_VL
#define BLADE_TILE_VL (BLADE_TILE_VBYTES / 4)
#define BLADE_TILE_REAL float
#define BLADE_TILE_VEC blade_tile_vecf
#include "blade_tile_core.h"
#undef BLADE_TILE_REAL
#undef BLADE_TILE_VEC
#undef BLADE_TILE_SPLAT
#undef BLADE_TILE_MASK_LOAD
#undef BLADE_TILE_MASK_STORE
#undef BLADE_TILE_VL
#define BLADE_TILE_VL (BLADE_TILE_VBYTES / 8)
#endif
/* double last: the antisym and simplex parts below use its macros. */
#define BLADE_TILE_REAL double
#define BLADE_TILE_VEC blade_tile_vec
#include "blade_tile_core.h"

/* ===========================================================================
 * PANEL ALIGNMENT (shared by every driver). A triangle's column (or k) axis
 * of extent `len` is cut into ceil(len / W) panels of W lanes; `len mod W`
 * lanes of one panel are padding, computed and never stored. The ragged
 * panel is placed FIRST (the low end), not last: a row (prefix) only visits
 * the panels from its diagonal rightward, so a ragged panel at the low end is
 * skipped by every row whose diagonal lies past it -- almost all of them --
 * while a ragged panel at the high end is visited by every row. (p = 171:
 * the last k panel was 3 of 8 lanes real and visited by every (i, j) prefix;
 * top-aligned, the 3-lane panel is k < 3, below the diagonal for every
 * j >= 3.) No cell's chain changes: a panel is a grouping of columns.
 * Panel q of a block [base, base + len): lanes [lo, hi), stored at slot q
 * (q * W doubles per sample in the packed buffer).
 * ======================================================================== */
BLADE_TILE_INLINE size_t blade_tile_npanels(size_t len, size_t W) { return (len + W - 1) / W; }

BLADE_TILE_INLINE size_t blade_tile_panel_lo(size_t base, size_t len, size_t W, size_t q) {
    const size_t nq = blade_tile_npanels(len, W);
    const size_t hi = base + len - (nq - 1 - q) * W;          /* this panel's end */
    return (q == 0) ? base : hi - W;
}

BLADE_TILE_INLINE size_t blade_tile_panel_hi(size_t base, size_t len, size_t W, size_t q) {
    const size_t nq = blade_tile_npanels(len, W);
    return base + len - (nq - 1 - q) * W;
}

/* The first panel whose end lies past column `jmin` (the row's diagonal cell),
 * i.e. the first panel the row visits. */
BLADE_TILE_INLINE size_t blade_tile_panel_first(size_t base, size_t len, size_t W, size_t jmin) {
    const size_t nq = blade_tile_npanels(len, W);
    if (jmin <= base || nq == 0) return 0;
    {
        /* need hi(q) = base + len - (nq - 1 - q) W > jmin  <=>  nq - 1 - q < (base + len - jmin) / W */
        const size_t room = base + len - jmin;                /* > 0 when jmin < base + len */
        const size_t skip = (room == 0) ? nq : (room - 1) / W; /* panels from the end that still reach jmin, minus one */
        return (skip >= nq) ? 0 : nq - 1 - skip;
    }
}

/* ===========================================================================
 * THE ANTISYM PAIR (bench/notes/microkernel-sketches-review.md M7).
 *     L(i, j) = P(i, j) - Q(i, j),   i < j < p   (the STRICT triangle, S = 1)
 *     P = sum_s X(i, s) * Y(j, s)    the source's prodsum(a(cx), b(cy))
 *     Q = sum_s X(j, s) * Y(i, s)    the source's prodsum(b(cx), a(cy))
 * X(r, s) = Z(r, cx, s), Y(r, s) = Z(r, cy, s). Each of P and Q is ONE chain
 * per cell -- seeded +0.0, ascending s, the product in SOURCE factor order
 * (P: the broadcast X(i) first; Q: the VECTOR X(j) first) -- and the
 * subtraction happens ONCE per cell after both chains complete (never a
 * per-s or per-block difference, which would re-associate). The whole sample
 * chain runs inside one tile visit -- no partial ever reaches the pool; the
 * optional sample blocks (blade_anti_kc below) spill the exact P / Q partials
 * to the visit's own stack and reload them -- which is the serial form's
 * operation sequence verbatim: bitwise
 * under -ffp-contract=off by construction, and the one-fma-per-step chain
 * under =fast (both verified by cpp/row_contraction_tile_tests.cpp).
 *
 * Output: row i of the strict packed triangle is crow_i[j - i - 1].
 * ======================================================================== */

/* The Q pass's s loop: c[r][h] += B(s, vector h) * A(r, s) -- the VECTOR
 * operand first (Q's source product is X(j, s) * Y(i, s)). */
BLADE_TILE_INLINE void blade_tri_kloop_vb(size_t kc, const double* ap, const double* bp,
                                          blade_tile_vec c[BLADE_TILE_MR][BLADE_TILE_NV]) {
    size_t s, r, h;
    for (s = 0; s < kc; s++) {
        blade_tile_vec b[BLADE_TILE_NV];
        for (h = 0; h < BLADE_TILE_NV; h++) b[h] = blade_tile_load(bp + s * BLADE_TILE_NR + h * BLADE_TILE_VL);
        for (r = 0; r < BLADE_TILE_MR; r++) {
            const double a = ap[s * BLADE_TILE_MR + r];
            const blade_tile_vec av = BLADE_TILE_SPLAT(a);
            for (h = 0; h < BLADE_TILE_NV; h++) c[r][h] += b[h] * av;   /* X(j, s) * Y(i, s): source factor order */
        }
    }
}

BLADE_TILE_INLINE blade_tile_v4d blade_tile_scale4(blade_tile_v4d v, int sk, double sc) {
    const blade_tile_v4d s = {sc, sc, sc, sc};
    return sk == BLADE_TILE_SCALE_DIV ? v / s : sk == BLADE_TILE_SCALE_MUL ? v * s : v;
}

/* Store P - Q (then the scale) for the real lanes of one row of a tile: lane
 * q is cell (i, j0 + q), real iff q < nr and j0 + q >= i + 1. A row whose
 * lanes are all real takes the vector path; an offset is formed only for a
 * real lane. NRW = the tile's NR, or 4 for the paired tile. */
BLADE_TILE_INLINE void blade_anti_store_row(double* crow, size_t i, size_t j0, size_t nr,
                                            size_t NRW, const double* pr, const double* qr,
                                            int sk, double sc) {
    size_t q;
#if BLADE_TILE_VBYTES == 64
    if (NRW == BLADE_TILE_NR) {
        const size_t q0 = i + 1 > j0 ? i + 1 - j0 : 0;
        for (q = 0; q < BLADE_TILE_NV; q++) {
            const unsigned m = blade_tile_lanes(q0, nr, q, 8);
            blade_tile_vec pv, qv;
            if (!m) continue;
            memcpy(&pv, pr + 8 * q, 64);
            memcpy(&qv, qr + 8 * q, 64);
            BLADE_TILE_MASK_STORE((void*)((uintptr_t)crow + 8 * (j0 + 8 * q - i - 1)), m,
                                  blade_tile_scalev(pv - qv, sk, sc));
        }
        return;
    }
#endif
    if (nr == NRW && j0 >= i + 1) {
        double* dst = crow + (j0 - i - 1);
        for (q = 0; q < NRW; q += 4) {
            blade_tile_v4d pv, qv, lv;
            memcpy(&pv, pr + q, 32);
            memcpy(&qv, qr + q, 32);
            lv = blade_tile_scale4(pv - qv, sk, sc);
            memcpy(dst + q, &lv, 32);
        }
    } else {
        for (q = 0; q < nr; q++)
            if (j0 + q >= i + 1) crow[j0 + q - i - 1] = blade_tile_scale1(pr[q] - qr[q], sk, sc);
    }
}

/* The sample block of an antisym tile visit. The whole chain still runs inside
 * ONE visit, but in blocks of at most `kc` samples: block b runs the P chain
 * over its samples (continuing from P's exact binary64 partial, held in the
 * tile's own spill -- never the pool), then the Q chain likewise,
 * so the two MR x kc row panels and the two kc x NR column panels of one block
 * (6 x 8, kc = 128: 6 + 8 KB per pass) are L1-resident instead of the whole-n
 * panels (n = 401: 19 + 26 KB per pass, L2). A spill-and-reload of the exact
 * partial adds no rounding, so the bits are those of the unblocked visit.
 * kc = 0 means the whole chain in one block (the previous schedule). */
BLADE_TILE_INLINE size_t blade_anti_kc(size_t n, size_t kcMax) {
    size_t nkb;
    if (kcMax == 0 || n <= kcMax) return n;
    nkb = (n + kcMax - 1) / kcMax;              /* balanced blocks, never a runt */
    return (n + nkb - 1) / nkb;
}

/* SEQUENTIAL MR x NR (the reviewed default): the gram tile's register budget
 * run TWICE per sample block --
 * P with the X(i) / Y(j) panels, spilled to MR x NR stack doubles, then Q with
 * Y(i) / X(j), spilled likewise -- and one subtraction per real lane after
 * the last block. axp/ayp: s-major MR-wide X(i) / Y(i) panels; bxp/byp:
 * s-major NR-wide X(j) / Y(j) panels; crow[r] for r < mr; kcMax the sample
 * block cap (0 = whole chain). */
BLADE_TILE_INLINE void blade_anti_tile_seq(size_t n, const double* axp, const double* ayp,
                                           const double* bxp, const double* byp,
                                           double* const* crow, size_t i0, size_t j0,
                                           size_t mr, size_t nr, int sk, double sc,
                                           size_t kcMax) {
    blade_tile_vec c[BLADE_TILE_MR][BLADE_TILE_NV];
    double P[BLADE_TILE_MR][BLADE_TILE_NR];
    double Q[BLADE_TILE_MR][BLADE_TILE_NR];
    const size_t kcn = blade_anti_kc(n, kcMax);
    size_t r, h, pc;
#if BLADE_TILE_VBYTES == 64
    size_t L[BLADE_TILE_NV];                      /* an edge tile runs only its live lanes */
    for (h = 0; h < BLADE_TILE_NV; h++) L[h] = blade_tri_live_rows(i0, j0, mr, nr, 1, h, BLADE_TILE_VL);
#define BLADE_ANTI_KLOOP(FN, FN_LIVE, a, b) FN_LIVE(kc, a, b, c, L)
#else
#define BLADE_ANTI_KLOOP(FN, FN_LIVE, a, b) FN(kc, a, b, c)
#endif
    for (r = 0; r < BLADE_TILE_MR; r++) {
        size_t q;
        for (q = 0; q < BLADE_TILE_NR; q++) { P[r][q] = 0.0; Q[r][q] = 0.0; }
    }
    for (pc = 0; pc < n; pc += kcn) {             /* ascending: the chain order */
        const size_t kc = (n - pc) < kcn ? (n - pc) : kcn;
        for (r = 0; r < BLADE_TILE_MR; r++)
            for (h = 0; h < BLADE_TILE_NV; h++) memcpy(&c[r][h], P[r] + h * BLADE_TILE_VL, BLADE_TILE_VBYTES);
        BLADE_ANTI_KLOOP(blade_tri_kloop, blade_tri_kloop_live, axp + pc * BLADE_TILE_MR, byp + pc * BLADE_TILE_NR);   /* P: X(i, s) * Y(j, s) */
        for (r = 0; r < BLADE_TILE_MR; r++)
            for (h = 0; h < BLADE_TILE_NV; h++) {
                memcpy(P[r] + h * BLADE_TILE_VL, &c[r][h], BLADE_TILE_VBYTES);
                memcpy(&c[r][h], Q[r] + h * BLADE_TILE_VL, BLADE_TILE_VBYTES);
            }
        BLADE_ANTI_KLOOP(blade_tri_kloop_vb, blade_tri_kloop_vb_live, ayp + pc * BLADE_TILE_MR, bxp + pc * BLADE_TILE_NR); /* Q: X(j, s) * Y(i, s) */
        for (r = 0; r < BLADE_TILE_MR; r++)
            for (h = 0; h < BLADE_TILE_NV; h++) memcpy(Q[r] + h * BLADE_TILE_VL, &c[r][h], BLADE_TILE_VBYTES);
    }
    for (r = 0; r < mr; r++)
        blade_anti_store_row(crow[r], i0 + r, j0, nr, BLADE_TILE_NR, P[r], Q[r], sk, sc);
#undef BLADE_ANTI_KLOOP
}

/* PAIRED 4 x 4 (the measured alternative, BLADE_ANTISYM_TILE=4x4): P and Q
 * in ONE pass -- 4 + 4 vector accumulators, the two 4-wide B vectors X(j) and
 * Y(j), 8 broadcasts per s (10 loads per 8 FMAs) and no spill. Same chains,
 * same factor order, same single subtraction. Panels 4-wide, s-major. Takes
 * the same sample-block cap for the same reason (its panels are halved, so it
 * needs the blocking only past ~2x the sequential tile's n). */
#define BLADE_ANTI4_MR 4
#define BLADE_ANTI4_NR 4

BLADE_TILE_INLINE void blade_anti_tile_4x4(size_t n, const double* axp, const double* ayp,
                                           const double* bxp, const double* byp,
                                           double* const* crow, size_t i0, size_t j0,
                                           size_t mr, size_t nr, int sk, double sc,
                                           size_t kcMax) {
    blade_tile_v4d pc[BLADE_ANTI4_MR], qc[BLADE_ANTI4_MR];
    double P[BLADE_ANTI4_NR], Q[BLADE_ANTI4_NR];
    const size_t kcn = blade_anti_kc(n, kcMax);
    size_t r, s, b;
    for (r = 0; r < BLADE_ANTI4_MR; r++) {
        const blade_tile_v4d z = {0.0, 0.0, 0.0, 0.0};
        pc[r] = z; qc[r] = z;
    }
    /* Blocks only bound the per-block loop; the accumulators never leave the
     * registers between blocks (8 + 2 + 2 live, no spill needed). */
    for (b = 0; b < n; b += kcn) {
        const size_t e = (n - b) < kcn ? b + (n - b) : b + kcn;
        for (s = b; s < e; s++) {
            blade_tile_v4d xj, yj;
            memcpy(&xj, bxp + s * BLADE_ANTI4_NR, 32);
            memcpy(&yj, byp + s * BLADE_ANTI4_NR, 32);
            for (r = 0; r < BLADE_ANTI4_MR; r++) {
                const double xa = axp[s * BLADE_ANTI4_MR + r];
                const double ya = ayp[s * BLADE_ANTI4_MR + r];
                const blade_tile_v4d xv = {xa, xa, xa, xa};
                const blade_tile_v4d yv = {ya, ya, ya, ya};
                pc[r] += xv * yj;                /* P: X(i, s) * Y(j, s) */
                qc[r] += xj * yv;                /* Q: X(j, s) * Y(i, s) */
            }
        }
    }
    for (r = 0; r < mr; r++) {
        memcpy(P, &pc[r], 32);
        memcpy(Q, &qc[r], 32);
        blade_anti_store_row(crow[r], i0 + r, j0, nr, BLADE_ANTI4_NR, P, Q, sk, sc);
    }
}

/* ===========================================================================
 * THE RANK-3 SIMPLEX (review M8): T(i, j, k) = (sum_s X(i,s) X(j,s) X(k,s)),
 * i <= j <= k < p, then the kernel's scale. The serial chain's term is
 * `(X(i,s) * X(j,s)) * X(k,s)` -- C++'s left-to-right product, the emitted
 * `__ps += a[t] * b[t] * c[t]` -- so its FIRST product reads only the two
 * outer levels: the W panel W(r, s) = round(X(i, s) * X(j0 + r, s)) is that
 * product formed ONCE per (i, j) prefix and reused over every k panel. The
 * per-term arithmetic is unchanged (round(a*b), then times c, then add --
 * or, under =fast, round(a*b) then one fma, as the serial loop contracts),
 * so the tile is the gram tile itself over (row = j, column = k): the driver
 * hands blade_tri_tile_full / _edge the W panel as A and an X(k) panel as B,
 * with the row pointers of the (i, j) rows of the packed simplex.
 * ======================================================================== */

/* W panel: dst[s * MR + r] = X(i, s) * X(j_r, s) for r < rows (factor order
 * i first), zero past rows (padding lanes: computed, never stored). xi and
 * xj[r] already point at the block's first sample. */
static inline void blade_sym3_pack_w(const double* xi, const double* const* xj, size_t rows,
                                     size_t kc, double* dst) {
    blade_tile_pack_scaled(xj, rows, BLADE_TILE_MR, kc, xi, dst);
}

#endif /* __GNUC__ || __clang__ */

#endif /* BLADE_TILES_H */
