/* blade_tile_core.h -- the register tile, one text for every element type.
 *
 * Included by blade_tiles.h (which holds the contract, the shape and the parts
 * that do not depend on the type), once per type: `double` last, and in C++
 * `float` before it. The functions are then OVERLOADS on the element pointer.
 * C has no overloads, so the C translation unit gets double only. No include
 * guard, by design. blade_tiles.h defines for each inclusion:
 *   BLADE_TILE_REAL   the element type
 *   BLADE_TILE_VL     lanes per vector, BLADE_TILE_VBYTES / sizeof(REAL)
 *   BLADE_TILE_VEC    the vector's type name
 * MR, NV and the vector's bytes are the same for every type.
 */
typedef BLADE_TILE_REAL BLADE_TILE_VEC __attribute__((vector_size(BLADE_TILE_VBYTES)));

/* An unaligned load that stays in a register. `memcpy(&b[h], p, 64)` into an
 * array element is one too, but g++ 14 sends the 64-byte ones through the
 * stack (a store and a reload per vector and step of the tile's loop). */
BLADE_TILE_INLINE BLADE_TILE_VEC blade_tile_load(const BLADE_TILE_REAL* p) {
    typedef BLADE_TILE_REAL U __attribute__((vector_size(BLADE_TILE_VBYTES), aligned(sizeof(BLADE_TILE_REAL)), may_alias));
    return (BLADE_TILE_VEC)*(const U*)p;
}
BLADE_TILE_INLINE void blade_tile_store(BLADE_TILE_REAL* p, BLADE_TILE_VEC v) {
    typedef BLADE_TILE_REAL U __attribute__((vector_size(BLADE_TILE_VBYTES), aligned(sizeof(BLADE_TILE_REAL)), may_alias));
    *(U*)p = (U)v;
}

#if BLADE_TILE_VL == 16
#define BLADE_TILE_SPLAT(a) {a, a, a, a, a, a, a, a, a, a, a, a, a, a, a, a}
#elif BLADE_TILE_VL == 8
#define BLADE_TILE_SPLAT(a) {a, a, a, a, a, a, a, a}
#else
#define BLADE_TILE_SPLAT(a) {a, a, a, a}
#endif

#if BLADE_TILE_VBYTES == 64   /* masked moves: they move cells, never compute */
#if BLADE_TILE_VL == 16
#define BLADE_TILE_MASK_LOAD(m, p) ((BLADE_TILE_VEC)_mm512_maskz_loadu_ps((__mmask16)(m), p))
#define BLADE_TILE_MASK_STORE(p, m, v) _mm512_mask_storeu_ps(p, (__mmask16)(m), (__m512)(v))
#else
#define BLADE_TILE_MASK_LOAD(m, p) ((BLADE_TILE_VEC)_mm512_maskz_loadu_pd((__mmask8)(m), p))
#define BLADE_TILE_MASK_STORE(p, m, v) _mm512_mask_storeu_pd(p, (__mmask8)(m), (__m512d)(v))
#endif
#endif

BLADE_TILE_INLINE BLADE_TILE_VEC blade_tile_splat(BLADE_TILE_REAL a) {
    const BLADE_TILE_VEC v = BLADE_TILE_SPLAT(a);
    return v;
}

/* Transposing pack: dst[s * W + r] = src[r][s] for r < rows, s < kc (times
 * scale[s], scale first, when there is one); rows rows..W-1 are zero (padding
 * lanes: computed, never stored). `src[r]` already points at the block's first
 * sample (the driver adds pc). Eight (four) rows and samples move at a time. */
static inline void blade_tile_pack_scaled(const BLADE_TILE_REAL* const* src, size_t rows, size_t W,
                                          size_t kc, const BLADE_TILE_REAL* scale, BLADE_TILE_REAL* dst) {
    size_t r = 0, s;
    for (; r + BLADE_TILE_TB <= W; r += BLADE_TILE_TB) {
        const size_t left = r < rows ? rows - r : 0, n = left < BLADE_TILE_TB ? left : BLADE_TILE_TB;
        for (s = 0; s + BLADE_TILE_TB <= kc; s += BLADE_TILE_TB)
            blade_tile_transpose(src + r, n, s, BLADE_TILE_TB, scale, dst + s * W + r, W);
        if (s < kc) blade_tile_transpose(src + r, n, s, kc - s, scale, dst + s * W + r, W);
    }
    for (; r < W; r++)
        for (s = 0; s < kc; s++) dst[s * W + r] = r >= rows ? (BLADE_TILE_REAL)0 : scale ? scale[s] * src[r][s] : src[r][s];
}
static inline void blade_tile_pack_t(const BLADE_TILE_REAL* const* src, size_t rows, size_t W,
                                     size_t kc, BLADE_TILE_REAL* dst) {
    blade_tile_pack_scaled(src, rows, W, kc, NULL, dst);
}

/* The s loop: c[r][h] += A(r, s) * B(s, vector h) for s ascending. ap is the
 * s-major MR-wide A micro-panel, bp the s-major NR-wide B micro-panel. */
BLADE_TILE_INLINE void blade_tri_kloop(size_t kc, const BLADE_TILE_REAL* ap, const BLADE_TILE_REAL* bp,
                                       BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV]) {
    size_t s, r, h;
    for (s = 0; s < kc; s++) {
        BLADE_TILE_VEC b[BLADE_TILE_NV];
        for (h = 0; h < BLADE_TILE_NV; h++) b[h] = blade_tile_load(bp + s * BLADE_TILE_NR + h * BLADE_TILE_VL);
        for (r = 0; r < BLADE_TILE_MR; r++) {
            const BLADE_TILE_REAL a = ap[s * BLADE_TILE_MR + r];
            const BLADE_TILE_VEC av = BLADE_TILE_SPLAT(a);
            for (h = 0; h < BLADE_TILE_NV; h++) c[r][h] += av * b[h];   /* X(i, s) * X(j, s): source factor order */
        }
    }
}

/* ===========================================================================
 * LIVE-ACCUMULATOR EDGE KLOOPS (bench/notes round 2, item D3b). An EDGE tile
 * (ragged rows, ragged columns, or straddling the diagonal) has accumulators
 * c[r][h] -- row r, column vector h (lanes VL h .. VL h + VL - 1) -- with NO
 * real lane: the staircase below the diagonal and the padding past nr. The full kloop above
 * computes them anyway and the store masks them out. A live variant runs only
 * the accumulators with a real lane:
 *     L_h = 0                                      if nr <= VL h
 *         = clamp(j0 + min(nr, VL h + VL) - i0 - S, 0, mr)   otherwise
 * is the number of LEADING rows whose vector h has a real lane (lane (r, q) is
 * real iff r < mr, q < nr, j0 + q >= i0 + r + S, so the rows with a real lane
 * in a vector are a prefix).
 *
 * BITWISE: every live accumulator gets the IDENTICAL operation sequence --
 * the same `c += a * b` vector expression (so -ffp-contract treats it alike),
 * the same operands, s ascending -- and a dead accumulator was never stored,
 * so the stored bits are those of the full kloop. W formation, K-block order,
 * the reload and the store are untouched.
 *
 * THE 32-BYTE SHAPE has one variant per pair: <L0, L1> broadcasts rows below
 * max(L0, L1) and runs c[r][0] for r < L0, c[r][1] for r < L1. THE AVX-512 SHAPE
 * (L0, L1, L2 of 0..8) would need hundreds, so it runs the tile's vectors in
 * groups of equal live rows, rows rounded up to an even count: 8 chains of one
 * vector already fill two FMA ports at latency 4, so a vector alone loses only
 * the shared broadcast.
 *
 * The 32-byte pairs that occur, for 4 lanes: nr > 4 gives 0 <= L0 <= L1 <= 6 (half 1's last lane
 * lies right of half 0's), nr <= 4 gives L1 = 0 with any L0 -- the LEFT-ONLY
 * family (a ragged first column panel of 1..4 lanes on the diagonal, e.g.
 * p = 171, i = 0, j0 = 0, mr = 6, nr = 3: L0 = 3, L1 = 0). Instances are
 * generated by macro with LITERAL bounds (the header stays C for the LLVM
 * core; the r loop unrolls and the guards fold). Any pair outside the table
 * takes the full kloop: never fewer accumulators than are live.
 *
 * NEVER A SINGLE ACCUMULATOR: (1, 0) and (0, 1) run the (1, 1) variant (two
 * chains, one of them dead). Under -ffp-contract=fast g++'s Zen tuning
 * (avoid-fma-chains, `avoid_fma_max_bits` = 256) declines to contract a loop
 * whose body is ONE accumulate chain -- mul + add instead of the fma every
 * other tile step gets -- which would change that lane's bits under =fast
 * (measured: `blade test row-tile` contract=fast, simplex p = 1..3). Two
 * interleaved chains defeat the chain detection exactly as the 12 of the
 * full kloop do, so every live step contracts like the full kloop's.
 * ======================================================================== */
#if BLADE_TILE_VBYTES == 32
#define BLADE_TRI_KLOOP_LIVE(A, B)                                                                             \
BLADE_TILE_INLINE void blade_tri_kloop_live_##A##_##B(size_t kc, const BLADE_TILE_REAL* ap,                    \
                                                      const BLADE_TILE_REAL* bp,                               \
                                                      BLADE_TILE_VEC c[BLADE_TILE_MR][2]) {                    \
    size_t s, r;                                                                                               \
    for (s = 0; s < kc; s++) {                                                                                 \
        BLADE_TILE_VEC b0 = BLADE_TILE_SPLAT(0), b1 = BLADE_TILE_SPLAT(0);                                     \
        if ((A) > 0) memcpy(&b0, bp + s * BLADE_TILE_NR, BLADE_TILE_VBYTES);                                   \
        if ((B) > 0) memcpy(&b1, bp + s * BLADE_TILE_NR + BLADE_TILE_VL, BLADE_TILE_VBYTES);                   \
        for (r = 0; r < (size_t)((A) > (B) ? (A) : (B)); r++) {                                                \
            const BLADE_TILE_REAL a = ap[s * BLADE_TILE_MR + r];                                               \
            const BLADE_TILE_VEC av = BLADE_TILE_SPLAT(a);                                                     \
            if (r < (size_t)(A)) c[r][0] += av * b0;   /* source factor order */                               \
            if (r < (size_t)(B)) c[r][1] += av * b1;                                                           \
        }                                                                                                      \
    }                                                                                                          \
}

/* nr > 4: 0 <= L0 <= L1 <= 6 ((0,0) runs nothing; (6,6) is the full kloop;
 * (0,1) runs (1,1): never a single chain, see above) */
BLADE_TRI_KLOOP_LIVE(0, 2) BLADE_TRI_KLOOP_LIVE(0, 3)
BLADE_TRI_KLOOP_LIVE(0, 4) BLADE_TRI_KLOOP_LIVE(0, 5) BLADE_TRI_KLOOP_LIVE(0, 6)
BLADE_TRI_KLOOP_LIVE(1, 1) BLADE_TRI_KLOOP_LIVE(1, 2) BLADE_TRI_KLOOP_LIVE(1, 3)
BLADE_TRI_KLOOP_LIVE(1, 4) BLADE_TRI_KLOOP_LIVE(1, 5) BLADE_TRI_KLOOP_LIVE(1, 6)
BLADE_TRI_KLOOP_LIVE(2, 2) BLADE_TRI_KLOOP_LIVE(2, 3) BLADE_TRI_KLOOP_LIVE(2, 4)
BLADE_TRI_KLOOP_LIVE(2, 5) BLADE_TRI_KLOOP_LIVE(2, 6)
BLADE_TRI_KLOOP_LIVE(3, 3) BLADE_TRI_KLOOP_LIVE(3, 4) BLADE_TRI_KLOOP_LIVE(3, 5)
BLADE_TRI_KLOOP_LIVE(3, 6)
BLADE_TRI_KLOOP_LIVE(4, 4) BLADE_TRI_KLOOP_LIVE(4, 5) BLADE_TRI_KLOOP_LIVE(4, 6)
BLADE_TRI_KLOOP_LIVE(5, 5) BLADE_TRI_KLOOP_LIVE(5, 6)
/* nr <= 4: the left-only family, L1 = 0 ((1,0) runs (1,1), as above) */
BLADE_TRI_KLOOP_LIVE(2, 0) BLADE_TRI_KLOOP_LIVE(3, 0)
BLADE_TRI_KLOOP_LIVE(4, 0) BLADE_TRI_KLOOP_LIVE(5, 0) BLADE_TRI_KLOOP_LIVE(6, 0)

/* Dispatch: the live variant for (L0, L1); the full kloop for (6, 6) and for
 * any pair outside the table. */
BLADE_TILE_INLINE void blade_tri_kloop_live(size_t kc, const BLADE_TILE_REAL* ap, const BLADE_TILE_REAL* bp,
                                            BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV],
                                            const size_t L[BLADE_TILE_NV]) {
    const size_t L0 = L[0], L1 = L[1];
#define BLADE_TRI_LIVE_CASE(A, B) case (A) * 8 + (B): blade_tri_kloop_live_##A##_##B(kc, ap, bp, c); return;
    switch (L0 * 8 + L1) {
    case 0: return;                                   /* no real lane: nothing to run */
    case 0 * 8 + 1: case 1 * 8 + 0:                   /* one live chain: run two (see above) */
        blade_tri_kloop_live_1_1(kc, ap, bp, c); return;
    BLADE_TRI_LIVE_CASE(0, 2) BLADE_TRI_LIVE_CASE(0, 3)
    BLADE_TRI_LIVE_CASE(0, 4) BLADE_TRI_LIVE_CASE(0, 5) BLADE_TRI_LIVE_CASE(0, 6)
    BLADE_TRI_LIVE_CASE(1, 1) BLADE_TRI_LIVE_CASE(1, 2) BLADE_TRI_LIVE_CASE(1, 3)
    BLADE_TRI_LIVE_CASE(1, 4) BLADE_TRI_LIVE_CASE(1, 5) BLADE_TRI_LIVE_CASE(1, 6)
    BLADE_TRI_LIVE_CASE(2, 2) BLADE_TRI_LIVE_CASE(2, 3) BLADE_TRI_LIVE_CASE(2, 4)
    BLADE_TRI_LIVE_CASE(2, 5) BLADE_TRI_LIVE_CASE(2, 6)
    BLADE_TRI_LIVE_CASE(3, 3) BLADE_TRI_LIVE_CASE(3, 4) BLADE_TRI_LIVE_CASE(3, 5)
    BLADE_TRI_LIVE_CASE(3, 6)
    BLADE_TRI_LIVE_CASE(4, 4) BLADE_TRI_LIVE_CASE(4, 5) BLADE_TRI_LIVE_CASE(4, 6)
    BLADE_TRI_LIVE_CASE(5, 5) BLADE_TRI_LIVE_CASE(5, 6)
    BLADE_TRI_LIVE_CASE(2, 0) BLADE_TRI_LIVE_CASE(3, 0)
    BLADE_TRI_LIVE_CASE(4, 0) BLADE_TRI_LIVE_CASE(5, 0) BLADE_TRI_LIVE_CASE(6, 0)
    default: blade_tri_kloop(kc, ap, bp, c); return;
    }
#undef BLADE_TRI_LIVE_CASE
}
#else  /* AVX-512 */
/* R rows x H vectors of the tile from vector h0: accumulators in, chains, out.
 * PROD is the step's product in its source factor order. */
#define BLADE_TRI_KLOOP_BLOCK(NAME, PROD, R, H)                                                                \
static inline BLADE_TILE_WIDE void blade_tri_block_##NAME##_##R##_##H(size_t kc, const BLADE_TILE_REAL* ap,    \
        const BLADE_TILE_REAL* bp, BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV], size_t h0) {                \
    BLADE_TILE_VEC t[R][H];                                                                                    \
    size_t s, r, h;                                                                                            \
    for (r = 0; r < (R); r++) for (h = 0; h < (H); h++) t[r][h] = c[r][h0 + h];                                \
    bp += h0 * BLADE_TILE_VL;                                                                                  \
    for (s = 0; s < kc; s++) {                                                                                 \
        BLADE_TILE_VEC b[H];                                                                                   \
        for (h = 0; h < (H); h++) b[h] = blade_tile_load(bp + s * BLADE_TILE_NR + h * BLADE_TILE_VL); \
        for (r = 0; r < (R); r++) {                                                                            \
            const BLADE_TILE_REAL a = ap[s * BLADE_TILE_MR + r];                                               \
            const BLADE_TILE_VEC av = BLADE_TILE_SPLAT(a);                                                     \
            for (h = 0; h < (H); h++) t[r][h] += PROD;                                                         \
        }                                                                                                      \
    }                                                                                                          \
    for (r = 0; r < (R); r++) for (h = 0; h < (H); h++) c[r][h0 + h] = t[r][h];                                \
}
#define BLADE_TRI_BLOCK_CASE(NAME, R, H) case (R) * 4 + (H): blade_tri_block_##NAME##_##R##_##H(kc, ap, bp, c, h0); break;
#define BLADE_TRI_KLOOP_LIVE_FN(FN, NAME, PROD)                                                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 2, 1) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 4, 1)                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 6, 1) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 8, 1)                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 2, 2) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 4, 2)                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 6, 2) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 8, 2)                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 2, 3) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 4, 3)                                \
BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 6, 3) BLADE_TRI_KLOOP_BLOCK(NAME, PROD, 8, 3)                                \
BLADE_TILE_INLINE void FN(size_t kc, const BLADE_TILE_REAL* ap, const BLADE_TILE_REAL* bp,                     \
                          BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV],                                      \
                          const size_t L[BLADE_TILE_NV]) {                                                     \
    size_t h0 = 0;                                                                                             \
    while (h0 < BLADE_TILE_NV) {                                                                               \
        const size_t rows = (L[h0] + 1) / 2 * 2;   /* even: never a single chain */                            \
        size_t h1 = h0 + 1;                                                                                    \
        while (h1 < BLADE_TILE_NV && (L[h1] + 1) / 2 * 2 == rows) h1++;                                        \
        switch (rows * 4 + (h1 - h0)) {                                                                        \
        BLADE_TRI_BLOCK_CASE(NAME, 2, 1) BLADE_TRI_BLOCK_CASE(NAME, 4, 1)                                      \
        BLADE_TRI_BLOCK_CASE(NAME, 6, 1) BLADE_TRI_BLOCK_CASE(NAME, 8, 1)                                      \
        BLADE_TRI_BLOCK_CASE(NAME, 2, 2) BLADE_TRI_BLOCK_CASE(NAME, 4, 2)                                      \
        BLADE_TRI_BLOCK_CASE(NAME, 6, 2) BLADE_TRI_BLOCK_CASE(NAME, 8, 2)                                      \
        BLADE_TRI_BLOCK_CASE(NAME, 2, 3) BLADE_TRI_BLOCK_CASE(NAME, 4, 3)                                      \
        BLADE_TRI_BLOCK_CASE(NAME, 6, 3) BLADE_TRI_BLOCK_CASE(NAME, 8, 3)                                      \
        default: break;                            /* no real lane: nothing to run */                          \
        }                                                                                                      \
        h0 = h1;                                                                                               \
    }                                                                                                          \
}
BLADE_TRI_KLOOP_LIVE_FN(blade_tri_kloop_live, ab, av * b[h])
BLADE_TRI_KLOOP_LIVE_FN(blade_tri_kloop_vb_live, ba, b[h] * av)    /* the antisym Q pass */
#undef BLADE_TRI_KLOOP_LIVE_FN
#undef BLADE_TRI_BLOCK_CASE
#undef BLADE_TRI_KLOOP_BLOCK
#endif

/* ===========================================================================
 * The kernel's SCALAR TAIL, applied to a FINISHED cell: the source's own
 * `<sum> / d` or `<sum> * s`, once, never folded into an operand, never a
 * reciprocal. A vector divide/multiply by a broadcast is correctly rounded per
 * lane, i.e. the scalar operation lane by lane. Kind is explicit -- a real
 * division by zero must still divide.
 *
 * FUSED INTO THE STORE: a driver passes the tail to the tile of the LAST K
 * block only (every earlier block passes NONE and stores the exact unscaled
 * partial), so the finished sum is scaled in the register it was formed in
 * and written once -- the same single operation on the same value as a
 * separate pass over the pool, minus that pass (one load + one store per
 * cell; at the comoment3 bench shape ~7% of the kernel).
 * ======================================================================== */
BLADE_TILE_INLINE BLADE_TILE_REAL blade_tile_scale1(BLADE_TILE_REAL v, int sk, BLADE_TILE_REAL sc) {
    return sk == BLADE_TILE_SCALE_DIV ? v / sc : sk == BLADE_TILE_SCALE_MUL ? v * sc : v;
}

BLADE_TILE_INLINE BLADE_TILE_VEC blade_tile_scalev(BLADE_TILE_VEC v, int sk, BLADE_TILE_REAL sc) {
    const BLADE_TILE_VEC s = BLADE_TILE_SPLAT(sc);
    return sk == BLADE_TILE_SCALE_DIV ? v / s : sk == BLADE_TILE_SCALE_MUL ? v * s : v;
}

/* INTERIOR tile: all MR x NR lanes real (mr = MR, nr = NR and the tile lies on
 * or above the diagonal band, j0 >= i0 + MR - 1 + S). crow[r] points at cell
 * (i0 + r, i0 + r + S); d = j0 - i0 - S, so cell (i0 + r, j0 + q) is
 * crow[r][d - r + q] with d - r >= 0 for every row. Direct vector reload and
 * store, no masks anywhere. sk/sc: the scalar tail, NONE except on the last
 * K block. */
BLADE_TILE_INLINE void blade_tri_tile_full(size_t kc, const BLADE_TILE_REAL* ap, const BLADE_TILE_REAL* bp,
                                           BLADE_TILE_REAL* const* crow, size_t d, int first,
                                           int sk, BLADE_TILE_REAL sc) {
    BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV];
    size_t r, h;
    if (first) {
        const BLADE_TILE_VEC z = BLADE_TILE_SPLAT(0.0);
        for (r = 0; r < BLADE_TILE_MR; r++) for (h = 0; h < BLADE_TILE_NV; h++) c[r][h] = z;
    } else {
        for (r = 0; r < BLADE_TILE_MR; r++) {
            const BLADE_TILE_REAL* src = crow[r] + (d - r);
            for (h = 0; h < BLADE_TILE_NV; h++) c[r][h] = blade_tile_load(src + h * BLADE_TILE_VL);
        }
    }
    blade_tri_kloop(kc, ap, bp, c);
    if (sk != BLADE_TILE_SCALE_NONE)
        for (r = 0; r < BLADE_TILE_MR; r++) for (h = 0; h < BLADE_TILE_NV; h++) c[r][h] = blade_tile_scalev(c[r][h], sk, sc);
    for (r = 0; r < BLADE_TILE_MR; r++) {
        BLADE_TILE_REAL* dst = crow[r] + (d - r);
        for (h = 0; h < BLADE_TILE_NV; h++) blade_tile_store(dst + h * BLADE_TILE_VL, c[r][h]);
    }
}

/* EDGE tile: a ragged last row panel (mr < MR), a ragged last column panel
 * (nr < NR), or a tile straddling the diagonal. Lane (r, q) is cell
 * (i0 + r, j0 + q), REAL iff r < mr, q < nr and j0 + q >= i0 + r + S. A row whose
 * lanes are all real (nr = NR and j0 >= i0 + r + S) takes direct vector
 * reload/store; any other row is masked lane by lane (by AVX-512 masks in the
 * AVX-512 shape). No lane but a real one is read or stored; crow[r] is never
 * read for r >= mr. sk/sc: the scalar tail, NONE except on the last K block.
 * edge: 0 = the full kloop (every accumulator, the dead ones masked at the
 * store), 1 = only the live accumulators, by this tile's L_h (BLADE_TILE_TUNE
 * tri_edge; the same stored bits). */
BLADE_TILE_INLINE void blade_tri_tile_edge(size_t kc, const BLADE_TILE_REAL* ap, const BLADE_TILE_REAL* bp,
                                           BLADE_TILE_REAL* const* crow, size_t i0, size_t j0,
                                           size_t mr, size_t nr, size_t S, int first,
                                           int sk, BLADE_TILE_REAL sc, int edge) {
    BLADE_TILE_VEC c[BLADE_TILE_MR][BLADE_TILE_NV];
    size_t r, h;
#if BLADE_TILE_VBYTES == 64
    /* The real lanes of row i are one run, from q0 = max(0, i + S - j0) to nr.
     * A masked-out lane is not accessed, but its address must not be formed
     * from a pointer outside the row, hence the integer arithmetic. */
#define BLADE_TILE_LANE_ADDR(i, h) ((void*)((uintptr_t)crow[(i) - i0] + sizeof(BLADE_TILE_REAL) * (j0 + BLADE_TILE_VL * (h) - (i) - S)))
    for (r = 0; r < BLADE_TILE_MR; r++)
        for (h = 0; h < BLADE_TILE_NV; h++) {
            const size_t i = i0 + r, q0 = i + S > j0 ? i + S - j0 : 0;
            const unsigned m = (!first && r < mr) ? blade_tile_lanes(q0, nr, h, BLADE_TILE_VL) : 0;
            const BLADE_TILE_VEC z = BLADE_TILE_SPLAT(0.0);
            c[r][h] = m ? BLADE_TILE_MASK_LOAD(m, BLADE_TILE_LANE_ADDR(i, h)) : z;
        }
#else
    size_t q;
    for (r = 0; r < BLADE_TILE_MR; r++) {
        BLADE_TILE_REAL t[BLADE_TILE_NR] = {0.0};
        if (!first && r < mr) {
            const size_t i = i0 + r;
            if (nr == BLADE_TILE_NR && j0 >= i + S) {
                memcpy(t, crow[r] + (j0 - i - S), sizeof t);
            } else {
                for (q = 0; q < nr; q++)
                    if (j0 + q >= i + S) t[q] = crow[r][j0 + q - i - S];
            }
        }
        for (h = 0; h < BLADE_TILE_NV; h++) memcpy(&c[r][h], t + h * BLADE_TILE_VL, BLADE_TILE_VBYTES);
    }
#endif
    if (edge != 0) {
        size_t L[BLADE_TILE_NV];
        for (h = 0; h < BLADE_TILE_NV; h++) L[h] = blade_tri_live_rows(i0, j0, mr, nr, S, h, BLADE_TILE_VL);
        blade_tri_kloop_live(kc, ap, bp, c, L);
    } else
        blade_tri_kloop(kc, ap, bp, c);
#if BLADE_TILE_VBYTES == 64
    for (r = 0; r < mr; r++)
        for (h = 0; h < BLADE_TILE_NV; h++) {
            const size_t i = i0 + r, q0 = i + S > j0 ? i + S - j0 : 0;
            const unsigned m = blade_tile_lanes(q0, nr, h, BLADE_TILE_VL);
            if (m) BLADE_TILE_MASK_STORE(BLADE_TILE_LANE_ADDR(i, h), m, blade_tile_scalev(c[r][h], sk, sc));
        }
#undef BLADE_TILE_LANE_ADDR
#else
    for (r = 0; r < mr; r++) {
        const size_t i = i0 + r;
        BLADE_TILE_REAL t[BLADE_TILE_NR];
        if (nr == BLADE_TILE_NR && j0 >= i + S) {
            BLADE_TILE_REAL* dst = crow[r] + (j0 - i - S);
            for (h = 0; h < BLADE_TILE_NV; h++) {
                const BLADE_TILE_VEC v = blade_tile_scalev(c[r][h], sk, sc);
                memcpy(dst + h * BLADE_TILE_VL, &v, BLADE_TILE_VBYTES);
            }
        } else {
            for (h = 0; h < BLADE_TILE_NV; h++) memcpy(t + h * BLADE_TILE_VL, &c[r][h], BLADE_TILE_VBYTES);
            for (q = 0; q < nr; q++)
                if (j0 + q >= i + S) crow[r][j0 + q - i - S] = blade_tile_scale1(t[q], sk, sc);
        }
    }
#endif
}
