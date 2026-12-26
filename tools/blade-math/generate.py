#!/usr/bin/env python3
"""The constants of Blade's own exp, log, sin, cos and pow (src/cpp/blade_math.h, src/BladeMath.fs).

    python3 tools/blade-math/generate.py [--check | --fresh]

Writes src/cpp/blade_math_constants.h and src/BladeMathConstants.fs, the same bit patterns in both; --check compares
instead, --fresh searches the logarithm's table anew (minutes). Needs mpmath and numpy. Every number is computed here, from the functions themselves: the polynomials by a Remez exchange
(remez.py), the tables by rounding. Nothing is taken from another library."""
import os, struct, sys
import mpmath as mp
import remez

mp.mp.dps = 60
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
OUT = []          # (name, comment, [doubles or ints])


def bits(x): return struct.unpack("<Q", struct.pack("<d", x))[0] if isinstance(x, float) else x
def put(name, comment, xs): OUT.append((name, comment, [bits(x) for x in (xs if isinstance(xs, list) else [xs])]))
def chop(x, n):
    """x rounded to n significant bits."""
    m, e = mp.frexp(x); return float(mp.ldexp(mp.nint(mp.ldexp(m, n)), int(e) - n))


def exp_constants():
    N = 8
    step = mp.log(2) / N
    hi = chop(step, 39)                     # k * hi is exact for |k| < 2^14
    put("EXP_INVSTEP", "8 / ln 2", float(1 / step))
    put("EXP_STEPHI", "ln 2 / 8, 39 bits", hi)
    put("EXP_STEPLO", "ln 2 / 8 less those", float(step - mp.mpf(hi)))
    h = step / 2 * mp.mpf("1.0001")
    f = lambda r: (mp.exp(r) - 1 - r) / r ** 2
    c, e = remez.fit(f, lambda r: r * r, -h, h, 6)
    put("EXP_C", f"exp(r) = 1 + r + r^2 P(r), |r| <= ln2/16; error 2^{mp.nstr(mp.log(e, 2), 4)}", c)
    T = [float(mp.mpf(2) ** (mp.mpf(i) / N)) for i in range(N)]
    lo = [float(mp.mpf(2) ** (mp.mpf(i) / N) / mp.mpf(T[i]) - 1) for i in range(N)]
    put("EXP_T", "2^(i/8) rounded, as bits, less i/8 of an exponent", [bits(t) - (i << 49) for i, t in enumerate(T)])
    put("EXP_TLO", "2^(i/8) over the rounded one, less 1", lo)
    put("EXP_TT", "the two columns side by side", [x for i, t in enumerate(T) for x in (bits(t) - (i << 49), bits(lo[i]))])


def log_constants():
    """log(z 2^k) = k ln 2 + log c + log1p(r), r = z / c - 1. The octave is [0.6875, 1.375) in 64 parts of equal width in
    the mantissa. 1/c is any double near the middle's inverse for which log c lies within 2^-67 of a multiple of 2^-42, so
    that one number holds log c. Beside z = 1, c is 1."""
    ln2 = mp.log(2); grid = 42
    hi = float(mp.ldexp(mp.nint(mp.ldexp(ln2, grid)), -grid))
    put("LOG_LN2HI", "ln 2, a multiple of 2^-42", hi)
    put("LOG_LN2LO", "ln 2 less that", float(ln2 - mp.mpf(hi)))
    inv, val, worst = [], [], mp.mpf(0)
    old = [] if "--fresh" in sys.argv else former("log_invc")
    off = 0x3fe6000000000000
    unb = lambda b: mp.mpf(struct.unpack("<d", struct.pack("<Q", b))[0])
    lo_r = hi_r = mp.mpf(0)
    for i in range(64):
        a, b = unb(off + (i << 46)), unb(off + ((i + 1) << 46))
        if a <= 1 <= b: c, v = 1.0, 0.0
        else:
            c, v, e = nice_inverse(2 / (a + b), grid, old[i] if old else None)
            worst = max(worst, e)
        inv.append(c); val.append(v)
        for z in (a, b): lo_r = min(lo_r, z * c - 1); hi_r = max(hi_r, z * c - 1)
    f = lambda r: (mp.log1p(r) - r) / r ** 2
    p, e = remez.fit(f, lambda r: r, lo_r, hi_r, 7)
    put("LOG_C", f"log1p(r) = r + r^2 P(r), {mp.nstr(lo_r, 4)} <= r <= {mp.nstr(hi_r, 4)}; relative error 2^{mp.nstr(mp.log(e, 2), 4)}", p)
    put("LOG_INVC", "1/c", inv)
    put("LOG_LOGC", f"log c, off by 2^{mp.nstr(mp.log(worst, 2), 4)} at most", val)
    put("LOG_TT", "the two columns side by side", [x for i in range(64) for x in (bits(inv[i]), bits(val[i]))])


def former(name):
    """A table of the present constants file, so that the search for it is not repeated (its entries are checked)."""
    try: text = open(os.path.join(ROOT, "src/cpp/blade_math_constants.h")).read().split(f"blade_bmk_{name}[")[1].split("};")[0]
    except (OSError, IndexError): return []
    return [struct.unpack("<d", struct.pack("<Q", int(w.strip()[:18], 16)))[0] for w in text.split("{")[1].split(",") if w.strip()]


def nice_inverse(x, grid, known):
    """A double c near x whose -log c is within 2^-67 of a multiple v of 2^-grid; (c, v, distance)."""
    def near(c):
        y = -mp.log(mp.mpf(c)); v = mp.ldexp(mp.nint(mp.ldexp(y, grid)), -grid)
        return (c, float(v), abs(y - v)) if abs(y - v) < mp.mpf(2) ** -67 and abs(c - x) < x / 10 ** 7 else None
    if known is not None and near(known): return near(known)
    import numpy as np
    c0 = float(x); ulp = mp.mpf(2) ** (mp.frexp(mp.mpf(c0))[1] - 53)
    n = 1 << 22; j = np.arange(n, dtype=np.uint64)
    # -log(c0 + j ulp) in units of 2^-grid, modulo 1, as 64-bit fractions: the value, the slope, half the curvature
    fix = lambda y: int(mp.nint(mp.ldexp(y, grid + 64))) % (1 << 64)
    a, b, q = fix(-mp.log(mp.mpf(c0))), fix(-ulp / c0), mp.ldexp((ulp / c0) ** 2 / 2, grid + 64)
    base = 0
    while True:
        jj = j + np.uint64(base)
        fr = (np.uint64(a) + jj * np.uint64(b) + (jj.astype(np.float64) ** 2 * float(q)).astype(np.uint64)).astype(np.int64)
        for k in np.flatnonzero(np.abs(fr.astype(np.float64)) < 2.0 ** (64 - 25)):
            got = near(float(mp.mpf(c0) + (base + int(k)) * ulp))
            if got: return got
        base += n


def pow_constants():
    """The logarithm of pow in two doubles. 1/c has few bits, so that z/c - 1 is exact for every z of the interval."""
    grid = 42; off = 0x3fe6000000000000
    unb = lambda b: mp.mpf(struct.unpack("<d", struct.pack("<Q", b))[0])
    inv, hi, lo, big = [], [], [], mp.mpf(0)
    for i in range(64):
        a, b = unb(off + (i << 46)), unb(off + ((i + 1) << 46))
        # z is a multiple of 2^-53 below 1 and of 2^-52 above: 1/c a multiple of 2^-6 or 2^-7 and |r| < 2^-6 make r exact
        q = 6 if b <= 1 else 7
        c = mp.mpf(1) if a <= 1 <= b else mp.ldexp(mp.nint(mp.ldexp(2 / (a + b), q)), -q)
        y = -mp.log(c); h = mp.ldexp(mp.nint(mp.ldexp(y, grid)), -grid)
        inv.append(float(c)); hi.append(float(h)); lo.append(float(y - h))
        big = max(big, abs(a * c - 1), abs(b * c - 1))
    assert big <= mp.mpf(2) ** -6
    f = lambda r: (mp.log1p(r) - r + r * r / 2) / r ** 3
    p, e = remez.fit(f, lambda r: r * r, -big, big, 8)
    put("POW_C", f"log1p(r) = r - r^2/2 + r^3 P(r), |r| <= {mp.nstr(big, 4)}; relative error 2^{mp.nstr(mp.log(e, 2), 4)}", p)
    put("POW_INVC", "1/c, seven bits", inv)
    put("POW_LOGC", "log c, a multiple of 2^-42", hi)
    put("POW_LOGCLO", "log c less that", lo)
    put("POW_TT", "1/c, log c and its rest side by side, and a filler", [x for i in range(64) for x in (bits(inv[i]), bits(hi[i]), bits(lo[i]), 0)])


def sin_constants():
    h = mp.pi / 2
    p1 = chop(h, 51); p2 = chop(h - mp.mpf(p1), 33); p3 = float(h - mp.mpf(p1) - mp.mpf(p2))
    put("SIN_INVPIO2", "2 / pi", float(1 / h))
    put("SIN_PIO2_1", "pi / 2, 51 bits: x - n * this is exact for |x| <= 2^20", p1)
    put("SIN_PIO2_2", "the next 33 bits: n * this is exact", p2)
    put("SIN_PIO2_3", "the rest", p3)
    put("SIN_PIO2_H", "pi / 2 rounded", float(h))
    put("SIN_PIO2_L", "pi / 2 less that", float(h - mp.mpf(float(h))))
    top = (h / 2 * mp.mpf("1.0001")) ** 2
    small = mp.mpf(10) ** -12
    fs = lambda z: (mp.sin(mp.sqrt(z)) / mp.sqrt(z) - 1) / z if z > small else -mp.mpf(1) / 6 + z / 120
    s, e = remez.fit(fs, lambda z: z, 0, top, 6)
    put("SIN_S", f"sin(r) = r + r z P(z), z = r^2, |r| <= pi/4; relative error 2^{mp.nstr(mp.log(e, 2), 4)}", s)
    fc = lambda z: (mp.cos(mp.sqrt(z)) - 1 + z / 2) / z ** 2 if z > small else mp.mpf(1) / 24 - z / 720
    c, e = remez.fit(fc, lambda z: z * z, 0, top, 6)
    put("SIN_C", f"cos(r) = 1 - z/2 + z^2 P(z); error 2^{mp.nstr(mp.log(e, 2), 4)}", c)
    with mp.workdps(500): w = int(mp.floor(mp.ldexp(2 / mp.pi, 64 * 21)))
    put("SIN_2OPI", "64 zeros, then the binary digits of 2 / pi", [0] + [(w >> (64 * (20 - i))) & ((1 << 64) - 1) for i in range(21)])


def write():
    h = ["// Written by tools/blade-math/generate.py; do not edit. The constants of blade_math.h, as the bits of doubles.",
         "#pragma once", "#include <stdint.h>"]
    f = ["/// Written by tools/blade-math/generate.py; do not edit. The constants of BladeMath.fs, as the bits of doubles",
         "/// (src/cpp/blade_math_constants.h holds the same).", "module internal Blade.BladeMathConstants", ""]
    for name, comment, xs in OUT:
        hx = [f"0x{x:016x}" for x in xs]
        rows = [hx[i:i + 5] for i in range(0, len(hx), 5)]
        h.append(f"// {comment}")
        f.append(f"/// {comment}")
        if len(xs) == 1:
            h.append(f"#define BMK_{name} {hx[0]}ull"); f.append(f"let [<Literal>] {name} = {hx[0]}UL")
        else:
            h.append(f"static const __attribute__((aligned(64), unused)) uint64_t blade_bmk_{name.lower()}[{len(xs)}] = {{")
            h += ["  " + ", ".join(x + "ull" for x in r) + "," for r in rows]; h.append("};")
            if len(xs) <= 14: h += [f"#define BMK_{name}{i} {x}ull" for i, x in enumerate(hx)]
            f.append(f"let {name} : uint64[] =\n    [| " + "\n       ".join("; ".join(x + "UL" for x in r) for r in rows) + " |]")
    return "\n".join(h) + "\n", "\n".join(f) + "\n"


exp_constants(); log_constants(); sin_constants(); pow_constants()
rc = 0
for path, text in zip(("src/cpp/blade_math_constants.h", "src/BladeMathConstants.fs"), write()):
    p = os.path.join(ROOT, path)
    if "--check" in sys.argv:
        same = os.path.exists(p) and open(p).read() == text
        print(path, "is current" if same else "DIFFERS"); rc |= not same
    else: open(p, "w", newline="\n").write(text)
sys.exit(rc)
