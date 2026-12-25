#!/usr/bin/env python3
"""Time the Blade pi programs against the C programs of github.com/robert-e-roy/myPi.

    python bench.py --mypi <path to a myPi checkout> [--work <scratch dir>] [-r 5]

Mirrors that repository's bench/bench.py: wall time of the whole process, run
in an empty directory, one at a time, median of -r runs (interleaved here, so a
slow moment hits every program alike). Every output is checked against digits
computed independently (Machin's formula on Python integers).

The C sources are compiled unmodified with gcc; on Windows a force-included
header (win_shim.h) supplies the three POSIX calls they use outside the loop.
"""

import argparse
import os
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
BLADE = os.path.join(ROOT, "bin", "Release", "net10.0", "Blade.exe" if os.name == "nt" else "Blade")
EXE = ".exe" if os.name == "nt" else ""


def machin_pi(n):
    """'3.' + n-1 decimals, the myPi output format."""
    sys.set_int_max_str_digits(0)

    def atan_inv(x, unity):
        total = term = unity // x
        x2, k, sign = x * x, 3, -1
        while term:
            term //= x2
            total += sign * (term // k)
            sign, k = -sign, k + 2
        return total

    unity = 10 ** (n + 30)
    s = str(4 * (4 * atan_inv(5, unity) - atan_inv(239, unity)))[:n]
    return s[0] + "." + s[1:]


def sh(cmd, cwd=None):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed ({p.returncode}):\n{p.stdout}\n{p.stderr}")
    return p.stdout + p.stderr


def build_c(mypi, work, name, src, opt):
    exe = os.path.join(work, name + EXE)
    cmd = ["gcc", *opt, "-o", exe, os.path.join(mypi, src)]
    if os.name == "nt":
        cmd[1:1] = ["-include", os.path.join(HERE, "win_shim.h")]
    else:
        cmd.append("-pthread")
    sh(cmd)
    return exe


def build_blade(work, source, binding):
    """The executable `blade run` builds. It prints `binding` only (the selection is fixed when it is built)."""
    name = os.path.splitext(os.path.basename(source))[0]
    out = sh([BLADE, "run", source, "--verbose", "--print", binding])
    kept = re.search(r"\[Build\] kept (.*)", out)
    if not kept:
        sys.exit(f"blade run {source}: no kept build directory in\n{out}")
    build = kept.group(1).strip()
    stock = os.path.join(work, name + EXE)
    shutil.copy(os.path.join(build, name + EXE), stock)
    return stock


def blade_digits(stdout, binding, width, n):
    m = re.search(rf"^{binding} = \[(.*)\]\s*$", stdout, re.M)
    if not m:
        return None
    cells = m.group(1).split(", ")
    s = cells[0] + "".join(c.zfill(width) for c in cells[1:])
    return s[0] + "." + s[1:n]


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--mypi", required=True, help="a checkout of github.com/robert-e-roy/myPi")
    ap.add_argument("--work", default=None, help="scratch directory for the executables")
    ap.add_argument("-r", "--repeats", type=int, default=5)
    ap.add_argument("--threads", type=int, nargs="*", default=[1, 4, 8, 16])
    args = ap.parse_args()
    work = args.work or tempfile.mkdtemp(prefix="mypi-bench-")
    os.makedirs(work, exist_ok=True)

    c_plain = build_c(args.mypi, work, "c_pi", "c/pi.c", ["-O2"])
    c_plain_native = build_c(args.mypi, work, "c_pi_native", "c/pi.c", ["-O3", "-march=native"])
    c_mt = build_c(args.mypi, work, "c_mt_pi", "c-mt/pi.c", ["-O2"])
    serial = build_blade(work, os.path.join(HERE, "pi_serial.blade"), "digits")
    wave = build_blade(work, os.path.join(HERE, "pi_wave.blade"), "digits")
    wave9 = build_blade(work, os.path.join(HERE, "pi_wave9.blade"), "groups")
    product = build_blade(work, os.path.join(HERE, "pi_product.blade"), "digits")
    product9 = build_blade(work, os.path.join(HERE, "pi_product9.blade"), "groups")
    tiles = build_blade(work, os.path.join(HERE, "pi_tiles.blade"), "groups")
    bands9 = build_blade(work, os.path.join(HERE, "pi_bands9.blade"), "groups")

    def c_out(n):
        return lambda out: out.strip()

    def b_out(binding, width, n):
        return lambda out: blade_digits(out, binding, width, n)

    # (label, command, extra environment, how to read the digits)
    plain = [
        ("C, gcc -O2 (c/pi.c)", [c_plain, "10000"], {}, c_out(10000)),
        ("C, gcc -O3 -march=native", [c_plain_native, "10000"], {}, c_out(10000)),
        ("Blade pi_serial", [serial], {}, b_out("digits", 1, 10000)),
        ("Blade pi_wave", [wave], {}, b_out("digits", 1, 10000)),
        ("Blade pi_product", [product], {}, b_out("digits", 1, 10000)),
    ]
    grouped = [(f"C (mt), {t} thread{'s' if t > 1 else ''} (c-mt/pi.c)", [c_mt, "100000", "-t", str(t)], {}, c_out(100000))
               for t in args.threads]
    grouped.append(("Blade pi_wave9, 1 thread", [wave9], {}, b_out("groups", 9, 100000)))
    grouped.append(("Blade pi_product9, 1 thread", [product9], {}, b_out("groups", 9, 100000)))
    grouped += [(f"Blade pi_tiles, {t} thread{'s' if t > 1 else ''}", [tiles], {"OMP_NUM_THREADS": str(t)}, b_out("groups", 9, 100000))
                for t in args.threads]
    grouped += [(f"Blade pi_bands9, {t} thread{'s' if t > 1 else ''}", [bands9], {"OMP_NUM_THREADS": str(t)}, b_out("groups", 9, 100000))
                for t in args.threads]

    for title, n, rows in (("10,000 digits, one digit a pass", 10000, plain),
                           ("100,000 digits, nine digits a pass", 100000, grouped)):
        ref = machin_pi(n)
        times = {label: [] for label, *_ in rows}
        for _ in range(args.repeats):
            for label, cmd, env, read in rows:
                with tempfile.TemporaryDirectory() as tmp:
                    t0 = time.perf_counter()
                    p = subprocess.run(cmd, cwd=tmp, env={**os.environ, **env},
                                       stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
                    dt = time.perf_counter() - t0
                if p.returncode != 0:
                    sys.exit(f"{label} failed ({p.returncode}):\n{p.stderr[-2000:]}")
                if read(p.stdout) != ref:
                    sys.exit(f"{label}: WRONG DIGITS")
                times[label].append(dt)
        print(f"\n{title} (median of {args.repeats}, every output checked)\n")
        print(f"{'program':<46} {'median':>8} {'min':>8} {'max':>8}")
        for label, *_ in rows:
            ts = times[label]
            print(f"{label:<46} {statistics.median(ts):>7.2f}s {min(ts):>7.2f}s {max(ts):>7.2f}s")


if __name__ == "__main__":
    main()
