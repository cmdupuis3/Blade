#!/usr/bin/env python3
"""Time each recurrence in the written order and on fronts (plan-scheduled-recurrences.md, P0).

    python bench.py [--work <scratch dir>] [-r 5] [--only edit,tree,gs] [--cap-mb 3000]

Every program is built at each size (the sizes are substituted into the `let static` lines, or
passed to gcc as -D). Each warm-up runs under a hard memory limit on Windows. Compare
each warm-up and timed result against the case's named C baseline. Report the median of
-r interleaved whole-process runs, one program at a time, one thread.
"""

import argparse
import ctypes
import math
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
BLADE = os.environ.get("BLADE_EXE") or os.path.join(ROOT, "bin", "Release", "net10.0", "Blade.exe" if os.name == "nt" else "Blade")
EXE = ".exe" if os.name == "nt" else ""

# case -> (printed name, [(shape, {static: value})], [(label, kind, source, extra)])
#   kind "blade": the statics are substituted; kind "c": they become -D<NAME> (upper case)
CASES = {
    "edit": ("d", [
        ("square 20000 x 20100", {"n": 20000, "m": 20100}),
        ("fronts of 1000 (1000 x 200000)", {"n": 1000, "m": 200000}),
        ("fronts of 30 (30 x 4000000)", {"n": 30, "m": 4000000}),
    ], [
        ("C, written order", "c", "edit.c", []),
        ("Blade, written order", "blade", "edit_cells.blade", []),
        ("Blade, fronts by hand", "blade", "edit_fronts.blade", []),
        ("C, fronts with exact bounds", "c", "edit_fronts.c", []),
        ("Blade, product key", "blade", "edit_product.blade", []),
    ]),
    "tree": ("v", [
        ("30000 steps", {"steps": 30000}),
    ], [
        ("C, rows over the rectangle", "c", "tree.c", []),
        ("Blade, cell by cell", "blade", "tree_cells.blade", []),
        ("Blade, rows (the rectangle)", "blade", "tree_rows.blade", []),
        ("C, rows over the triangle", "c", "tree.c", ["-DTRI"]),
        ("Blade, triangular key", "blade", "tree_product.blade", []),
    ]),
    "gs": ("total", [
        ("50 sweeps of 3000 x 3000", {"sweeps": 50, "n": 3000}),
        ("500 sweeps of 600 x 600", {"sweeps": 500, "n": 600}),
    ], [
        ("C, written order", "c", "gs.c", []),
        ("Blade, written order", "blade", "gs_cells.blade", []),
        ("Blade, fronts by hand", "blade", "gs_fronts.blade", []),
        ("C, fronts with exact bounds", "c", "gs_fronts.c", []),
    ]),
}
BASELINES = {"edit": "C, written order", "tree": "C, rows over the rectangle", "gs": "C, written order"}
C_NAMES = {"n": "N", "m": "M", "steps": "N", "sweeps": "S"}


def sh(cmd, cwd=None):
    p = subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if p.returncode != 0:
        sys.exit(f"{' '.join(cmd)} failed ({p.returncode}):\n{p.stdout[-2000:]}\n{p.stderr[-2000:]}")
    return p.stdout + p.stderr


def build(work, tag, kind, src, extra, statics, printed):
    exe = os.path.join(work, tag + EXE)
    if kind == "c":
        defs = [f"-D{C_NAMES[k]}={v}" for k, v in statics.items()]
        sh(["gcc", "-O3", "-march=native", *defs, *extra, "-o", exe, os.path.join(HERE, src), "-lm"])
    else:
        text = open(os.path.join(HERE, src), encoding="utf8").read()
        for k, v in statics.items():
            text, hits = re.subn(rf"(?m)^let static {k} = \d+", f"let static {k} = {v}", text)
            if hits != 1:
                sys.exit(f"{src}: no `let static {k} = <number>` line")
        path = os.path.join(work, tag + ".blade")
        open(path, "w", encoding="utf8", newline="\n").write(text)
        sh([BLADE, "compile", path, "--print", printed, "--print-form", "test"], cwd=work)
    return exe


class Job:
    """A Windows job object with a hard committed-memory limit; elsewhere, no limit."""

    def __init__(self, mb):
        self.handle = None
        if os.name != "nt":
            return
        from ctypes import wintypes as W
        k = ctypes.WinDLL("kernel32", use_last_error=True)

        class Basic(ctypes.Structure):
            _fields_ = [("a", ctypes.c_int64), ("b", ctypes.c_int64), ("LimitFlags", W.DWORD), ("mn", ctypes.c_size_t),
                        ("mx", ctypes.c_size_t), ("ap", W.DWORD), ("af", ctypes.c_size_t), ("pc", W.DWORD), ("sc", W.DWORD)]

        class Ext(ctypes.Structure):
            _fields_ = [("Basic", Basic), ("io", ctypes.c_uint64 * 6), ("ProcMem", ctypes.c_size_t),
                        ("JobMem", ctypes.c_size_t), ("PeakProc", ctypes.c_size_t), ("PeakJob", ctypes.c_size_t)]

        k.CreateJobObjectW.restype = W.HANDLE
        k.OpenProcess.restype = W.HANDLE
        k.SetInformationJobObject.argtypes = [W.HANDLE, ctypes.c_int, ctypes.c_void_p, W.DWORD]
        k.AssignProcessToJobObject.argtypes = [W.HANDLE, W.HANDLE]
        k.QueryInformationJobObject.argtypes = [W.HANDLE, ctypes.c_int, ctypes.c_void_p, W.DWORD, ctypes.c_void_p]
        self.k, self.Ext = k, Ext
        self.handle = k.CreateJobObjectW(None, None)
        x = Ext()
        x.Basic.LimitFlags = 0x100 | 0x2000          # process memory limit, kill on close
        x.ProcMem = mb << 20
        if not k.SetInformationJobObject(self.handle, 9, ctypes.byref(x), ctypes.sizeof(x)):
            sys.exit("cannot set the memory limit")

    def run(self, exe, cwd, timeout):
        p = subprocess.Popen([exe], cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        if self.handle:
            h = self.k.OpenProcess(0x1F0FFF, False, p.pid)
            self.k.AssignProcessToJobObject(self.handle, h)
        try:
            out, err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            p.kill()
            return None, "timeout", 0
        peak = 0
        if self.handle:
            x = self.Ext()
            self.k.QueryInformationJobObject(self.handle, 9, ctypes.byref(x), ctypes.sizeof(x), None)
            peak = x.PeakProc >> 20
        return p.returncode, out + err, peak


def value_of(text, printed):
    matches = re.findall(rf"(?m)^{re.escape(printed)} = (\S+)[ \t]*$", text)
    if len(matches) != 1:
        return None
    try:
        value = float(matches[0])
        return value if math.isfinite(value) else None
    except ValueError:
        return None


def matches_reference(case, value, ref):
    if value is None or ref is None:
        return False
    return value == ref if case == "edit" else abs(value - ref) <= 1e-9 * max(1.0, abs(ref))


def measure(runs, work, rounds, timeout):
    """Time the process including stdout capture. Parse and compare after stopping the clock."""
    times = {r: [] for r in runs}
    for i in range(rounds):
        for r in runs:
            case, shape, label, exe, printed, ref = r
            try:
                t0 = time.perf_counter()
                p = subprocess.run([exe], cwd=work, capture_output=True, text=True, timeout=timeout)
                elapsed = time.perf_counter() - t0
                value = value_of(p.stdout, printed) if p.returncode == 0 else None
                if matches_reference(case, value, ref):
                    times[r].append(elapsed)
                    continue
                why = f"exit {p.returncode}, got {value!r}, expected {ref!r} {p.stderr[-300:]}"
            except (subprocess.TimeoutExpired, OSError) as ex:
                why = str(ex)
            print(f"  {case} | {shape} | {label} round {i+1}: FAILED {why}", flush=True)

    medians = {(c, s, l): statistics.median(ts) for (c, s, l, *_), ts in times.items() if len(ts) == rounds}
    print("\nmedian seconds (whole process, one thread)")
    for r, ts in times.items():
        case, shape, label = r[:3]
        base = medians.get((case, shape, BASELINES[case]))
        med = medians.get((case, shape, label))
        ratio = f"{base / med:.2f}x of {BASELINES[case]}" if base and med else "comparison incomplete"
        timing = f"{med:.3f}  min {min(ts):.3f}  max {max(ts):.3f}" if med else "incomplete"
        print(f"  {case} | {shape} | {label:<30} n={len(ts)}/{rounds}  {timing}  {ratio}")
    return len(medians) == len(runs) and all((c, s, BASELINES[c]) in medians for c, s, *_ in runs)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--work")
    ap.add_argument("-r", "--rounds", type=int, default=5)
    ap.add_argument("--only", default="edit,tree,gs")
    ap.add_argument("--cap-mb", type=int, default=3000)
    ap.add_argument("--timeout", type=float, default=600)
    args = ap.parse_args()
    if args.rounds < 1:
        ap.error("--rounds must be positive")
    work = args.work or tempfile.mkdtemp(prefix="recurrences-")
    os.makedirs(work, exist_ok=True)
    env = dict(os.environ, OMP_NUM_THREADS="1")
    os.environ.update(env)

    runs = []
    failed = False
    for case in args.only.split(","):
        printed, shapes, progs = CASES[case]
        for si, (shape, statics) in enumerate(shapes):
            ref = None
            for pi, (label, kind, src, extra) in sorted(enumerate(progs), key=lambda p: p[1][0] != BASELINES[case]):
                tag = f"{case}_{si}_{pi}"
                exe = build(work, tag, kind, src, extra, statics, printed)
                rc, text, peak = Job(args.cap_mb).run(exe, work, args.timeout)
                v = value_of(text, printed) if rc == 0 else None
                if v is None:
                    print(f"  {case} | {shape} | {label}: FAILED (exit {rc}) {text.strip()[-300:]}", flush=True)
                    failed = True
                    if label == BASELINES[case]:
                        print("  missing baseline, skipping this shape")
                        break
                    continue
                if label == BASELINES[case]:
                    ref = v
                ok = matches_reference(case, v, ref)
                print(f"  built {case} | {shape} | {label}: {printed} = {v!r}{'' if ok else '  DIFFERS from ' + repr(ref)}, peak {peak} MB", flush=True)
                if ok:
                    runs.append((case, shape, label, exe, printed, ref))
                else:
                    failed = True

    complete = measure(runs, work, args.rounds, args.timeout)
    if not args.work:
        shutil.rmtree(work, ignore_errors=True)
    return int(failed or not complete or not runs)


if __name__ == "__main__":
    sys.exit(main())
