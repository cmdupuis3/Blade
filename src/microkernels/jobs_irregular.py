"""The irregular and small kernels: packed symv, triangular folds, segments, compaction, small solves, 3x3 eigen."""
import re
from campaign import job, row

NZC = ["gcc15-native", "gcc15-znver3", "clang22-native"]
ALL = ["gcc15-native", "gcc15-znver3", "gcc15-zmm", "clang22-native", "gcc14-native"]
F = r"([\d.]+|-?nan)"

def bad(cond, why):
    if cond: raise RuntimeError(why)

# ------------------------------------------------------------------- packed symv
def symv(out):
    t = out.split("-- timing")[1]
    names = {"A": "A 1acc", "B": "B 4acc", "B8": "B8 8acc", "B2": "B2 2row", "B4": "B4 4row"}
    return ([row(names[a], float(ns), "cell", bits="yes (integers)") for a, ns in re.findall(r"^  (A|B|B8|B2|B4)\s+packed.*?\s[\d.]+\s+([\d.]+)\s+[\d.]+\s+[\d.]+$", t, re.M)]
          + [row(a, float(ns), "cell", bits="yes (integers)") for a, ns in re.findall(r"^  (dense_\w+) \(.*?\)\s+[\d.]+\s+([\d.]+)", t, re.M)])

# ------------------------------------------------------------- multiplicity fold
def multfold(out):
    rows = []
    for m in re.finditer(r"=+ n = (\d+) .*?(?=\n=+ n = |\Z)", out, re.S):
        for op, body in zip(("sum", "max", "anti"), re.split(r"\n-- ", m.group(0))[1:]):
            bad("DIFFERS" in body, f"{op}: an arm differs from the reference")
            rows += [row(a if a.startswith(op) else f"{op} {a}", ns, "cell", sub=f"n={m.group(1)}", bits="yes (integers)" if op != "max" else "yes")
                     for a, ns in re.findall(r"^  (\S.*?)\s+[\d.]+ ms\s+([\d.]+) ns/pool", body, re.M)]
    return rows

# -------------------------------------------------------------- mirror transpose
def mirror(out):
    rows = []; sec = ""
    for l in out.splitlines():
        if m := re.match(r"== (\w+)", l): sec = m.group(1).lower()[:4]
        elif m := re.match(r"(\S.*?)\s+-?[\d.]+\s+([\d.]+)\s+(BITWISE|DIFF)$", l):
            rows.append(row(f"{sec} {m.group(1)}", m.group(2), "cell", bits="yes (integers)" if m.group(3) == "BITWISE" else "NO"))
        elif m := re.match(r"(sym|anti)\s+(ref|armB\(transpose\))\s+([\d.]+)\s+(-|OK|MISMATCH)", l):
            rows.append(row(f"decompact {m.group(1)} {m.group(2)}", m.group(3), "cell", bits={"OK": "yes", "-": ""}[m.group(4)]))
    bad(any(r["ns"] < 0.01 for r in rows), "an arm took no time: the call was hoisted")
    return rows

# --------------------------------------------------------------- segmented fold
def segfold(out):
    rows = []
    for m in re.finditer(r"  dist (\d)  .*?(?=\n  dist |\Z)", out, re.S):
        r = re.findall(r"^    (\w+) .*?\s[\d.]+\s+([\d.]+)\s+[\d.]+\s+[\d.]+x  chk=(-?\d+)", m.group(0), re.M)
        bad(len({c for _, _, c in r}) != 1, "the arms disagree on the total")
        rows += [row(a, ns, "elem", sub=("N/G~1000", "N/G~4", "skewed")[int(m.group(1))], bits="yes (integers)") for a, ns, _ in r]
    return rows

def segscan(out):
    arms = ("ref_sc", "pfx_mat", "pfx_run", "seg_seq", "pfx_simd4", "seg_simd4")
    checks = {}
    for line in out.splitlines():
        if line.startswith("CHECK "):
            _, g, *measurements = line.split()
            bad(g in checks or len(measurements) != len(arms), "malformed scan check")
            checks[g] = measurements
    rows = []
    for line in out.splitlines():
        if not re.match(r"  \d+\s+[\d.]+\s", line):
            continue
        g, *values = line.split()
        bad(g not in checks or len(values) < 6, "missing scan check or timings")
        for arm, ns, measurement in zip(arms, values, checks.pop(g)):
            bits, error = measurement.split(":")
            bad(bits not in ("yes", "NO") or not 0 <= float(error) < 1e-9, "invalid scan result")
            rows.append(row(arm, ns, "elem", sub=f"G={g}", bits=bits, note=f"max_abs={error}"))
    bad(bool(checks) or not rows, "missing scan timing")
    return rows

# ------------------------------------------------------------------- compaction
def compact(out):
    rows = []
    for l in out.splitlines():
        v = [x.strip() for x in l.strip().strip("|").split("|")]
        if v[0] not in ("random", "clustered"): continue
        arms = ((3, "R"), (4, "R branchy"), (5, "A branchless"), (6, "B avx2"), (7, "Z avx2 skip"), (15, "V vcompress")) if len(v) == 16 \
          else ((3, "R32"), (4, "A32 branchless"), (5, "C32 avx2"), (11, "V32 vcompress"))
        rows += [row(a, v[k], "elem", sub=f"{v[0]} p={v[1]}", bits="yes") for k, a in arms if "nan" not in v[k]]
    return rows

# ------------------------------------------------------------------ small solves
def solve(out):
    bits = {a: f"{n}/{d}" for a, n, d in re.findall(r"^   (R1|A|A2|Ap|B)[ /].*?(\d+) / (\d+)", out, re.M)}
    bad(not bits or bits["R1"].split("/")[0] != bits["R1"].split("/")[1], "the reference is not bitwise with itself")
    arms = (("R1 heap", "R1"), ("R2 stack", "R1"), ("A lu piv", "A"), ("A2 lu branchless", "A2"), ("Ap lu nopiv", "Ap"),
            ("B chol", "B"), ("Ai lu inline", "A"), ("Bi chol inline", "B"))
    return [row(a, x, "solve", sub=f"n={v[0]}", bits=bits[k])
            for v in (l.split() for l in out.splitlines() if re.match(r" ?\d+\s+[\d.]+\s+[\d.]+.*\|", l) and "e" not in l)
            for (a, k), x in zip(arms, v[1:9])]

def batched(out):
    rows = []; res = re.search(r"residual.*", out).group(0)
    bad(any(not float(x) < 1e-13 for x in re.findall(r"=(\S+)", res)), "residual: " + res)
    bits = {m[0]: dict(zip("GVK", m[1:])) for m in re.findall(r"\[n=(\d) .*G=(\S+) V=(\S+) K=([^\]]+)\]", out)}
    for l in out.splitlines():
        if re.match(r" \d\s+[\d.]+\s", l):
            v = l.split()
            rows += [row(a, x, "solve", sub=f"n={v[0]}", bits=bits[v[0]].get(a[0] if a in ("G gather", "V soa", "K blk4") else "", ""))
                     for a, x in zip(("H heap", "S chol", "Slu lu", "G gather", "V soa", "K blk4", "Klu blk4", "Xf transpose"), v[1:9])]
    return rows

# ---------------------------------------------------------------------- 3x3 eigen
def eigen(out):
    # the guarded arm must stay orthogonal to rounding in every class; the naive one is known not to
    for l in out.split("# SPEED")[0].splitlines()[3:]:
        c = l.split("|")
        if len(c) >= 5: bad(not float(c[4].split()[2]) < 1e-12, "guarded arm lost orthogonality: " + c[0])
    v = re.search(r"J/Cf\n(.*)\|", out).group(1).split()
    return [row(a, x, "solve") for a, x in zip(("J jacobi heap", "Jf jacobi fixed", "C naive", "Ch hybrid", "Cf guarded"), v)]

NOTRIM = {"GLIBC_TUNABLES": "glibc.malloc.trim_threshold=1000000000:glibc.malloc.mmap_threshold=1000000000"}
OKSYMV = dict(expect="ALL ARMS CORRECT", builds=NZC)
JOBS = [
    job("packed_symv/503", "packed_symv.c", symv, [503, 60], **OKSYMV),
    job("packed_symv/2003", "packed_symv.c", symv, [2003, 5], **OKSYMV),
    job("packed_symv/6007", "packed_symv.c", symv, [6007, 2], expect="ALL ARMS CORRECT", builds=NZC[:2]),
    job("multiplicity_fold/701", "multiplicity_fold.c", multfold, builds=NZC, args=[0]),
    job("multiplicity_fold/2003", "multiplicity_fold.c", multfold, builds=NZC, args=[1, 3]),
    job("multiplicity_fold/6007", "multiplicity_fold.c", multfold, builds=["gcc15-native"], args=[2, 1]),
    job("mirror_transpose/2003", "mirror_transpose.cpp", mirror, [2003, 3], builds=NZC + ["gcc15-zmm"], refuse="MISMATCH"),
    job("segmented_fold/4M", "segmented_fold.c", segfold, ["bench", 4000000, 2], builds=NZC[:2]),
    job("segmented_fold/4M-notrim", "segmented_fold.c", segfold, ["bench", 4000000, 2], builds=["gcc15-native"], env=NOTRIM),
    job("segmented_fold/262144", "segmented_fold.c", segfold, ["bench", 262144, 20], builds=NZC),
    job("segmented_scan_safe/1M", "segmented_scan_safe.c", segscan, ["bench", (1 << 20) + 4099, 7], builds=NZC, refuse="WRONG"),
    job("stream_compaction/4M", "stream_compaction.c", compact, ["bench", 3999991, 1], builds=NZC, refuse="MISMATCH"),
    job("stream_compaction/100k", "stream_compaction.c", compact, ["bench", 99991, 9], builds=NZC + ["gcc14-native"], refuse="MISMATCH"),
    job("small_solve/spd", "small_solve.c", solve, builds=ALL),
    job("small_solve_batched/32768", "small_solve_batched.c", batched, [32768], builds=NZC),
    job("sym3_eigen/4096", "sym3_eigen.c", eigen, builds=NZC),
]
