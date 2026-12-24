"""Contractions: the output-axis jam, its tile-width rule, the packed operand, the blocked rank-k, the KRS former."""
import re
from campaign import job, row

GCC = ["gcc15-native", "gcc15-znver3", "gcc15-zmm"]
ALL = GCC + ["clang22-native"]
INTRIN = ["gcc15-native", "gcc15-znver3", "clang22-native"]     # 256-bit intrinsics: the zmm build changes nothing

def is_gcc(out):
    return "lang" not in re.search(r"(?:cc=|compiler )(.*)", out).group(1)

def jam_table(out, live=None):
    """The kernel/median_s/.../bitwise tables. `live` names the control that must read NO on gcc."""
    shape = {k: int(v) for k, v in re.findall(r"\b([mnp])=(\d+)", out.split("\n")[0])}
    macs = shape["m"] * shape["n"] * shape["p"]; rows = []
    for l in out.split("\n")[2:]:
        t = l.split()
        if len(t) < 5: continue
        s = t[2] if "MAC/ld" in out else t[1]
        bits = t[6] if "MAC/ld" in out else "/".join(t[5:]) if "GMAC/s" in out else t[4]
        rows.append(row(t[0], float(s) * 1e9 / macs, "mac", bits=bits))
    by = {r["arm"]: r["bits"] for r in rows}
    if live and is_gcc(out) and not by[live].startswith("NO"):
        raise RuntimeError(f"{live} reads {by[live]}: the bitwise column is blind")
    return rows

def width(out): return jam_table(out, "base_fma")

def rule(p):
    """CodeGenExpr.fs materializeGramForm: R = p up to 10, else the largest divisor in 4..10, else 6."""
    return p if p <= 10 else next((d for d in range(10, 3, -1) if p % d == 0), 6)

def p_grid(out):
    m, n = (int(re.search(rf"\b{k}=(\d+)", out).group(1)) for k in "mn"); rows = []
    for p, arm, s, bits in re.findall(r"^p=(\d+)\s+(\w+)\s+([\d.]+)\s+[\d.]+\s+[\d.]+\s+(yes|NO)", out, re.M):
        ns = float(s) * 1e9 / (m * n * int(p))
        rows.append(row(arm, ns, "mac", sub=f"p={int(p):02d}", bits=bits))
        if arm == f"jam{rule(int(p))}":
            rows.append(row("rule", ns, "mac", sub=f"p={int(p):02d}", bits=bits, note=arm))
    if len(rows) != 17 * 13: raise RuntimeError(f"{len(rows)} rows")
    return rows

def dead(out):
    m, n = (int(re.search(rf"\b{k}=(\d+)", out).group(1)) for k in "mn")
    return [row(a, float(s) * 1e9 / (m * n * int(p)), "mac", sub=f"p={p}", note="min")
            for p, a, s in re.findall(r"^p=(\d+)\s+(\S+)\s+min ([\d.]+)", out, re.M)]

def same_chk(out):
    c = set(re.findall(r"chk=(\S+)", out))
    if len(c) != 1: raise RuntimeError(f"the arms disagree: {c}")

def krs(out):
    same_chk(out)
    pk = re.search(r"256-bit ([\d.]+) GFLOP/s.*512-bit ([\d.]+)", out)
    rows = [row("peak256", 1 / float(pk.group(1)), "flop")]
    if float(pk.group(2)): rows.append(row("peak512", 1 / float(pk.group(2)), "flop"))
    for a, s, gf in re.findall(r"^  (\w)  .*?([\d.]+) ns/cell.*?issued\s+([\d.]+) GF/s", out, re.M):
        rows += [row(a, s, "cell"), row(a + " issued", 1 / float(gf), "flop")]
    return rows

def repack(out):
    same_chk(out)
    return [row(a, s, "cell") for a, s in re.findall(r"^  (\w+) .*?([\d.]+) ns/useful-cell", out, re.M)]

def jb(out):
    n, k = map(int, re.search(r"n=(\d+) k=(\d+)", out).groups())
    macs = n * (n + 1) // 2 * k
    return [row(f"Jb={b}", float(ms) * 1e6 / macs, "mac", bits=x, note=f"slice {kb} KB")
            for b, kb, ms, x in re.findall(r"^\s+(\d+)\s+(\d+)\s+([\d.]+)\s+[\d.]+\s+(OK|DIFFER)", out, re.M)]

SYRK = {"SM_repeated": "SM_repeated", "SM_blocked_a1": "SM_blocked", "CC_dot ": "CC_dot", "CC_dot_fma": "CC_dot_fma",
        "CC_jam4": "CC_jam4", "CC_jam5": "CC_jam5", "CC_jam6": "CC_jam6", "CC_jam8": "CC_jam8",
        "CC_xpose+blocked (": "CC_xpose+blk FMA", "CC_blocked_hsum": "CC_hsum", "CC_xpose+blocked M": "CC_xpose+blk MULADD"}
def syrk(out):
    n, k = map(int, re.search(r"n=(\d+)  k=(\d+)", out).groups())
    macs = n * (n + 1) // 2 * k; rows = []
    for key, arm in SYRK.items():
        s, mr, b = re.search(r"^    " + re.escape(key) + r".*?\s([\d.]+)\s+[\d.]+\s+[\d.]+x\s+[\d.]+x\s+(\S+) (yes|NO)", out, re.M).groups()
        if float(mr) > 1e-12: raise RuntimeError(f"{arm} is wrong: max rel {mr}")
        rows.append(row(arm, float(s) * 1e9 / macs, "mac", bits=b))
        if arm == "CC_dot_fma" and is_gcc(out) and b != "NO": raise RuntimeError("CC_dot_fma reads yes: the column is blind")
    return rows

def ujam(out):
    m, n, d = map(int, re.search(r"m=(\d+) n=(\d+) d=(\d+)", out).groups())
    t = re.findall(r"^(ref|refF|A4|A8|B28|B48|A8f|B48f|C4|C8|C8f) .*?([\d.]+)\s+[\d.]+%\s+[\d.]+\s+(\S+)$", out, re.M)
    if len(t) != 11 or len({c for *_, c in t}) != 1: raise RuntimeError("arms missing or checksums differ")
    return [row(a, 2 / float(gf), "mac") for a, gf, _ in t]

def shape(n, *extra): return [f"-DNN={n}", *extra]
F = "-DELEM_FLOAT"
JAMS = "base_nc,base_fma,jam4,jam5,jam6,jam8,packT8,packT16,packT24,packT4x8,packT4x16,packTnc16,packTnc24,packTnc4x8,packTnc4x16,packTi16"

JOBS = [
    # 1. the shipped jam, R = 2..12.  m=301 p=303.  n=701 fits the 2 MB L2 here and no Zen 3 L2.
    job("jam_width/double n=35",   "gram_jam_width.cpp", width, [5, 9], shape(35),   ALL),
    job("jam_width/double n=257",  "gram_jam_width.cpp", width, [3, 1], shape(257),  ALL + ["gcc14-native"]),
    job("jam_width/double n=701",  "gram_jam_width.cpp", width, [2, 1], shape(701),  GCC),
    job("jam_width/double n=1027", "gram_jam_width.cpp", width, [1, 1], shape(1027), ALL),
    job("jam_width/double n=2051", "gram_jam_width.cpp", width, [1, 1], shape(2051), ALL),
    job("jam_width/float n=257",   "gram_jam_width.cpp", width, [3, 1], shape(257, F),  ALL),
    job("jam_width/float n=1027",  "gram_jam_width.cpp", width, [1, 1], shape(1027, F), GCC),
    # 2. the tile-width rule.  m=4001 n=257, 17 values of p, R = 2..10, 12, 16.
    job("p_grid/double", "small_p2.cpp", p_grid, [2, 1], (), ALL),
    job("p_grid/float",  "small_p2.cpp", p_grid, [1, 1], (F,), ["gcc15-native", "gcc15-zmm"]),
    job("deadtile/p<R",  "deadtile.cpp", dead, [15], (), ["gcc15-native", "clang22-native"]),
    # 3. the packed j-major operand
    job("jam_vec/double n=257",  "gram_jam_vec.cpp", width, [3, 1], shape(257),    ALL),
    job("jam_vec/float n=257",   "gram_jam_vec.cpp", width, [3, 1], shape(257, F), ALL),
    job("jam_vec/double n=1027", "gram_jam_vec.cpp", width, [1, 1, JAMS], shape(1027), GCC),
    job("jam_vec/double n=2051", "gram_jam_vec.cpp", width, [1, 1, JAMS], shape(2051), GCC),
    job("lane_model/double n=257", "jam_lane_model.cpp", width, [3, 1], (), INTRIN),
    job("iblock/double p=303", "gram_iblock.cpp", jam_table, [3, 1], (), ALL),
    job("iblock/double p=8",   "gram_iblock.cpp", jam_table, [9, 5], ["-DPP=8"], ALL),
    job("jam_cplx/complex<double>", "gram_jam_cplx.cpp", jam_table, [2, 1], (), GCC),
    job("jam_cplx/complex<float>",  "gram_jam_cplx.cpp", jam_table, [2, 1], ["-DELEM_CPLXF"], GCC),
    job("unroll_and_jam/264x264x520", "unroll_and_jam.c", ujam, ["bench", 264, 264, 520, 1], ["-ffp-contract=off"], INTRIN),
    # 4. the KRS former.  args: n d reps KC arms
    job("krs_former/61x2003",  "krs_former.c", krs, ["bench", 61, 2003, 3, 64, "RAVTB"], (), INTRIN),
    job("krs_former/256x1024", "krs_former.c", krs, ["bench", 256, 1024, 1, 64, "TB"],    (), INTRIN),
    # 6. repacking the KRS panels per i
    job("krs_repack/61x2003", "krs_repack.c", repack, ["bench", 61, 2003, 5], (), INTRIN),
    job("krs_repack/192x512", "krs_repack.c", repack, ["bench", 192, 512, 3], (), INTRIN),
    # 5. packed rank-k: orientation, then the column block
    job("syrk_orientation/n=2003 k=256", "syrk_orientation.c", syrk, [1, 1], (), ALL),
    job("syrk_orientation/n=701 k=257",  "syrk_orientation.c", syrk, [3, 2], (), GCC),
    job("syrk_orientation/n=257 k=2003", "syrk_orientation.c", syrk, [3, 3], (), GCC),
    job("syrk_orientation/n=61 k=2003",  "syrk_orientation.c", syrk, [9, 4], (), ALL),
    job("syrk_Jb/n=2003 k=256", "packed_syr_syrk.c", jb, ["jb", 2003, 256, 3], (), ["gcc15-native", "clang22-native"], refuse="DIFFER"),
    job("syrk_Jb/n=2003 k=64",  "packed_syr_syrk.c", jb, ["jb", 2003, 64, 5],  (), ["gcc15-native", "clang22-native"], refuse="DIFFER"),
]
