"""The instruments: chain depth, bandwidth roof, memory-level parallelism, gather, alignment."""
import re
from campaign import job, row

NZC = ["gcc15-native", "gcc15-znver3", "clang22-native"]      # the kernels are AVX2 intrinsics: no zmm build
F = r"([\d.]+|-?nan)"

def num(x): return float(x) if "nan" not in x else None

# ---------------------------------------------------------------- bandwidth roof
def bandwidth(out):
    f = lambda k: 1.0 / float(re.search(re.escape(k) + r"\s*:\s*[\d.]+ ms\s+([\d.]+) GB/s", out).group(1))
    return [row("read", f("pure READ"), "byte"), row("read+rmw", f("READ + RMW (3 streams)"), "byte")]

# ------------------------------------------------------------------- chain depth
def chain_a(out):
    """cyc/elem -> ns/elem with the clock the program itself printed."""
    ghz = float(re.search(r"clock ([\d.]+) GHz", out).group(1)); rows = []; sub = ""
    for l in out.splitlines():
        if m := re.search(r"^\s+(.*\(.*\)|37\.5 KB|1\.5 MB)\s+(clean|pow2)\s+cells=", l):
            kb = re.search(r"[\d.]+ [KM]B", m.group(1)).group(0).replace(" ", ""); sub = f"{kb} {m.group(2)}"
        elif m := re.match(r"\s+(double|float|zmm)\s*: (.*)", l):
            rows += [row(f"{m.group(1)} nacc={n}", float(c) / ghz, "elem", sub=sub)
                     for n, c in re.findall(r"(\d+):([\d.]+)\(", m.group(2))]
    return rows

def chain_b(out):
    rows = []
    for m in re.finditer(r"\(\s*([\d.]+ [KM]B)\)\s+(\d+)\s+(\d+)\s+([\d.]+)\s+([\d.]+)\s+[\d.]+ \|\s+([\d.]+)\s+([\d.]+)", out):
        n, d = int(m.group(2)), int(m.group(3)); macs = n * (n + 1) * (n + 2) / 6 * d
        rows += [row(a, float(m.group(k)) * 1e9 / macs, "mac", sub=f"n={n} d={d} {m.group(1).replace(' ', '')}")
                 for k, a in ((4, "double 1acc"), (5, "double 8acc"), (6, "float 1acc"), (7, "float 8acc"))]
    return rows

# --------------------------------------------------------------------------- mlp
def mlp(nd):
    def parse(out):
        rows = []
        for key, arm, b in (("read, 8 YMM acc", "read", 8), ("RMW  a->b, normal", "rmw", 24), ("RMW  a->b, NON", "rmw nt", 16),
                            ("write only, normal", "write", 16), ("write only, NON", "write nt", 8)):
            if m := re.search(re.escape(key) + r".*?\s([\d.]+)\s+[\d.]+\s+\d", out):
                rows.append(row(arm, float(m.group(1)) * 1e6 / nd, "elem", note=f"{b} B/elem on the bus", sub="E"))
        sec = re.split(r"\n\[([A-E])\] ", out)
        for name, body in zip(sec[1::2], sec[2::2]):
            if name in "AB":
                rows += [row(f"{'seq' if name == 'A' else 'random'} R={r}", 1.0 / float(g), "byte", sub=name)
                         for r, g in re.findall(r"^\s+(\d+)\s+[\d.]+\s+([\d.]+)\s+[\d.]+x", body, re.M)]
            elif name == "C":
                for m in re.finditer(r"^\s+(\d+)\s+(\d+)\s+(\S+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s+([\d.]+)\s.*(yes|NO)$", body, re.M):
                    n = int(m.group(1)); c = n * (n + 1) / 2
                    rows += [row(f"symv R{r}", float(m.group(4 + i)) * 1e6 / c, "cell", sub=f"C n={n} {m.group(3)}", bits=m.group(8))
                             for i, r in enumerate((1, 2, 4, 8))]
            elif name == "D":
                c = 6007 * 6008 / 2
                for w, a, b in re.findall(r"(sequential|random) panels\s*: R1\s+([\d.]+) ms\s+R4\s+([\d.]+) ms", body):
                    rows += [row(f"{w} R1", float(a) * 1e6 / c, "cell", sub="D"), row(f"{w} R4", float(b) * 1e6 / c, "cell", sub="D")]
        return rows
    return parse

# ------------------------------------------------------------------------ gather
def gather(out):
    rows = []
    for l in out.splitlines():
        if m := re.match(r"\s+(\d+)\s+(\d+)" + (r"\s+" + F) * 7 + r"\s+[\d.]+x\s+bitwise-agree", l):
            for k, a in enumerate(("auto32", "auto64", "hand", "g32", "g64", "synth", "z32")):
                if (v := num(m.group(3 + k))) is not None: rows.append(row(a, v, "elem", sub=f"n={m.group(1)}", bits="yes"))
    return rows

# --------------------------------------------------------------------- alignment
def align(out):
    rows = []; sec = re.split(r"\n\[(\dz?)\] ", out)
    for name, body in zip(sec[1::2], sec[2::2]):
        for l in body.splitlines():
            v = l.split()
            if name == "1" and re.match(r"\s+\d+\s+[\d.]+\s", l):
                rows += [row(a, float(v[k]) * 1e6 / int(v[0]), "elem", sub=f"load form {v[1]}MB") for k, a in ((2, "vmovapd"), (3, "vmovupd"))]
            if name == "2" and (m := re.match(r"\s+(\S+)\s+([yz]mm)((?:\s+[\d.]+){8})\s+[\d.]+x\s+best ([\d.]+)", l)):
                rel = [float(x) for x in m.group(3).split()]; best = float(m.group(4))
                rows += [row(f"{m.group(2)} off={o}", rel[o] * best, "elem", sub=f"misalign {m.group(1)}") for o in (0, 1, 4)]
            if name == "3" and re.match(r"\s+\d+\s+\d+\s+\d+", l):
                rows += [row(a, float(v[k]) * 1e6 / int(v[1]), "cell", sub=f"syr n={v[0]}", bits="yes")
                         for k, a in ((3, "ymm natural"), (4, "ymm padded"), (5, "ymm padded vmovupd"))]
            if name == "3z" and re.match(r"\s+\d+\s+\d+\s+\d+", l):
                rows += [row(a, float(v[k]) * 1e6 / int(v[1]), "cell", sub=f"syr n={v[0]}", bits="yes")
                         for k, a in ((3, "zmm natural"), (4, "zmm padded"))]
            if name == "4" and re.match(r"\s+\d+\s+[\d.]+\s+[\d.]+x", l):
                rows += [row(a, float(v[k]), "cell", sub=f"pow2 n={v[0]}") for k, a in ((1, "dense column"), (3, "packed column"), (4, "packed row"))]
    return rows

DRAM = 72090028        # doubles, 550 MB: the packed cells of n = 12007, past a 260 MB L3
JOBS = [
    job("probe_bandwidth_roof/138MB", "probe_bandwidth_roof.c", bandwidth, builds=["gcc15-native", "gcc15-znver3"]),
    job("probe_bandwidth_roof/550MB", "probe_bandwidth_roof.c", bandwidth, [DRAM, 3], builds=["gcc15-native"]),
    job("probe_chain_depth/flat", "probe_chain_depth.c", chain_a, ["A", 3], builds=NZC, refuse="WRONG"),
    job("probe_chain_depth/former", "probe_chain_depth.c", chain_b, ["B", 3], builds=NZC, refuse="WRONG"),
    job("probe_mlp/stores-138MB", "probe_mlp.c", mlp(18045028), [5, 18045028, "E"], builds=["gcc15-native"]),
    job("probe_mlp/stores-550MB", "probe_mlp.c", mlp(DRAM), [3, DRAM, "E"], builds=["gcc15-native"]),
    job("probe_mlp/streams-138MB", "probe_mlp.c", mlp(18045028), [3, 18045028, "AB"], builds=["gcc15-native"]),
    job("probe_mlp/blocking", "probe_mlp.c", mlp(1000), [3, 1000, "CD"], builds=NZC, refuse=r"x\s+NO\b"),
    job("gather_probe/mirror", "gather_probe.c", gather, [5], builds=NZC, refuse="DISAGREE"),
    job("align_probe/loads+syr", "align_probe.c", align, [3, "123"], builds=NZC, refuse="WRONG"),
    job("align_probe/pow2", "align_probe.c", align, [3, "4"], builds=["gcc15-native"]),
]
