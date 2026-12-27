"""The shipped tiles, folds and scatters (src/cpp/blade_packed_gemm.hpp, blade_tiles.h, blade_fold_lanes.hpp,
blade_orbit_scatter.hpp) against the loops they replace and against single-threaded OpenBLAS."""
import re
from campaign import job, row

ROW = re.compile(r"^ROW arm=(\S+) sub=(\S+) per=(\S+) ns=(\S+) bits=(\S*) note=(\S*)$", re.M)
def rows(out):
    return [row(a, ns, per, sub=sub, bits="" if b == "-" else f"bits={b}", note=note) for a, sub, per, ns, b, note in ROW.findall(out)]

BLADE = ["-fno-math-errno", "-fno-trapping-math", "-fwrapv"]      # the rest of Build.fs optFlags()
ALL = ["gcc15-native", "gcc15-znver3", "gcc15-zmm", "clang22-native", "gcc14-native"]
NOZMM = [b for b in ALL if b != "gcc15-zmm"]
ONE = {"OPENBLAS_NUM_THREADS": "1", "OMP_NUM_THREADS": "1"}

def tiles(name, args, builds=ALL, defs=(), env=None):
    return job(f"shipped_{name}", "shipped_tiles.cpp", rows, args=args.split(), defs=BLADE + list(defs), builds=builds,
               libs=["-ldl"], env={**ONE, **(env or {})}, expect=r"(?s)OPENBLAS core \S+.*DONE checksum -?[\d.]", refuse=r"MISMATCH|DEAD|core none")
GRAM = re.compile(r"^ROW arm=(\S+) m=(\d+) k=(\d+) p=(\d+) ns=(\S+)", re.M)
def gram_rows(out):                                                # gram(a, b): the jam against the packed tile, 12 of the shapes
    return [row(a, ns, "mac", sub=f"{m}x{k}x{p}") for a, m, k, p, ns in GRAM.findall(out) if p in ("8", "24", "303") and k in ("31", "257")]
def gram(name, builds=NOZMM, defs=()):                             # the gate was fitted to the whole grid: ./gram_tile ms=0.5 rounds=5
    return job(f"shipped_{name}", "gram_tile.cpp", gram_rows, args="24,301 kmin=31 kmax=257 ms=0.5 rounds=5".split(), defs=BLADE + ["-fopenmp"] + list(defs),
               builds=builds, env=ONE, expect=r"DONE checksum \S+ bad=0", refuse=r"MISMATCH")
W32 = ["-DBLADE_TILE_32BYTE"]                                      # the 6 x 8 tile on an AVX-512 target
F32 = ["-DBENCH_FLOAT"]                                            # the same tiles in float: 6 x 16, 8 x 48
def folds(name, args, builds=ALL):
    return job(f"shipped_{name}", "shipped_folds.cpp", rows, args=args.split(), defs=BLADE + ["-fopenmp-simd"], builds=builds,
               env=ONE, expect=r"DONE checksum -?[\d.]", refuse=r"MISMATCH")

HEAD = "61x2003x61 203x157x211 257x255x253 1003x1001x997"          # the header's own table
GATE = ("12x61x61 17x61x61 23x61x61 61x7x61 61x15x61 61x17x61 61x31x61 "          # M >= 18, K >= 16
        "17x23x23 23x23x23 27x27x27 31x31x31 33x33x33 101x101x3 101x101x7 23x17x101")  # M K N >= 32768
JOBS = [
    tiles("kernel/L1", "kernel"),
    tiles("gemm/headline", f"gemm {HEAD} 301x299x307 401x399x397 rounds=3"),
    tiles("gemm/headline-openblas-avx2", f"gemm {HEAD} arms=openblas rounds=3", ["gcc15-native"], env={"OPENBLAS_CORETYPE": "Haswell"}),
    tiles("gemm/headline-32byte", f"gemm {HEAD} arms=packed rounds=3", ["gcc14-native"], defs=W32),
    tiles("gemm/kc", "gemm 257x1023x253 1003x1001x997 arms=packed,packed-kc192,packed-kc256,packed-kc384,packed-kc512,"
          "packed-kc256-mc384 sweep=1 rounds=3",
          ["gcc15-native", "gcc14-native"]),
    tiles("gemm/gate", f"gemm {GATE}", NOZMM),
    tiles("gemm/gate-fopenmp", f"gemm {GATE} arms=loop,packed", ["gcc14-native"], defs=["-fopenmp"]),
    tiles("syrk/headline", "syrk 61x257 97x513 1601x1001 rounds=3"),
    tiles("syrk/headline-32byte", "syrk 61x257 97x513 1601x1001 arms=tile-g4 rounds=3", ["gcc14-native"], defs=W32),
    tiles("syrk/kc", "syrk 401x1001 1601x1001 arms=tile-g4,tile-g4-kc192,tile-g4-kc512,tile-g4-kc1008 sweep=1 rounds=3", ["gcc14-native"]),
    tiles("syrk/gate", "syrk 9x1001 11x257 13x31 13x257 15x4 16x4 17x5 17x31 24x8 61x5 61x31", NOZMM),
    tiles("anti/headline", "anti 61x401 193x401 1201x401 rounds=3"),
    tiles("anti/budget", "anti 301x1001 301x3001 sweep=1 rounds=3", ["gcc15-native", "gcc14-native"]),
    tiles("anti/gate", "anti 13x31 17x8 19x67 23x11 23x401 29x8 29x67 37x11", NOZMM),
    tiles("sym3/headline", "sym3 61x2003 171x401 sweep=1 rounds=3"),
    tiles("sym3/gate", "sym3 13x11 13x201 17x67 23x67 29x5 29x67 61x11", NOZMM),
    gram("gram_pair/shapes"),
    gram("gram_pair/shapes-32byte", ["gcc14-native"], defs=W32),
    tiles("gemm32/headline", f"gemm {HEAD} rounds=3", ["gcc14-native", "gcc15-znver3"], defs=F32),
    tiles("gemm32/headline-32byte", f"gemm {HEAD} arms=packed rounds=3", ["gcc14-native"], defs=F32 + W32),
    tiles("gemm32/gate", "gemm 17x201x33 23x61x33 101x16x33 12x31x307 61x61x61 101x101x101", ["gcc14-native", "gcc15-znver3"], defs=F32),
    tiles("syrk32/headline", "syrk 61x257 97x513 1601x1001 rounds=3", ["gcc14-native", "gcc15-znver3"], defs=F32),
    tiles("syrk32/headline-32byte", "syrk 61x257 97x513 1601x1001 arms=tile-g4 rounds=3", ["gcc14-native"], defs=F32 + W32),
    tiles("syrk32/gate", "syrk 13x31 17x8 20x201 29x8 49x201 61x31 61x1001 97x1001", ["gcc14-native", "gcc15-znver3"], defs=F32),
    gram("gram_pair32/shapes", ["gcc14-native", "gcc15-znver3"], defs=F32),
    gram("gram_pair32/shapes-32byte", ["gcc14-native"], defs=F32 + W32),
    folds("fold/double", "double 101 1001 20011 100003 1000003"),
    folds("fold/float", "float 101 2003 40009 200003 2000003"),
    folds("fold/double-mem", "double kinds=sum,dot rounds=3 20000003", ["gcc15-native", "gcc15-znver3", "gcc14-native"]),
    folds("fold/float-mem", "float kinds=sum,dot rounds=3 40000003", ["gcc14-native"]),
    folds("scatter/rank2", "scatter2 1001 3001 rounds=3", NOZMM),
    folds("scatter/rank3", "scatter3 171 rounds=3", NOZMM),
]
