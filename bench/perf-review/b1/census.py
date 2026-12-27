#!/usr/bin/env python3
"""census.py build|check|time <workdir> [-s s,l] [-a arms] [names...]
build: writes and compiles every arm (run it on the shared cores). check: runs each once, compares checksums.
time: the medians of 7 alternated rounds (run it under perf-time). Arms: see ARMS."""
import sys, os, subprocess, re, statistics, argparse, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE); import idioms
TC = "/home/user/perf/tc"
BLADE = os.environ.get("PERF_BLADE", os.path.join(HERE, "../../../bin/Release/net10.0/Blade"))
G = "-O3 -march=native -ffp-contract=fast -fno-math-errno -fno-trapping-math"
RP = f"-Wl,-rpath,{TC}/gnu/lib"
ARMS = {
 "cpp":   None, "llvm": None,
 "gcc16": f"{TC}/gnu/bin/gcc -std=gnu17 {G} -fcx-limited-range {{s}}.c -o {{o}} {RP} -lm",
 "clang": f"clang -std=gnu17 {G} -fcx-limited-range {{s}}.c -o {{o}} -lm",
 "mvec":  f"gcc -std=gnu17 {G} -fopenmp-simd -DMVEC -fcx-limited-range {{s}}.c -o {{o}} -lmvec -lm",
 "gfort": f"{TC}/fbin/gfortran {G} -fcx-limited-range -ffree-line-length-none {{s}}.f90 -J {{o}}.d -o {{o}} {RP}",
 "ifxp":  f"{TC}/fbin/ifx -O3 -xHost -fp-model precise -mllvm -fp-contract=fast -module {{o}}.d {{s}}.f90 -o {{o}} -Wl,-rpath,{TC}/intel/lib",
 "ifx":   f"{TC}/fbin/ifx -O3 -xHost -module {{o}}.d {{s}}.f90 -o {{o}} -Wl,-rpath,{TC}/intel/lib",
}
ap = argparse.ArgumentParser(); ap.add_argument("verb"); ap.add_argument("dir"); ap.add_argument("-s", default="s,l")
ap.add_argument("-a", default=",".join(ARMS)); ap.add_argument("-n", type=int, default=7); ap.add_argument("names", nargs="*"); A = ap.parse_args()
arms = A.a.split(","); sizes = A.s.split(","); names = A.names or list(idioms.I)
D = os.path.abspath(A.dir); os.makedirs(D, exist_ok=True)
def exe(n, s, a): return f"{D}/{n}_{s}.{a}"
def run(p):
    r = subprocess.run([p], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    m = re.findall(r"completed in ([0-9.eE+-]+)s", r.stdout); c = re.findall(r"checksum = *([-0-9.eE+]+)", r.stdout)
    if r.returncode or not m or not c: return None, r.stdout[-300:]
    return float(m[-1]), float(c[-1])
if A.verb == "build":
    for n in names:
        for s in sizes:
            idioms.write(D, n, s)
            for a in arms:
                o = exe(n, s, a); src = f"{D}/{n}_{s}"
                if os.path.exists(o): os.remove(o)
                if ARMS[a] is None:
                    env = dict(os.environ); env["BLADE_OMP_THREADS"] = "1"
                    if a == "llvm": env["BLADE_LLVM"] = "1"; env.setdefault("BLADE_LLVM_CLANG", "/usr/bin/clang")
                    r = subprocess.run([BLADE, "compile", src + ".blade", "-o", o, "--print", "checksum"], env=env, capture_output=True, text=True)
                    t = r.stdout + r.stderr
                    if a == "llvm" and "refused" in t:
                        print(f"{n}_{s} llvm: " + re.findall(r".*refused.*", t)[0][:200]); 
                        if os.path.exists(o): os.remove(o)
                        continue
                else:
                    os.makedirs(o + ".d", exist_ok=True)
                    r = subprocess.run(ARMS[a].format(s=src, o=o), shell=True, capture_output=True, text=True)
                if not os.path.exists(o): print(f"{n}_{s} {a}: BUILD FAILED\n" + "\n".join(l for l in (r.stdout + r.stderr).splitlines() if "rror" in l)[:700])
elif A.verb == "check":
    for n in names:
        for s in sizes:
            vals = {a: run(exe(n, s, a)) for a in arms if os.path.exists(exe(n, s, a))}
            ref = next((v[1] for v in vals.values() if v[0] is not None), None)
            for a, (t, c) in vals.items():
                tol = 1e-4 if ("4_" in n or n.startswith("z8")) and n != "i4_axpy" else 1e-11
                if t is None: print(f"{n}_{s} {a}: RUN FAILED {c}")
                elif abs(c - ref) > tol * max(1, abs(ref)): print(f"{n}_{s} {a}: checksum {c!r} against {ref!r}")
else:
    rows = {}
    for n in names:
        for s in sizes:
            have = [a for a in arms if os.path.exists(exe(n, s, a))]; T = {a: [] for a in have}
            for r in range(A.n + 1):
                for a in (have if r % 2 else have[::-1]):
                    t, _ = run(exe(n, s, a))
                    if r and t is not None: T[a].append(t)
            cells = idioms.SIZES[s] * idioms.reps_for(idioms.SIZES[s], idioms.I[n][4])
            rows[f"{n}_{s}"] = {a: (statistics.median(v) * 1e9 / cells, (max(v) - min(v)) / statistics.median(v)) for a, v in T.items() if v}
            print(f"{n+'_'+s:14s}" + "".join(f"  {a} {rows[n+'_'+s][a][0]:7.3f}" if a in rows[n+'_'+s] else f"  {a}       -" for a in arms), flush=True)
    f = f"{D}/times.json"; old = json.load(open(f)) if os.path.exists(f) else {}
    for k, v in rows.items(): old.setdefault(k, {}).update(v)
    json.dump(old, open(f, "w"), indent=1)
