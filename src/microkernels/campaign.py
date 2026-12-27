#!/usr/bin/env python3
"""Build, check and time the prototypes in this folder. Standard library only.

    python3 campaign.py list
    python3 campaign.py build  [--jobs GLOB] [--builds a,b]    parallel
    python3 campaign.py check  [--jobs GLOB] [--builds a,b]    one run each, values checked, times are NOT evidence
    python3 campaign.py run --label L [--passes 5]             timed: one process at a time, pinned, builds interleaved
    python3 campaign.py report --label L                       medians per (job, arm, build)
    python3 campaign.py ingest --label L                       append the medians to bench/results/stats.csv

Jobs live in jobs_*.py. Each exports JOBS, a list of job(...). A parser turns a program's output into
row(arm, ns, per): nanoseconds per unit of work, so every number is a time and larger is slower.

BUILDS separate the CPU from the code generator. `gcc15-znver3` is the text the Zen 3 laptop runs, executed on this
CPU; `gcc15-native` is what Blade's flags (`-O3 -march=native -ffp-contract=fast`) give here; `*-zmm` adds
`-mprefer-vector-width=512`, which no Blade build passes.

Each job names the builds it needs; --builds replaces that list for every job.

Use a new label for each run. The first raw line records the job, build and pass plan.
Report and ingest require complete successful coverage, including matching rows on every pass.
Historical files without this manifest cannot establish completeness.

A lock (flock) covers the CPU: build and check take it shared, run takes it exclusive.
"""
import argparse, contextlib, csv, datetime, fcntl, fnmatch, glob, hashlib, importlib, json, os, platform, random
import math, re, statistics as st, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
OUT = Path(os.environ.get("MK_OUT", ROOT / "bench" / ".build" / "microkernels"))
TC = os.environ.get("MK_TOOLCHAIN", "")          # an env prefix with gcc 15.2 / clang 22.1.8; empty = PATH
CPU = int(os.environ.get("MK_CPU", "2"))

def _cc(kind, cpp):
    if kind == "gcc14": return ["g++" if cpp else "gcc"]
    if not TC: raise SystemExit("set MK_TOOLCHAIN to a prefix with gcc 15.2 and clang 22 (conda-forge: gxx_linux-64=15.2 "
                                "clangxx=22.1.8), or pass --builds gcc14-native,gcc14-znver3,gcc14-zmm for the g++ on PATH")
    if kind == "gcc15": return [f"{TC}/bin/x86_64-conda-linux-gnu-" + ("g++" if cpp else "gcc")]
    if kind == "clang22": return [f"{TC}/bin/" + ("clang++" if cpp else "clang")]
    raise SystemExit(f"unknown compiler {kind}")

TARGET = {"native": ["-march=native"], "znver3": ["-march=znver3"],
          "zmm": ["-march=native", "-mprefer-vector-width=512"]}
BUILDS = [f"{c}-{t}" for c in ("gcc15", "clang22", "gcc14") for t in ("native", "znver3", "zmm")]
DEFAULT_BUILDS = ["gcc15-native", "gcc15-znver3", "gcc15-zmm", "clang22-native"]

def job(name, src, parse, args=(), defs=(), builds=None, expect=None, refuse=None, libs=(), timeout=120, env=None):
    """name: '<kernel>/<shape>'. expect / refuse: regexes the output must / must not match, checked on EVERY run."""
    return dict(name=name, src=src, parse=parse, args=[str(a) for a in args], defs=list(defs),
                builds=list(builds or DEFAULT_BUILDS), expect=expect, refuse=refuse, libs=list(libs),
                timeout=timeout, env=dict(env or {}))

def row(arm, ns, per, **extra):
    """ns: nanoseconds per `per` (run, cell, mac, elem, solve, byte, flop). extra: bits=..., note=..., sub='n=61'."""
    return dict(arm=arm, ns=float(ns), per=per, **extra)

def load(pat, builds):
    sys.path.insert(0, str(HERE)); sys.modules.setdefault("campaign", sys.modules["__main__"])
    js = []
    for f in sorted(HERE.glob("jobs_*.py")):
        js += importlib.import_module(f.stem).JOBS
    names = [j["name"] for j in js]
    assert len(names) == len(set(names)), "duplicate job name"
    js = [j for j in js if any(fnmatch.fnmatch(j["name"], p) for p in pat.split(","))]
    if builds:
        js = [dict(j, builds=builds.split(",")) for j in js]
    return [j for j in js if j["builds"]]

@contextlib.contextmanager
def cpu_lock(exclusive):
    OUT.mkdir(parents=True, exist_ok=True)
    with open(OUT / "cpu.lock", "w") as f:
        fcntl.flock(f, fcntl.LOCK_EX if exclusive else fcntl.LOCK_SH); yield

def cmdline(j, b):
    cc, tgt = b.split("-", 1); src = HERE / j["src"]; cpp = src.suffix == ".cpp"
    c = _cc(cc, cpp) + ["-O3", *TARGET[tgt], "-ffp-contract=fast", *(["-std=c++17"] if cpp else []),
                        *j["defs"], f"-I{ROOT/'src'/'cpp'}"]
    key = hashlib.sha256(json.dumps([c, str(src)]).encode() + b"".join(
        p.read_bytes() for p in [src, *sorted(HERE.glob("*.h")), *sorted((ROOT/"src"/"cpp").glob("blade_*.h*"))]
    )).hexdigest()[:16]
    exe = OUT / "bin" / f"{src.stem}-{b}-{key}"
    link = ["-static-libgcc"] + (["-static-libstdc++"] if cpp else []) + j["libs"] + ["-lm"]
    return c + ["-o", str(exe), str(src)] + link, exe

def build(js, workers=4):
    (OUT / "bin").mkdir(parents=True, exist_ok=True)
    todo = {}
    for j in js:
        for b in j["builds"]:
            c, exe = cmdline(j, b)
            if not exe.exists(): todo[str(exe)] = c
    def one(kv):
        exe, c = kv; tmp = exe + f".{os.getpid()}.tmp"
        c = [tmp if x == exe else x for x in c]
        p = subprocess.run(["nice", *c], capture_output=True, text=True)
        if p.returncode: return f"BUILD FAIL {' '.join(c)}\n{p.stderr[:1500]}"
        os.replace(tmp, exe)
    with ThreadPoolExecutor(workers) as ex: bad = [r for r in ex.map(one, todo.items()) if r]
    for r in bad: print(r)
    print(f"built {len(todo) - len(bad)}, failed {len(bad)}")
    return not bad

def once(j, b):
    _, exe = cmdline(j, b)
    p = subprocess.run(["taskset", "-c", str(CPU), str(exe), *j["args"]], capture_output=True, text=True,
                       timeout=j["timeout"], env={**os.environ, **j["env"]})
    out = p.stdout
    if p.returncode != 0: raise RuntimeError(f"exit {p.returncode}: {p.stderr[-500:]}")
    if j["expect"] and not re.search(j["expect"], out): raise RuntimeError(f"expected /{j['expect']}/ in output")
    if j["refuse"] and re.search(j["refuse"], out): raise RuntimeError(f"refused output: {re.search(j['refuse'], out).group(0)}")
    rows = j["parse"](out)
    if not rows: raise RuntimeError("parser returned no rows")
    if any(not math.isfinite(r["ns"]) or r["ns"] <= 0 for r in rows):
        raise RuntimeError("nonpositive or nonfinite timing")
    return rows, out

def steal():
    v = open("/proc/stat").readline().split()[1:]; return int(v[7]), sum(map(int, v))

CLOCK_SRC = '#include <stdio.h>\n#include "mk_port.h"\nint main(void){printf("%.6g\\n", mk_clock_hz());}\n'
def clock():
    exe = OUT / "bin" / "clock"
    if not exe.exists():
        c = OUT / "clock.c"; c.write_text(CLOCK_SRC)
        subprocess.run(["gcc", "-O2", f"-I{HERE}", "-o", exe, c], check=True)
    return float(subprocess.run(["taskset", "-c", str(CPU), exe], capture_output=True, text=True, check=True).stdout)

def cmd_check(a, js):
    with cpu_lock(False):
        if not build(js): return 1
        def one(jb):
            j, b = jb; t = time.time()
            try: rows, _ = once(j, b); return j, b, rows, None, time.time() - t
            except Exception as e: return j, b, [], repr(e), time.time() - t
        bad = 0; tot = 0.0
        with ThreadPoolExecutor(3) as ex:
            for j, b, rows, err, dt in ex.map(one, [(j, b) for j in js for b in j["builds"]]):
                bad += bool(err); tot += dt
                print(f"{'FAIL' if err else 'ok  '} {j['name']:44s} {b:15s} {dt:6.1f}s {len(rows)} rows {err or ''}")
                if a.verbose:
                    for r in rows: print("      ", r)
        print(f"TOTAL {bad} failed; one pass is about {tot:.0f} s of process time")
        return bad > 0

def cmd_run(a, js):
    if a.passes < 1 or not js:
        raise ValueError("select at least one job and one pass")
    with cpu_lock(False):
        if not build(js): return 1
    raw = OUT / f"raw-{a.label}.jsonl"
    # Exclusive create: reusing a label would merge two independent campaigns.
    with cpu_lock(True), open(raw, "x") as f:
        f.write(json.dumps(dict(passes=a.passes, jobs={j["name"]: j["builds"] for j in js})) + "\n")
        f.flush()
        done = failed = 0
        for p in range(a.passes):
            order = js[:]; random.Random(p).shuffle(order); t0 = time.time()
            for j in order:
                bs = j["builds"][p % len(j["builds"]):] + j["builds"][:p % len(j["builds"])]
                for b in bs:
                    err = hz = hz2 = fraction = load_avg = None
                    rows = []; out = ""
                    try:
                        s0 = steal(); hz = clock()
                        rows, out = once(j, b)
                        hz2 = clock(); s1 = steal()
                        fraction = (s1[0]-s0[0]) / max(1, s1[1]-s0[1])
                        load_avg = os.getloadavg()[0]
                    except Exception as e:
                        err = repr(e)
                        failed += 1
                    f.write(json.dumps(dict(t=time.time(), pass_=p, job=j["name"], build=b, hz=hz, hz2=hz2,
                        steal=fraction, load=load_avg, rows=rows, err=err, out=out)) + "\n")
                    f.flush(); done += 1
                    if err: print("FAIL", j["name"], b, err, flush=True)
            print(f"pass {p}: {time.time()-t0:.0f} s, {done} processes", flush=True)

    if failed:
        print(f"FAILED: {failed} of {done} processes")
        return 1
    collect(a.label)  # also reject a parser that silently dropped a row in one pass
    return 0


def collect(label):
    """Require the complete recorded plan, even for a filtered report."""
    d = {}
    with open(OUT / f"raw-{label}.jsonl") as f:
        plan = json.loads(next(f))
        if not plan.get("jobs") or plan.get("passes", 0) < 1:
            raise ValueError("incomplete campaign: no coverage manifest")
        pending = {(j, b, i) for j, builds in plan["jobs"].items() for b in builds for i in range(plan["passes"])}
        columns = {}
        for line in f:
            r = json.loads(line)
            key = (r["job"], r["build"], r["pass_"])
            if key not in pending or r["err"] or not r["rows"]:
                raise ValueError(f"incomplete campaign: failed, duplicate or unexpected process {key}: {r['err']}")
            pending.remove(key)
            arms = {(x.get("sub", ""), x["per"], x["arm"]) for x in r["rows"]}
            if len(arms) != len(r["rows"]) or columns.setdefault(key[:2], arms) != arms:
                raise ValueError(f"incomplete campaign: inconsistent arms for {key}")
            for x in r["rows"]:
                k = (r["job"], x.get("sub", ""), x["per"], x["arm"], r["build"])
                d.setdefault(k, []).append((x["ns"], (r["hz"] + r["hz2"]) / 2, x.get("bits", ""), x.get("note", ""), r["steal"]))
        if pending or not d:
            raise ValueError(f"incomplete campaign: {len(pending)} missing processes")
    return d


def outcome(v):
    # Show every distinct measured result, including pass-to-pass disagreements.
    return "; ".join(dict.fromkeys(" ".join(filter(None, row[2:4])) for row in v))


def cmd_report(a, js):
    want = {j["name"] for j in js}; d = collect(a.label); last = None
    for (jn, sub, per, arm, b), v in d.items():
        if jn not in want: continue
        if (jn, sub) != last: print(f"\n## {jn} {sub}"); last = (jn, sub)
        ns = [x[0] for x in v]; m = st.median(ns); cy = st.median(x[0] * x[1] * 1e-9 for x in v)
        print(f"  {arm:34s} {b:15s} {m:14.5g} ns/{per:5s} {cy:12.5g} cyc  min {min(ns):.5g} max/min {max(ns)/min(ns):.2f} n={len(v)} {outcome(v)}")

def cmd_ingest(a, js):
    sys.path.insert(0, str(ROOT / "bench" / "harness")); import stats
    sha = subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], capture_output=True, text=True, cwd=HERE).stdout.strip()
    host = platform.node(); now = datetime.datetime.now().isoformat(timespec="seconds"); rows = []
    for (jn, sub, per, arm, b), v in collect(a.label).items():
        s = sorted(x[0] * 1e-9 for x in v); q = st.quantiles(s, n=4) if len(s) > 1 else [s[0]] * 3
        cy = st.median(x[0] * x[1] * 1e-9 for x in v); kern, _, shape = jn.partition("/")
        rows.append({**dict.fromkeys(stats.COLUMNS, ""), "session": now, "label": a.label, "bundle": f"microkernels/{a.label}",
            "host": host, "git_sha": sha, "harness": "mk2", "block_class": "live", "mode": "bench", "size_mode": "full", "kernel": f"mk:{kern}",
            "group": "microkernel", "regime": f"serial-{b}", "size": " ".join(x for x in (shape, sub) if x) + f" per {per}",
            "arm": arm, "lane": b, "status": "ok", "n": len(s), "min_s": f"{s[0]:.6g}", "median_s": f"{st.median(s):.6g}",
            "q1_s": f"{q[0]:.6g}", "q3_s": f"{q[2]:.6g}", "iqr_s": f"{q[2]-q[0]:.3g}", "mean_s": f"{st.mean(s):.6g}",
            "max_s": f"{s[-1]:.6g}", "rounds": len(s), "parallelism": "serial",
            "note": f"seconds per {per}; {cy:.4g} cycles" + (f"; {outcome(v)}" if outcome(v) else "")})
    with open(stats.CSV, newline="") as f:
        rd = csv.DictReader(f); have = {tuple(r[k] for k in stats.KEY) for r in rd}
    new = [r for r in rows if tuple(r[k] for k in stats.KEY) not in have]
    with open(stats.CSV, "a", newline="") as f:
        csv.DictWriter(f, stats.COLUMNS, lineterminator="\n").writerows(new)
    print(f"{len(new)} rows appended, {len(rows) - len(new)} already there")

if __name__ == "__main__":
    ap = argparse.ArgumentParser(); ap.add_argument("verb", choices=["list", "build", "check", "run", "report", "ingest"])
    ap.add_argument("--jobs", default="*"); ap.add_argument("--builds"); ap.add_argument("--label", default="scratch")
    ap.add_argument("--passes", type=int, default=5); ap.add_argument("-v", "--verbose", action="store_true")
    a = ap.parse_args(); js = load(a.jobs, a.builds)
    if a.verb == "list":
        for j in js: print(j["name"], j["src"], " ".join(j["defs"] + j["args"]), ",".join(j["builds"]))
        sys.exit(0)
    if a.verb == "build":
        with cpu_lock(False): sys.exit(not build(js))
    try:
        sys.exit({"check": cmd_check, "run": cmd_run, "report": cmd_report, "ingest": cmd_ingest}[a.verb](a, js) or 0)
    except (ValueError, OSError, StopIteration) as ex:
        sys.exit(f"campaign failed: {ex or 'no records'}")
