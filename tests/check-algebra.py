"""Run from the checkout with python tests/check-algebra.py after a Release build.

Policy-dependent answers cannot share corpus pins. Keep the compiler's
ordinary gates and tolerances intact and exercise the real CLI separately.
"""
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
BLADE = ROOT / "bin" / "Release" / "net10.0" / "Blade.dll"
env = os.environ.copy()
for name in ("BLADE_FP_REPRO", "BLADE_FP_REASSOC", "BLADE_FP_CONTRACT",
             "BLADE_ALGEBRA", "BLADE_LLVM", "BLADE_PRINT_BITS", "BLADE_PRINT"):
    env.pop(name, None)


def invoke(verb, source, *, fails=False, **settings):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "algebra.blade"
        path.write_text(source, encoding="utf-8")
        args = ["dotnet", str(BLADE), verb, str(path)]
        if verb == "run":
            args += ["--print-form", "test"]
        result = subprocess.run(args, cwd=ROOT, env={**env, **settings}, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf-8", errors="replace", timeout=120)
        if (result.returncode != 0) != fails:
            raise AssertionError(result.stdout)
        return result.stdout


def expect(output, *values):
    for value in values:
        if value not in output:
            raise AssertionError(f"missing {value!r} in {output}")


def integer_oracle():
    # Exhaust every ordered pair on a small integer grid with an independent
    # unbounded integer reference. Mixed, odd, even and factored forms share
    # the same stored array but keep independent consumers and seeds.
    values = list(range(-3, 4))
    source = f"""type I = Idx<{len(values)}>
let data: Array<Int64 like I> = {values}
let m = method_for(data, data) <@> lambda(a,b) where anticomm(a,b) -> a-b |> compute
"""
    expected = []
    for i, (expression, oracle) in enumerate([
        ("z*z*z + 3*z*z - 5*z + 7", lambda z: z**3 + 3*z*z - 5*z + 7),
        ("z*z*z - z", lambda z: z**3 - z),
        ("(z+3)*(z-3)", lambda z: (z+3)*(z-3)),
        ("z*z - (z*z*z + z)", lambda z: z*z - (z**3 + z)),
        ("(z+1)*(z+2) + z*z", lambda z: (z+1)*(z+2) + z*z),
    ]):
        body = expression.replace("z", "m(i,j)")
        source += f"""let s{i} = reduce(method_for(range<I>) <@> lambda(i) ->
    reduce(method_for(range<I>) <@> lambda(j) -> {body}, (+)), (+), 13)
"""
        expected.append(13 + sum(oracle(a-b) for a in values for b in values))
    for mode in ("off", "fast", "thorough"):
        output = invoke("run", source, BLADE_ALGEBRA=mode)
        for i, value in enumerate(expected):
            if not re.search(rf"(?m)^s{i} = {value}$", output):
                raise AssertionError(output)


def main():
    integer_oracle()
    scalar = """let xs: Array<Float64 like Idx<2>> = [1.0, 3.0]
let accurate = method_for(xs) <@> lambda(x) -> (x + 1.0e16) - 1.0e16 |> algebra |> compute
let plain = method_for(xs) <@> lambda(x) -> (x + 1.0e16) - 1.0e16 |> compute
"""
    strict = dict(BLADE_FP_REPRO="1", BLADE_FP_CONTRACT="off")
    for mode in ("off", "fast", "thorough"):
        expect(invoke("run", scalar, BLADE_ALGEBRA=mode),
               "accurate = [1.0, 3.0]", "plain = [0.0, 4.0]")
    expect(invoke("run", scalar, **strict), "accurate = [0.0, 4.0]")
    expect(invoke("plan", scalar, **strict), "reproducible evaluation")
    expect(invoke("plan", scalar.replace("1.0, 3.0", "1.0e308, 3.0")),
           "finite integral range not proven")
    expect(invoke("plan", scalar.replace("1.0, 3.0", "1.0e-308, 3.0")),
           "finite integral range not proven")
    # Different consumers of the same deferred lambda may have different
    # concrete kernel ids. Reuse the proof only after alpha-renaming.
    repeated = (ROOT / "tests/corpus/algebra/001_scalar.blade").read_text()
    expect(invoke("plan", repeated), "reused region")
    mixed = (ROOT / "tests/corpus/algebra/005_mixed.blade").read_text()
    expect(invoke("plan", mixed, BLADE_COMPACT_ROW_CLASSES="0"),
           "projection checked", "even kernel", "one accumulator")
    if "projection checked" in invoke("plan", mixed, **strict):
        raise AssertionError("repro admitted an orbit reassociation")
    mutation = scalar.replace("let accurate", "xs(0) = 1.0e308\nlet accurate")
    expect(invoke("plan", mutation), "finite integral range not proven")
    large = mixed.replace("Idx<3>", "Idx<2>").replace("[0.0, 1.0, 2.0]",
                                                        "[0.0, 18014398509481984.0]")
    # Two diagonal and two off-diagonal constants plus the outer seed.
    expected = float(2 * (2**54)**2 + 8 + 7)
    for settings in ({}, {"BLADE_ORBIT_FOLD": "off"}, {"BLADE_LLVM": "1"}):
        output = invoke("run", large, **settings)
        match = re.search(r"(?m)^mixed = (\S+)", output)
        if not match or abs(float(match[1]) / expected - 1) > 1e-12:
            raise AssertionError(output)
    product = (ROOT / "tests/corpus/algebra/007_product.blade").read_text()
    # The corpus harness separately pins BL4004. plan prints decisions only.
    expect(invoke("plan", product), "Advice only", "Source axes retained")
    # The cap is independent of floating-point policy. Cross the degree
    # ceiling with a small AST and keep an unrelated explicit map cheap.
    medium = " * ".join(["x"] * 20)
    small = "let data = [1, 2]\nlet v = method_for(data) <@> lambda(x) -> " + medium + " + x - x |> compute"
    expect(invoke("plan", small), "partial")
    # An unmarked integer cell is analysed and left alone: the compiled lanes
    # fold it. The same map, marked, is rewritten.
    expect(invoke("plan", small, BLADE_ALGEBRA="thorough"), "thorough", "left to the compiled lanes")
    expect(invoke("plan", small.replace(" |> compute", " |> algebra |> compute")),
           "explicit", "scalar ring identity")
    chain = " * ".join(["x"] * 129)
    heavy = "let data = [1, 2]\nlet v = method_for(data) <@> lambda(x) -> " + chain
    expect(invoke("plan", heavy + " |> compute\n" + scalar), "partial", "scalar ring identity")
    expect(invoke("check", heavy + " |> algebra |> compute", fails=True), "BL7001", "limit")
    print("Scoped algebra policy checks passed")


if __name__ == "__main__":
    main()
