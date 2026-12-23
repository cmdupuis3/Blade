"""Exported functions that read module values: computed once before the first call, only ever read, kept with the library."""

import json
import re
import shutil
import subprocess
import sys
import threading
from pathlib import Path

import numpy as np
import pytest

import blade
from blade._compiler import compiler
from test_refusals import _CHILD

HERE = Path(__file__).parent
x = np.arange(1.0, 6.0)

CALLS = [
    ("fall", (2.0,)), ("twice_fall", (3.0,)), ("lookup", (7,)), ("element", (1, 3)), ("element", (3, 1)), ("read_total", ()),
    ("through_lambda", (3.0,)), ("read_path", (5,)), ("row_sum", (0,)), ("row_sum", (2,)), ("read_level", ()),
    ("read_tally", (1,)), ("read_tally", (2,)), ("read_doubled", (9,)), ("all_doubled", ()), ("weights", ()),
    ("scaled", (x,)), ("own_copy", (9.0,)), ("weights", ()), ("quotient_sum", ()), ("in_team", (3,)), ("imported", (1.5,)),
    ("imported_table", (6,)), ("ramp_from", (x,)), ("generic", (x,)),
]


@pytest.fixture(scope="module")
def values():
    return blade.load(HERE / "module_values.blade")


def counts(module):
    """(blocks the calls left, blocks the module's values hold)"""
    dll = module._library().dll
    return dll.blade_live_blocks(), dll.blade_module_blocks()


def child(code, *args):
    """Run in a process of its own: a failure that ends the process fails the test and not the run."""
    done = subprocess.run([sys.executable, "-c", code, *map(str, args)], cwd=HERE.parent, stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    return done.stdout


def test_each_call_answers_what_blade_run_prints(values, tmp_path):
    """The same calls as the last statements of the program."""
    def text(v):
        if isinstance(v, np.ndarray):
            return "[" + ", ".join(repr(float(c)) for c in v) + "]"
        return repr(v)
    shutil.copy(HERE / "module_values_lib.blade", tmp_path)
    program = tmp_path / "program.blade"
    lines = []
    for i, (name, args) in enumerate(CALLS):
        given = []
        for j, a in enumerate(args):
            if isinstance(a, np.ndarray):
                lines.append(f"let given_{i}_{j}: Array<Float64 like Idx<{len(a)}>> = {text(a)}")
                given.append(f"given_{i}_{j}")
            else:
                given.append(text(a))
        lines.append(f"let answer_{i} = {name}({', '.join(given)})")
    program.write_text((HERE / "module_values.blade").read_text() + "\n" + "\n".join(lines) + "\n")
    done = subprocess.run([str(compiler()), "run", str(program), "--print-form", "test"], capture_output=True, text=True)
    assert done.returncode == 0, done.stderr
    printed = dict(re.findall(r"^(answer_\d+) = (.*)$", done.stdout, re.M))
    assert len(printed) == len(CALLS)
    for i, (name, args) in enumerate(CALLS):
        np.testing.assert_allclose(getattr(values, name)(*args), json.loads(printed[f"answer_{i}"]), rtol=1e-14, err_msg=name)


def test_the_values_are_computed_once_and_kept(values):
    values.fall(1.0)
    live, kept = counts(values)
    assert live == 0 and kept > 0
    for _ in range(3):
        for name, args in CALLS[:-1]:           # the last is generic: a library of its own
            getattr(values, name)(*args)
    assert counts(values) == (0, kept)


def test_a_result_is_the_callers_own(values):
    w = values.weights()
    w[:] = -1.0
    np.testing.assert_array_equal(values.weights(), [1.0, 2.0, 3.0, 4.0])
    np.testing.assert_array_equal(values.own_copy(9.0), [9.0, 2.0, 3.0, 4.0])
    np.testing.assert_array_equal(values.weights(), [1.0, 2.0, 3.0, 4.0])


def test_the_manifest_names_them(values):
    assert values.exports["scaled"]["module_values"] == ["half_g", "w"]
    assert values.exports["imported"]["module_values"] == ["module_values_lib.scale", "module_values_lib.shift"]
    assert values.exports["reads_nothing"]["module_values"] == []


@pytest.mark.parametrize("name, value", [("set_tally", "tally"), ("set_level", "level"), ("fill_tally", "tally"), ("fill_through_callee", "tally"),
                                         ("through_setter", "tally")])
def test_an_export_may_only_read_them(values, name, value):
    assert f"may write the module value `{value}`" in values.skipped[name]
    with pytest.raises(blade.BladeError, match=rf"(?s)\[BL7001\].*`{value}`"):
        getattr(values, name)(1.0)


def test_a_write_that_may_reach_them(values):
    assert "not proved its own" in values.skipped["ramp_weighted"]


def test_a_write_to_other_storage_is_no_reason_to_refuse(values):
    a = np.zeros(3)
    assert values.put_first(a, 2.0) == 2.0 and a[0] == 2.0


def test_a_map_whose_input_changed_after_it(tmp_path):
    lib = blade.source("""
type I = Idx<3>
let mut a: Array<Float64 like I> = [1.0, 2.0, 3.0]
let d = method_for(a) <@> lambda(v) -> v * 2.0
function cell(k: Nat<I>) -> Float64 = d(k)
let first = cell(0)
a(0) = 9.0
function input(k: Nat<I>) -> Float64 = a(k)
""")
    assert "uncomputed module map `d`" in lib.skipped["cell"] and "|> compute" in lib.skipped["cell"]
    assert lib.input(0) == 9.0


def test_module_code_that_uses_a_store(tmp_path):
    table = tmp_path / "t.csv"
    table.write_text("1.5,2.0\n2.5,3.0\n")
    file = tmp_path / "store.blade"
    file.write_text(f"""
import csv as c
let store = c.load("{table.as_posix()}")
let cells = store.vars.data |> c.read
function first() -> Float64 = cells(0, 0)
function plain(v: Float64) -> Float64 = v + 1.0
""")
    lib = blade.load(file)
    assert "data store" in lib.skipped["first"]
    assert lib.plain(1.0) == 2.0


def test_a_library_that_reads_none_runs_nothing():
    lib = blade.source("""
let nothing: Int64 = 0
let bad = 1 / nothing
function f(v: Float64) -> Float64 = v + 1.0
""")
    assert lib.f(1.0) == 2.0 and counts(lib) == (0, 0)


def test_a_generic_function(values):
    @values.function
    def generic(row: blade.Array[blade.f64, "t"]) -> blade.f64: ...
    assert generic(x) == pytest.approx(15.0 * 9.81)


_THREADS = """
import sys, threading
import blade
lib = blade.load(sys.argv[1])
dll = lib._library().dll
together, answers = threading.Barrier(8), [None] * 8
before = dll.blade_module_blocks()
def work(k):
    together.wait()
    answers[k] = [lib.lookup(k) for _ in range(50)] + [lib.fall(1.0)]
threads = [threading.Thread(target=work, args=(k,)) for k in range(8)]
[t.start() for t in threads]
[t.join() for t in threads]
print(before, dll.blade_live_blocks(), dll.blade_module_blocks(), all(a == [k * 9.81] * 50 + [0.5 * 9.81] for k, a in enumerate(answers)))
"""


def test_eight_threads_make_the_first_call(values):
    """In a process of its own: here the library has run its statements already."""
    values.fall(1.0)
    before, live, kept, right = child(_THREADS, HERE / "module_values.blade").split()
    assert (before, live, right) == ("0", "0", "True") and int(kept) == counts(values)[1]


def test_a_map_the_module_leaves_uncomputed():
    """The first call that reads it computes it, and what that takes belongs to the module, not to the call."""
    lib = blade.load(HERE / "module_maps.blade")
    v = np.arange(100, dtype="int64")
    assert lib.whole_sum() == 15
    live, bare = counts(lib)
    assert live == 0
    assert lib.share(1) == 31
    np.testing.assert_array_equal(lib.team(v), v + 60)
    live, full = counts(lib)
    assert live == 0 and full > bare
    for _ in range(20):
        assert lib.share(1) == 31
        np.testing.assert_array_equal(lib.team(v), v + 60)
        for failing in (lambda: lib.broken_share(1), lambda: lib.broken_team(v)):
            with pytest.raises(blade.BladeError) as e:
                failing()
            assert e.value.code == "BL8013" and "module_maps.blade:" in e.value.where
    assert counts(lib) == (0, full)


_FAILING = _CHILD.split("\nlib =")[0] + """
lib = blade.source('''
let static size = 20000
let filler = method_for(0..size) <@> lambda(k) -> Float64(k) |> compute
let nothing: Int64 = 0
let bad = 1 / nothing
let after: Float64 = 2.0
function f(v: Float64) -> Float64 = v + after
function g(k: Int64) -> Float64 = filler(k)
function h(v: Float64) -> Float64 = v
''')
seen = set()
def failing(times):
    for i in range(times):
        for call in (lambda: lib.f(1.0), lambda: lib.g(1), lambda: lib.h(1.0)):
            try: call(); seen.add("no failure")
            except blade.BladeError as e: assert not isinstance(e, blade.BladeCompileError), e; seen.add(str(e))
failing(20)
before = committed()
failing(400)
dll = lib._own_library.dll
print(len(seen), "[BL8013]" in seen.copy().pop(), "inline.blade:5" in seen.pop(), dll.blade_live_blocks(), dll.blade_module_blocks(), committed() - before)
"""


def test_a_failing_module_statement_fails_every_call():
    """160 kB of `filler` per attempt would show."""
    kinds, coded, placed, live, kept, grown = child(_FAILING).split()
    assert (kinds, coded, placed, live, kept) == ("1", "True", "True", "0", "0")
    assert int(grown) < 4 * 2**20


_VECTORIZED = """
import blade
lib = blade.source('''
function sum_of_shares(d: Int64) -> Int64 = reduce(method_for(0..50) <@> lambda(v) -> Int64(v) / d, (+))
''')
broken = blade.source('''
let values = [3, 1, 0, 2]
let bad = reduce(method_for(values) <@> lambda(v) -> 6 / v, (+))
function total_of() -> Int32 = bad
''')
for call in (lambda: lib.sum_of_shares(0), broken.total_of):
    try: call(); print("no failure")
    except blade.BladeError as e: print(e.code)
print(lib.sum_of_shares(1))
"""


def test_a_failure_in_a_vectorized_loop():
    """Its `omp simd` form cannot let an exception out."""
    assert child(_VECTORIZED).split() == ["BL8013", "BL8013", "1225"]


def test_nothing_is_printed():
    out = child("import blade, sys; lib = blade.load(sys.argv[1]); lib.fall(1.0); sys.stdout.write('end')", HERE / "module_values.blade")
    assert out == "end"
