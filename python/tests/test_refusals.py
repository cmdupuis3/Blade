"""What the boundary refuses, and that a failure is an exception the caller can go on from."""

import pickle
import subprocess
import sys
import threading
from pathlib import Path

import numpy as np
import pytest

import blade

x = np.arange(1.0, 6.0)


def refused(code, *parts):
    return pytest.raises(blade.BladeError, match=r"(?s)" + ".*".join([rf"\[{code}\]", *parts]))


def test_types_are_never_converted(lib):
    with pytest.raises(TypeError, match=r"write 2\.0"):
        lib.axpy(2, x, x)
    with pytest.raises(TypeError, match=r"astype\('float64'\)"):
        lib.axpy(2.0, x.astype("float32"), x)
    with pytest.raises(TypeError, match="big|>f8|float64 array"):
        lib.axpy(2.0, x.astype(">f8"), x)
    with pytest.raises(TypeError, match="int64 scalar, not bool"):
        lib.shifted(True)
    with pytest.raises(TypeError, match="int64 scalar, not float"):
        lib.shifted(1.0)
    with pytest.raises(TypeError, match="bool scalar, not int"):
        lib.negate(1)
    with pytest.raises(OverflowError):
        lib.shifted(2**63)
    with pytest.raises(OverflowError):
        lib.half(1e300)


def test_containers(lib):
    with pytest.raises(TypeError, match="numpy.ndarray"):
        lib.same([1.0, 2.0])
    with pytest.raises(TypeError, match="masked"):
        lib.same(np.ma.masked_array(x, mask=[0, 1, 0, 0, 0]))
    with pytest.raises(TypeError, match="1 axes"):
        lib.same(np.ones((2, 2)))
    with pytest.raises(TypeError, match="takes 3 arguments"):
        lib.axpy(1.0, x)


def test_extents(lib):
    with refused("BL8011", "Station", "5", "`x`", "3", "`y`"):
        lib.axpy(1.0, x, x[:3])
    with refused("BL8011", "`x`", "extent 5", "extent is 4"):
        lib.four(x)


@pytest.mark.parametrize("bad", [np.nan, np.inf, -np.inf])
def test_missing_values(lib, bad):
    y = x.copy()
    y[3] = bad
    with refused("BL8015", "`y`", r"\[3\]"):
        lib.axpy(1.0, x, y)
    with refused("BL8015"):
        lib.half(bad)
    unchecked = blade.load(Path(__file__).parent / "boundary.blade", check_missing=False)
    np.testing.assert_array_equal(unchecked.same(y), y)


def test_index_arguments(lib):
    assert lib.at(x, 4) == 5.0
    for k in (5, -1):
        with refused("BL8006", "`k`", str(k)):
            lib.at(x, k)


def test_written_arguments(lib):
    y = x.copy()
    assert lib.bump(y, 1.0) is y and y[0] == 2.0
    frozen = x.copy()
    frozen.flags.writeable = False
    with pytest.raises(ValueError, match="read-only"):
        lib.bump(frozen, 1.0)
    with pytest.raises(ValueError, match="contiguous"):
        lib.bump(np.arange(10.0)[::2], 1.0)


def test_a_failure_says_where(lib):
    with pytest.raises(blade.BladeError) as e:
        lib.idiv(1, 0)
    assert e.value.code == "BL8013" and e.value.trace == ("idiv",)
    assert "boundary.blade:" in e.value.where
    again = pickle.loads(pickle.dumps(e.value))
    assert str(again) == str(e.value) and again.where == e.value.where
    assert lib.idiv(7, 2) == 3


def test_a_function_that_reads_a_module_value(lib):
    assert lib.fall(1.0) == 0.5 * 9.81
    assert "fall" not in lib.skipped and "cov" in lib.exports


def test_unknown_function(lib):
    with pytest.raises(blade.BladeCompileError, match="nothing_here"):
        lib.nothing_here(1.0)


def test_program_that_does_not_compile():
    with pytest.raises(blade.BladeCompileError) as e:
        blade.source("function f(x: Float64) -> Float64 = x * 2\n").f(1.0)
    assert e.value.code == "BL3020" and "x * 2" in str(e.value)


def test_threads(lib):
    wrong = []

    def work(k):
        for _ in range(200):
            if k % 2:
                try:
                    lib.idiv(k, 0)
                    wrong.append("no failure")
                except blade.BladeError as e:
                    if e.code != "BL8013":
                        wrong.append(e.code)
            elif lib.idiv(k * 10, 10) != k:
                wrong.append("value")

    threads = [threading.Thread(target=work, args=(k,)) for k in range(8)]
    [t.start() for t in threads]
    [t.join() for t in threads]
    assert not wrong


_CHILD = """
import ctypes, sys
import numpy as np
import blade

def committed():
    if sys.platform != "win32":
        import resource
        return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
    class Counters(ctypes.Structure):
        _fields_ = [("cb", ctypes.c_uint32), ("faults", ctypes.c_uint32)] + [(n, ctypes.c_size_t) for n in
                    ("peak_ws", "ws", "a", "b", "c", "d", "pagefile", "peak_pagefile")]
    c = Counters(); c.cb = ctypes.sizeof(c)
    k = ctypes.WinDLL("kernel32"); k.GetCurrentProcess.restype = ctypes.c_void_p
    k.K32GetProcessMemoryInfo.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32]
    assert k.K32GetProcessMemoryInfo(k.GetCurrentProcess(), ctypes.byref(c), c.cb)
    return c.pagefile

lib = blade.load(sys.argv[1])
k = np.arange(20000); x = np.ones((40, 50)); y = x.copy(); y[1, 1] = np.nan
def failing(times):
    seen = 0
    for i in range(times):
        for call in (lambda: lib.pardiv(k, 0), lambda: lib.idiv(1, 0), lambda: lib.cov(y), lambda: lib.cov(x[:, :0]), lambda: lib.at(x[0], 99)):
            try: call()
            except blade.BladeError: seen += 1
        lib.cov(x); lib.pardiv(k, 3)
    return seen
failing(100)
before = committed()
seen = failing(2000)
print(seen, committed() - before, lib._own_library.dll.blade_live_blocks())
"""


def test_ten_thousand_failures_leave_nothing_behind(lib):
    """In a child, so that a failure that ends the process fails this test and not the run. 160 kB per call would show."""
    done = subprocess.run([sys.executable, "-c", _CHILD, str(Path(__file__).parent / "boundary.blade")],
                          cwd=Path(__file__).parents[1], stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    seen, grown, live = map(int, done.stdout.split())
    assert seen == 10000 and live == 0
    assert grown < 8 * 2**20, f"{grown} bytes"


_KEPT_BLOCKS = """
import numpy as np
import blade

lib = blade.source("type Station = Idx<n>\\n"
                   "function smooth(x: Array<Float64 like Station>) -> Float64 = {\\n"
                   "    let t = (method_for(x) <@> lambda(v) -> v * 2.0) |> compute\\n"
                   "    let u = (method_for(t) <@> lambda(v) -> v + 1.0) |> compute\\n"
                   "    reduce(u, (+)) + reduce(t, (+))\\n"
                   "}\\n"
                   "function doubled(x: Array<Float64 like Station>) = {\\n"
                   "    let t = (method_for(x) <@> lambda(v) -> v * 2.0) |> compute\\n"
                   "    (method_for(t) <@> lambda(v) -> v + 1.0) |> compute\\n"
                   "}\\n")
wrong, held = 0, []
for i in range(3000):
    x = np.arange(300 + (i % 7) * 100, dtype=float) + i
    wrong += lib.smooth(x) != float((2 * x + 1).sum() + (2 * x).sum())
    held = held[-5:] + [(lib.doubled(x), 2 * x + 1)]
    wrong += not all(np.array_equal(got, want) for got, want in held)
    wrong += lib._library().dll.blade_live_blocks() != 0
print(wrong)
"""


def test_blocks_the_runtime_keeps_between_calls():
    """A temporary of 2 to 8 kB is freed inside its call, and the runtime keeps such a block for the next call to
    use. It has left the call's ledger by then, or the end of the call would free it a second time. In a child,
    since that ends the process."""
    done = subprocess.run([sys.executable, "-c", _KEPT_BLOCKS], cwd=Path(__file__).parents[1], stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    assert done.stdout.split() == ["0"]


_HANDED_UP = """
import numpy as np
import blade

lib = blade.source("type Station = Idx<n>\\n"
                   "type Row = Array<Float64 like Station>\\n"
                   "function descend(j: Int64, x: Row) -> Row = if j <= 0 then x else descend(j - 1, x * 2.0 |> compute)\\n"
                   "function largest(x: Array<Int64 like Station>, d: Int64) -> Float64 =\\n"
                   "    reduce(method_for(x) <@> lambda(a) -> Float64(a / d), max, -1.0)\\n")
wrong = 0
for i in range(2000):
    x = np.arange(3 + i % 400, dtype=float) + i
    wrong += not np.array_equal(lib.descend(i % 4, x), x * 2.0 ** (i % 4))
    wrong += lib._library().dll.blade_live_blocks() != 0
n = np.arange(1, 1001)
wrong += lib.largest(n, 7) != 142.0
try:
    lib.largest(n, 0)
    wrong += 1
except blade.BladeError as error:
    wrong += error.code != "BL8013"
wrong += lib._library().dll.blade_live_blocks() != 0
print(wrong)
"""


def test_results_handed_up_and_terms_that_fail_in_a_max():
    """`descend` cannot say by a rule whose array it returns, so it takes a hidden last argument, the holder of its
    caller's: here the entry point's. A term of a `max` fold that divides by zero leaves the fold's vector loop as an
    exception. In a child, since a mistake in either ends the process."""
    done = subprocess.run([sys.executable, "-c", _HANDED_UP], cwd=Path(__file__).parents[1], stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    assert done.stdout.split() == ["0"]
