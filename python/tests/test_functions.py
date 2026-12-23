"""@module.function: names and types given in Python, one build per combination of types."""


from pathlib import Path

import numpy as np
import pytest

import blade
from blade import Array, Mut, Type, f32, f64

rng = np.random.default_rng(11)
a, b = rng.normal(size=(5, 30)), rng.normal(size=(5, 30))


def test_generic_function_with_named_axes(lib):
    @lib.function
    def cross(x: Array[f64, "station", "time"], y: Array[f64, "station", "time"]) -> Array[f64, "station", "station"]:
        """Covariances of every row of x with every row of y."""

    want = (a - a.mean(1, keepdims=True)) @ (b - b.mean(1, keepdims=True)).T / 30
    np.testing.assert_allclose(cross(a, b), want, rtol=1e-10, atol=1e-14)
    np.testing.assert_allclose(cross(y=b, x=a), want, rtol=1e-10, atol=1e-14)
    assert cross.__name__ == "cross" and cross.__doc__.startswith("Covariances")
    with pytest.raises(blade.BladeError, match=r"(?s)BL8011.*`time`.*30.*`x`.*29.*`y`"):
        cross(a, b[:, :29])
    with pytest.raises(TypeError):
        cross(a)
    with pytest.raises(TypeError, match="float32"):
        cross(a.astype("float32"), b)


def test_names_python_and_blade_disagree_on(lib):
    @lib.function(name="add")
    def match(type: Array[f64, "function"], where: Array[f64, "function"]): ...

    assert np.array_equal(match(a[0], b[0]), a[0] + b[0])


def test_undeclared_generic_function(lib):
    assert np.array_equal(lib.add(a[0], b[0]), a[0] + b[0])
    f = lib.add(a[0].astype("float32"), b[0].astype("float32"))
    assert f.dtype == np.float32
    with pytest.raises(blade.BladeError, match=r"(?s)BL8011.*30.*29"):
        lib.add(a[0], b[0, :29])


def test_step_function_of_a_recursion():
    """In its file `rk4` steps a recursion, and the optimizer gives it the row to write as an extra parameter; an
    export keeps the declared signature. One step multiplies by 0.9048375."""
    corpus = Path(__file__).parents[2] / "tests" / "corpus" / "recursive-arrays"
    u = a[:2, :2].copy()
    np.testing.assert_allclose(blade.load(corpus / "033_ring_rk4_block_local_final_read.blade").rk4(u), 0.9048375 * u, rtol=1e-13)


def test_functions_named_like_the_entry_point_s_own_locals():
    m = blade.source("function r(a0: Float64) -> Float64 = a0 + 1.0\n"
                     "function a0(r: Array<Float64 like Idx<n>>) = r * 2.0\n"
                     "function results(groups: Float64, out: Float64) -> Float64 = groups - out\n")
    assert m.r(1.0) == 2.0 and m.results(3.0, 1.0) == 2.0 and np.array_equal(m.a0(np.ones(2)), [2.0, 2.0])


def test_recursion_inside_a_function(lib):
    want = [a[0, :3]]
    for _ in range(4):
        want.append(0.5 * want[-1] + 1.0)
    np.testing.assert_allclose(lib.march(a[0, :3]), want, rtol=1e-13)


def test_written_argument(lib):
    @lib.function
    def bump(x: Mut[Array[f64, "n"]], d: f64 = 1.5): ...

    y = np.zeros(3)
    assert bump(y) is y and y[0] == 1.5

    @lib.function(name="bump")
    def unmarked(x: Array[f64, "n"], d: f64): ...
    with pytest.raises(TypeError, match="mut"):
        unmarked(y, 1.0)


def test_declared_function_keeps_its_axes(lib):
    @lib.function
    def axpy(a: f64, x: Array[f64, "n"], y: Array[f64, "n"]) -> Array[f64, "n"]: ...
    assert np.array_equal(axpy(1.0, y=a[0], x=b[0]), a[0] + b[0])

    @lib.function(name="axpy")
    def apart(a: f64, x: Array[f64, "n"], y: Array[f64, "m"]): ...
    with pytest.raises(TypeError, match="axis `m`"):
        apart(1.0, a[0], b[0])

    @lib.function(name="axpy")
    def single(a: f32, x: Array[f32, "n"], y: Array[f32, "n"]): ...
    with pytest.raises(TypeError, match="float64"):
        single(1.0, a[0], b[0])


def test_blade_type_text():
    m = blade.source("Unit meters\nUnit seconds\n"
                     "function speed(d: Float64<meters>, t: Float64<seconds>) = d / t\n")

    @m.function
    def speed(d: Type("Float64<meters>"), t: Type("Float64<seconds>")) -> f64: ...

    assert speed(3.0, 2.0) == 1.5

    @m.function(name="speed")
    def wrong(d: Type("Float64<seconds>"), t: Type("Float64<seconds>")): ...

    with pytest.raises(blade.BladeCompileError):
        wrong(3.0, 2.0)


def test_declarations_that_say_nothing_true(lib):
    with pytest.raises(TypeError, match="body"):
        @lib.function
        def add(x, y):
            return x + y
    with pytest.raises(TypeError, match="int"):
        @lib.function
        def shifted(k: int): ...
    with pytest.raises(ValueError, match="identifier"):
        Array[f64, "x; y"]

    @lib.function
    def shifted(k: blade.i64) -> f32: ...
    with pytest.raises(TypeError, match="int64 scalar"):
        shifted(1)


def test_cache(tmp_path, monkeypatch):
    monkeypatch.setenv("BLADE_PYTHON_CACHE", str(tmp_path / "cache"))
    runs = []
    import blade._compiler as c
    real = c.subprocess.run
    monkeypatch.setattr(c.subprocess, "run", lambda *k, **o: (runs.append(1), real(*k, **o))[1])
    (tmp_path / "helper.blade").write_text("module helper\nfunction twice(x: T^0) = x * 2.0\n")
    main = tmp_path / "main.blade"
    main.write_text("from helper import twice\nfunction f(x: Float64) -> Float64 = twice(x)\n")
    assert blade.load(main).f(3.0) == 6.0
    first = len(runs)
    assert blade.load(main).f(3.0) == 6.0 and len(runs) == first
    old = blade.load(main)
    assert old.f(1.0) == 2.0
    (tmp_path / "helper.blade").write_text("module helper\nfunction twice(x: T^0) = x * 2.0 + 1.0\n")
    assert blade.load(main).f(3.0) == 7.0 and len(runs) > first and old.f(3.0) == 6.0
    again = len(runs)
    assert blade.load(main).f(3.0) == 7.0 and len(runs) == again


def test_file_that_changes_after_load(tmp_path):
    main = tmp_path / "main.blade"
    main.write_text("function f(x: Float64) -> Float64 = x\n")
    m = blade.load(main)
    main.write_text("function f(x: Float64) -> Float64 = x + 1.0\n")
    with pytest.raises(blade.BladeError, match="changed after it was loaded"):
        m.f(1.0)
