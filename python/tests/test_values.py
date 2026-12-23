"""Results against NumPy and against `blade run`."""

import subprocess
from pathlib import Path

import numpy as np
import pytest

import blade
from blade._compiler import compiler

rng = np.random.default_rng(7)


@pytest.mark.parametrize("shape", [(1, 5), (2, 3), (65, 301), (130, 7)])
def test_symmetric_result_written_out(lib, shape):
    x = rng.normal(size=shape)
    got = lib.cov(x).to_dense()
    assert got.shape == (shape[0], shape[0]) and got.dtype == np.float64
    np.testing.assert_allclose(got, np.cov(x, bias=True).reshape(got.shape), rtol=1e-10, atol=1e-14)
    assert np.array_equal(got, got.T)


def test_other_compact_results(lib):
    s = rng.normal(size=131)
    assert np.array_equal(lib.anti(s), s[:, None] - s[None, :])
    z = rng.normal(size=(9, 20)) + 1j * rng.normal(size=(9, 20))
    np.testing.assert_allclose(lib.herm(z), z @ z.conj().T, rtol=1e-12, atol=1e-12)
    u = rng.normal(size=9)
    np.testing.assert_allclose(lib.cube(u), np.einsum("i,j,k->ijk", u, u, u), rtol=1e-12)


def test_scalars_keep_their_type(lib):
    assert lib.shifted(4) == 7 and lib.shifted(4).dtype == np.int64
    assert lib.negate(True) == False and lib.negate(np.bool_(False)) == True
    assert lib.half(3.0) == 1.5 and lib.half(np.float32(3)).dtype == np.float32
    assert lib.phase(1 + 2j) == (1 + 2j) ** 2
    assert lib.idiv(-7, 2) == -3


def test_tuple_result(lib):
    x = rng.normal(size=50)
    doubled, (total, copy) = lib.both(x)
    assert np.array_equal(doubled, 2 * x) and np.isclose(total, x.sum()) and np.array_equal(copy, x)


@pytest.mark.parametrize("n", [1, 2, 3, 4, 1000])
def test_every_length_from_one_build(lib, n):
    x, y = rng.normal(size=n), rng.normal(size=n)
    np.testing.assert_allclose(lib.axpy(2.0, x, y), 2 * x + y, rtol=1e-14, atol=1e-14)


def test_empty_arrays(lib):
    assert lib.same(np.zeros(0)).shape == (0,)
    assert lib.anti(np.zeros(0)).shape == (0, 0)
    assert lib.cov(np.zeros((0, 5))).shape == (0, 0)
    with pytest.raises(blade.BladeError, match="BL8003"):
        lib.cov(np.zeros((3, 0)))


def test_any_memory_layout(lib):
    x = rng.normal(size=(6, 40))
    want = lib.cov(x)
    for y in (np.asfortranarray(x), np.repeat(x, 2, axis=1)[:, ::2], x[::-1][::-1]):
        assert np.array_equal(lib.cov(y), want)


def test_parallel_kernels(lib):
    k = np.arange(-5000, 100000)
    assert np.array_equal(lib.pardiv(k, 7), np.trunc(k / 7).astype(np.int64))
    x = rng.normal(size=100000)
    assert np.isclose(lib.parsum(x), x.sum())


def test_result_outlives_everything(lib):
    x = np.arange(5.0)
    kept = [lib.same(x)[1:] for _ in range(100)]
    x[:] = -1
    assert all(np.array_equal(k, [1, 2, 3, 4]) for k in kept)


def test_equals_blade_run(tmp_path, monkeypatch):
    """The same bits as the compiled program prints, under the reproducible build."""
    monkeypatch.setenv("BLADE_FP_REPRO", "1")
    monkeypatch.setenv("BLADE_FP_CONTRACT", "off")
    monkeypatch.setenv("BLADE_PRINT_BITS", "0")
    x = rng.normal(size=(4, 6))
    text = (Path(__file__).parent / "boundary.blade").read_text(encoding="utf-8")
    rows = ", ".join("[" + ", ".join(repr(float(v)) for v in row) + "]" for row in x)
    program = tmp_path / "program.blade"
    program.write_text(f"{text}\nlet data: Array<Float64 like Idx<4>, Idx<6>> = [{rows}]\n"
                       "let c = cov(data)\nlet flat = method_for(range<Idx<4>, Idx<4>>) <@> lambda(i, j) -> c(i, j) |> compute\n",
                       encoding="utf-8")
    ran = subprocess.run([str(compiler()), "run", str(program), "--print", "flat", "--print-form", "display"], stdin=subprocess.DEVNULL,
                         capture_output=True, text=True)
    assert ran.returncode == 0, ran.stderr
    printed = [float(t) for t in ran.stdout.split("=", 1)[-1].replace("[", " ").replace("]", " ").replace(",", " ").split()]
    assert np.array_equal(blade.load(program).cov(x), np.array(printed).reshape(4, 4))
