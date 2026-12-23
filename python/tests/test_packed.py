"""Packed arrays: the classes, the pool crossing the boundary in both directions, versions by repeated argument."""

import copy
import itertools
import pickle
import subprocess
import sys
import warnings
from pathlib import Path

import numpy as np
import pytest

import blade
from blade import (Antisymmetric, AntisymmetricArray, Array, BladeArray, Hermitian, HermitianArray, MixedArray, Mut,
                   Symmetric, SymmetricArray, c128, f32, f64)

HERE = Path(__file__).parent
rng = np.random.default_rng(23)
a, b = rng.normal(size=(5, 30)), rng.normal(size=(5, 30))
v = rng.normal(size=5)


@pytest.fixture(scope="module")
def packed():
    return blade.load(HERE / "packed.blade")


def refused(code, *parts):
    return pytest.raises(blade.BladeError, match=r"(?s)" + ".*".join([rf"\[{code}\]", *parts]))


def sym(n, rank=2):
    """A dense array equal under every reordering, exactly."""
    x = rng.normal(size=(n,) * rank)
    out = np.empty_like(x)
    for i in itertools.product(range(n), repeat=rank):
        out[i] = x[tuple(sorted(i))]
    return out


def anti(n, rank=2):
    x = rng.normal(size=(n,) * rank)
    out = np.zeros_like(x)
    for i in itertools.permutations(range(n), rank):
        odd = sum(p > q for p, q in itertools.combinations(i, 2)) % 2
        out[i] = -x[tuple(sorted(i))] if odd else x[tuple(sorted(i))]
    return out


def herm(n):
    x = np.triu(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)), 1)
    return x + x.conj().T + np.diag(rng.normal(size=n))


# ---- The classes, without a library --------------------------------------------------------------------------------

@pytest.mark.parametrize("n", [0, 1, 2, 3, 7])
@pytest.mark.parametrize("cls, make, rank", [
    (SymmetricArray, sym, 2), (AntisymmetricArray, anti, 2), (HermitianArray, herm, 2),
    (SymmetricArray, sym, 3), (AntisymmetricArray, anti, 3), (SymmetricArray, sym, 4), (AntisymmetricArray, anti, 4)])
def test_round_trip_and_every_cell(cls, make, rank, n):
    x = make(n) if rank == 2 else make(n, rank)
    c = cls.from_dense(x)
    assert isinstance(c, BladeArray) and c.shape == x.shape and c.dtype == x.dtype and c.ndim == rank
    strict = cls is AntisymmetricArray
    order = [i for i in itertools.product(range(n), repeat=rank)
             if all(p < q if strict else p <= q for p, q in zip(i, i[1:]))]
    assert np.array_equal(c.pool, [x[i] for i in order])         # the layout blade_library.hpp describes
    assert np.array_equal(c.to_dense(), x) and np.array_equal(np.asarray(c), x)
    assert all(c[i] == x[i] for i in itertools.product(range(n), repeat=rank))
    again = cls.from_pool(c.pool, n) if rank == 2 else cls.from_pool(c.pool, n, rank)
    assert again.pool is c.pool and np.array_equal(again.to_dense(), x)


@pytest.mark.parametrize("groups, shape", [
    ((("symmetric", 2), ("dense", 1)), (4, 4, 3)), ((("dense", 1), ("antisymmetric", 2)), (3, 4, 4)),
    ((("symmetric", 2), ("antisymmetric", 3)), (2, 2, 4, 4, 4)), ((("dense", 1), ("symmetric", 3), ("dense", 1)), (2, 3, 3, 3, 2)),
    ((("symmetric", 2), ("dense", 1)), (0, 0, 3)), ((("symmetric", 2), ("dense", 1)), (3, 3, 0))])
def test_mixed_groups(groups, shape):
    """Each cell of a product of groups is the product of the groups' own cells."""
    x, d = np.array(1.0), 0
    for kind, rank in groups:
        one = {"dense": lambda n, _: rng.normal(size=n), "symmetric": sym, "antisymmetric": anti}[kind](shape[d], rank)
        x, d = np.multiply.outer(x, one), d + rank
    x = np.asarray(x)
    c = MixedArray.from_dense(x, groups)
    assert np.array_equal(c.to_dense(), x)
    assert all(c[i] == x[i] for i in np.ndindex(shape))
    assert np.array_equal(MixedArray.from_pool(c.pool, shape, groups).to_dense(), x)


def test_false_claims():
    x = sym(4)
    x[3, 1] += 1e-15
    with pytest.raises(ValueError, match=r"not symmetric: cell \(3, 1\)"):
        SymmetricArray.from_dense(x)
    assert SymmetricArray.from_dense(x, check=False)[3, 1] == x[1, 3]
    y = anti(4)
    with pytest.raises(ValueError, match="not symmetric"):
        SymmetricArray.from_dense(y)
    y[2, 2] = 1.0
    with pytest.raises(ValueError, match=r"not antisymmetric: cell \(2, 2\)"):
        AntisymmetricArray.from_dense(y)
    z = herm(4)
    HermitianArray.from_dense(z)
    with pytest.raises(ValueError, match="not hermitian"):
        HermitianArray.from_dense(z.T.copy() + 1j * sym(4))
    z[1, 1] += 1j
    with pytest.raises(ValueError, match="diagonal is real"):
        HermitianArray.from_dense(z)
    t = sym(3, 3)
    t[2, 0, 1] += 1.0
    with pytest.raises(ValueError, match=r"\(2, 0, 1\)"):
        SymmetricArray.from_dense(t)
    with pytest.raises(ValueError, match="lengths"):
        SymmetricArray.from_dense(np.zeros((3, 4)))


def test_wrong_construction():
    with pytest.raises(ValueError, match="6 cells, not 5"):
        SymmetricArray.from_pool(np.zeros(5), 3)
    with pytest.raises(TypeError, match="one dimension"):
        SymmetricArray.from_pool(np.zeros((2, 3)), 3)
    with pytest.raises(TypeError, match="one dimension"):
        SymmetricArray.from_pool([0.0] * 6, 3)
    with pytest.raises(TypeError, match="float16"):
        SymmetricArray.from_pool(np.zeros(6, "float16"), 3)
    with pytest.raises(TypeError, match=">f8"):
        SymmetricArray.from_pool(np.zeros(6, ">f8"), 3)
    with pytest.raises(TypeError, match="no negative"):
        AntisymmetricArray.from_pool(np.zeros(3, bool), 3)
    with pytest.raises(ValueError, match="2 axes"):
        HermitianArray.from_dense(np.zeros((2, 2, 2), complex))
    with pytest.raises(TypeError, match="from_dense"):
        SymmetricArray(np.zeros((2, 2)))
    with pytest.raises(TypeError):
        BladeArray._make(np.zeros(1), (1, 1), (("symmetric", 2),))
    with pytest.raises(ValueError, match="no such group"):
        MixedArray.from_dense(np.zeros((2, 2)), [("wreath", 2)])


@pytest.mark.parametrize("make, cls", [(sym, SymmetricArray), (anti, AntisymmetricArray), (herm, HermitianArray)])
def test_arithmetic(make, cls):
    x, y = make(6), make(6)
    p, q = cls.from_dense(x), cls.from_dense(y)
    for packed, dense in [(p * 2.5, x * 2.5), (3 * p, 3 * x), (np.float64(0.1) * p, 0.1 * x), (-p, -x), (p + q, x + y), (p - q, x - y), (p / 3.0, x / 3.0)]:
        assert type(packed) is cls and np.array_equal(packed.to_dense(), dense)
    # everything else is dense
    for got, want in [(p * q, x * y), (p + 1.0, x + 1.0), (p @ q, x @ y), (p + y, x + y), (y - p, y - x), (1.0 / (p + 100.0), 1.0 / (x + 100.0)),
                      (np.abs(p), np.abs(x)), (p == p, x == x), (np.trace(p), np.trace(x)), (np.sum(p, axis=0), x.sum(0)),
                      (np.concatenate([p, x]), np.concatenate([x, x])), (p[1], x[1]), (p[:, 2:4], x[:, 2:4]), (p[-1, 2], x[-1, 2])]:
        assert not isinstance(got, BladeArray) and np.array_equal(got, want)
    assert np.array_equal([row for row in p], x) and len(p) == 6
    with pytest.raises(IndexError):
        p[6, 0]
    with pytest.raises(TypeError):
        p += 1.0
        p.__iadd__(1.0)


def test_arithmetic_that_would_change_the_class():
    h = HermitianArray.from_dense(herm(4))
    assert np.array_equal(h * 1j, h.to_dense() * 1j) and isinstance(h * 1j, np.ndarray)
    assert isinstance(h * True, np.ndarray)
    least = np.iinfo("int64").min
    k = AntisymmetricArray.from_pool(np.array([least, 1, 2]), 3)
    assert np.array_equal(k * 1.5, k.to_dense() * 1.5)        # -least is least again, and its float is not
    assert np.array_equal((k * 3).to_dense(), k.to_dense() * 3) and type(k * 3) is AntisymmetricArray
    three, four = (SymmetricArray.from_dense(sym(n)) for n in (3, 4))
    with pytest.raises(ValueError):
        three + four
    s = SymmetricArray.from_dense(sym(3))
    both = s + AntisymmetricArray.from_dense(anti(3))
    assert isinstance(both, np.ndarray)


def test_subclass():
    class Covariance(SymmetricArray):
        def deviations(self):
            return np.sqrt([self[i, i] for i in range(self.shape[0])])

    c = Covariance.from_dense(np.array([[4.0, 1.0], [1.0, 9.0]]))
    assert type(c) is Covariance and np.array_equal(c.deviations(), [2.0, 3.0])
    assert type(-c) is SymmetricArray


def test_copies_and_pickles():
    c = SymmetricArray.from_dense(sym(5))
    for d in (pickle.loads(pickle.dumps(c)), copy.deepcopy(c)):
        assert type(d) is SymmetricArray and np.array_equal(d.to_dense(), c.to_dense()) and d.pool is not c.pool
    with pytest.raises(ValueError):
        np.array(c, copy=False)
    assert np.asarray(c, "float32").dtype == np.float32


def test_large_dense_copy_warns():
    c = SymmetricArray.from_pool(np.zeros(3000 * 3001 // 2), 3000)
    with pytest.warns(RuntimeWarning, match="dense copy"):
        np.sum(c)
    with warnings.catch_warnings():
        warnings.simplefilter("error")
        c.to_dense()
        c * 2.0


# ---- Results ---------------------------------------------------------------------------------------------------------

def centred(x):
    return x - x.mean(1, keepdims=True)


@pytest.mark.parametrize("shape", [(1, 5), (2, 3), (65, 31), (0, 5)])
def test_one_array_twice_gives_the_triangle(packed, shape):
    x, y = rng.normal(size=shape), rng.normal(size=shape)
    c, d = packed.cross(x, x), packed.cross(x, y)
    n = shape[0]
    assert type(c) is SymmetricArray and c.shape == (n, n) and c.pool.shape == (n * (n + 1) // 2,)
    assert type(d) is np.ndarray and d.shape == (n, n)
    np.testing.assert_allclose(c.to_dense(), centred(x) @ centred(x).T / shape[1], rtol=1e-10, atol=1e-14)
    np.testing.assert_allclose(d, centred(x) @ centred(y).T / shape[1], rtol=1e-10, atol=1e-14)


def test_what_counts_as_one_array(packed):
    assert type(packed.cross(a, a[:])) is SymmetricArray
    assert type(packed.cross(a, a.copy())) is np.ndarray
    assert type(packed.cross(a[:, ::2], a[:, 1::2])) is np.ndarray
    assert type(packed.cross(a[:, ::2], a[:, ::2])) is SymmetricArray
    with pytest.raises(TypeError, match="masked"):
        packed.cross(a, np.ma.masked_array(a, mask=a > 0, copy=False))
    np.testing.assert_allclose(packed.cross(a[:4], a[1:]), packed.cross(a, a).to_dense()[:4, 1:], rtol=1e-12)


def test_antisymmetric_result(packed):
    for n in (0, 1, 2, 9):
        s = rng.normal(size=n)
        d = packed.differences(s, s)
        assert type(d) is AntisymmetricArray and d.shape == (n, n) and len(d.pool) == n * (n - 1) // 2
        assert np.array_equal(d.to_dense(), s[:, None] - s[None, :])


def test_hermitian_result(packed):
    z = a + 1j * b
    h = packed.herm(z)
    assert type(h) is HermitianArray and h.dtype == np.complex128 and h.pool.shape == (15,)
    np.testing.assert_allclose(h.to_dense(), z @ z.conj().T, rtol=1e-12, atol=1e-12)
    np.testing.assert_allclose(h[3, 1], (z @ z.conj().T)[3, 1], rtol=1e-12)
    assert abs(h[3, 1].imag) > 1e-3                # a wrong conjugation would show


def test_generic_gram_of_one_complex_array(packed):
    """Blade checks a generic `gram(x, x)` as symmetric, which is wrong over complex elements: it refuses that version, and
    the one for two arrays is used. (It gave a symmetric result, whose lower half lacked the conjugate.)"""
    z = a + 1j * b
    got = packed.overlap(z, z)
    assert type(got) is np.ndarray
    np.testing.assert_allclose(got, z @ z.conj().T, rtol=1e-12, atol=1e-12)
    assert type(packed.overlap(a, a)) is SymmetricArray
    with pytest.raises(blade.BladeError, match=r"(?s)BL7001.*`own`.*Complex128\^2"):
        blade.source("function own(x) = gram(x, x)\n").own(z)


def test_repeats_among_three_arguments(packed):
    x, y = v, rng.normal(size=5)
    want = lambda *k: np.einsum("i,j,k->ijk", *k)
    full = packed.products(x, x, x)
    assert type(full) is SymmetricArray and full.shape == (5, 5, 5) and full.pool.shape == (35,)
    np.testing.assert_allclose(full.to_dense(), want(x, x, x), rtol=1e-12)
    for args in ((x, x, y), (x, y, x)):
        got = packed.products(*args)
        np.testing.assert_allclose(np.asarray(got), want(*args), rtol=1e-12)
    assert type(packed.products(x, x, y)) is MixedArray


def test_scalar_result_of_a_repeated_argument(packed):
    assert packed.gap(v, v) == 0.0
    np.testing.assert_allclose(packed.gap(a[0], b[0]), ((a[0] - b[0])**2).sum())


def test_pool_result_outlives_everything(packed):
    kept = [packed.cross(a, a).pool[1:] for _ in range(50)]
    want = packed.cross(a, a).pool[1:].copy()
    assert all(np.array_equal(k, want) for k in kept)


# ---- Annotations -----------------------------------------------------------------------------------------------------

def test_return_annotation_fixes_the_form(packed):
    class Covariance(SymmetricArray):
        pass

    X = Array[f64, "station", "time"]
    returns = {"dense": Array[f64, "station", "station"], "class": SymmetricArray, "subclass": Covariance,
               "type": Symmetric[f64, "station"], "any": BladeArray}
    got = {k: packed.cross.derive({"x": X, "y": X}, r) for k, r in returns.items()}
    want = packed.cross(a, a).to_dense()
    for name, cls in [("dense", np.ndarray), ("class", SymmetricArray), ("subclass", Covariance), ("type", SymmetricArray), ("any", SymmetricArray)]:
        c = got[name](a, a)
        assert type(c) is cls
        np.testing.assert_allclose(np.asarray(c), want, rtol=1e-12)
    assert type(got["dense"](a, b)) is np.ndarray
    for name in ("class", "subclass", "type", "any"):
        with pytest.raises(TypeError, match="float64 array of 2 axes, and the return annotation says"):
            got[name](a, b)
    for wrong in (AntisymmetricArray, HermitianArray, Symmetric[f32, "station"], f64):
        with pytest.raises(TypeError, match="symmetric group of 2 axes"):
            packed.cross.derive({"x": X, "y": X}, wrong)(a, a)


def test_two_axis_names_are_never_one_array(packed):
    """`cross(a, a)` whose parameters have different axes is not a square over one axis."""
    f = packed.cross.derive({"x": Array[f64, "station", "time"], "y": Array[f64, "site", "time"]})
    assert type(f(a, a)) is np.ndarray

    @packed.function
    def cross(x: Array[f64, "station", "time"], y): ...
    c = cross(a, a)
    assert type(c) is SymmetricArray and type(cross(a, b)) is np.ndarray


def test_packed_annotations(packed):
    c = packed.cross(a, a)

    @packed.function
    def doubled(x: Symmetric[f64, "station"]) -> Symmetric[f64, "station"]: ...
    assert np.array_equal(doubled(c).to_dense(), 2 * c.to_dense())

    @packed.function
    def tripled(x: Antisymmetric[f64, "station", 3]) -> AntisymmetricArray: ...
    x = anti(5, 3)
    assert np.array_equal(tripled(AntisymmetricArray.from_dense(x)).to_dense(), 3 * x)

    @packed.function
    def same_herm(c: Hermitian[c128, "s"]) -> Hermitian[c128, "s"]: ...
    z = herm(6)
    assert np.array_equal(same_herm(HermitianArray.from_dense(z)).to_dense(), z)

    @packed.function(name="same")
    def wrong(c: Array[f64, "s", "s"]): ...
    with pytest.raises(TypeError, match="symmetric group of 2 axes"):
        wrong(c)

    @packed.function(name="same")
    def wrong(c: Antisymmetric[f64, "s"]): ...
    with pytest.raises(TypeError, match="symmetric group of 2 axes"):
        wrong(c)
    with pytest.raises(TypeError, match=r"Symmetric\[f64"):
        Symmetric["station"]
    with pytest.raises(ValueError, match="2 axes"):
        Hermitian[c128, "s", 3]


def test_wrong_axis_in_a_declaration(packed):
    """B8: the result's class is over Time, and its length is Station's."""
    assert packed.labelled(a).shape == (5, 5)
    with refused("BL8011", "`Time`", "30", "5"):
        packed.mislabelled(a)
    assert packed.mislabelled(rng.normal(size=(4, 4))).shape == (4, 4)


def test_an_anonymous_length_is_no_claim(packed):
    assert packed.first_through(np.ones(3), np.ones(4)).shape == (3,)


# ---- Arguments --------------------------------------------------------------------------------------------------------

def test_packed_arguments(packed):
    s, k, z = sym(5), anti(5), herm(5)
    c, d, h = SymmetricArray.from_dense(s), AntisymmetricArray.from_dense(k), HermitianArray.from_dense(z)
    np.testing.assert_allclose(packed.trace(c, v), np.trace(s), rtol=1e-13)
    np.testing.assert_allclose(packed.apply_sym(c, v), s @ v, rtol=1e-12)
    np.testing.assert_allclose(packed.apply_anti(d, v), k @ v, rtol=1e-12)
    w = v + 1j * v[::-1]
    np.testing.assert_allclose(packed.apply_herm(h, w), z @ w, rtol=1e-12)
    assert np.array_equal(packed.written_out(c), s)
    assert np.array_equal(packed.halved(c).to_dense(), s * 0.5)
    four = SymmetricArray.from_dense(sym(4))
    np.testing.assert_allclose(packed.total4(four), four.to_dense().sum(), rtol=1e-12)


def test_rank_three_and_mixed_arguments(packed):
    s, k = sym(4, 3), anti(4, 3)
    p, q = SymmetricArray.from_dense(s), AntisymmetricArray.from_dense(k)
    layers = rng.normal(size=6)
    m = MixedArray.from_dense(np.multiply.outer(layers, sym(4)), (("dense", 1), ("symmetric", 2)))
    u = MixedArray.from_dense(np.multiply.outer(anti(4), layers), (("antisymmetric", 2), ("dense", 1)))
    for i in itertools.product(range(4), repeat=3):
        assert packed.cell3(p, *i) == s[i] and packed.cell3a(q, *i) == k[i]
        assert packed.step_cell(m, *i) == m[i] and packed.layer_cell(u, *i) == u[i]
    got = packed.steps(m)
    assert type(got) is MixedArray and got.groups == m.groups and np.array_equal(got.to_dense(), 2 * m.to_dense())
    w = MixedArray.from_dense(np.multiply.outer(sym(3), layers), (("symmetric", 2), ("dense", 1)))
    assert np.array_equal(packed.layers(w).to_dense(), 2 * w.to_dense())


def test_generic_functions_take_packed_arrays(packed):
    h = HermitianArray.from_dense(herm(5))
    for c in (packed.cross(a, a), AntisymmetricArray.from_dense(anti(5)), h):
        got = packed.doubled(c)
        assert type(got) is type(c) and np.array_equal(got.to_dense(), 2 * c.to_dense())
    for c, d in ((packed.cross(a, a), packed.cross(b, b)), (h, HermitianArray.from_dense(herm(5)))):
        got = packed.add(c, d)
        assert type(got) is type(c) and np.array_equal(got.to_dense(), c.to_dense() + d.to_dense())
    c = packed.cross(a, a)
    assert np.array_equal(packed.shifted(c).to_dense(), c.to_dense() + 1.0)
    # antisymmetric plus one is not antisymmetric, and the version for that class is refused
    with pytest.raises(blade.BladeCompileError, match="BL4015.*`shifted`.*ANTISYMMETRIC"):
        packed.shifted(AntisymmetricArray.from_dense(anti(5)))


    with pytest.raises(blade.BladeCompileError, match=r"argument is Array<Float64 like SymIdx<2"):
        packed.dense_only(c)


@pytest.mark.parametrize("n", [0, 1, 2, 3])
def test_small_and_empty_arguments(packed, n):
    for f, c in ((packed.same, SymmetricArray.from_dense(sym(n))), (packed.halved, SymmetricArray.from_dense(sym(n))),
                 (packed.same_herm, HermitianArray.from_dense(herm(n))), (packed.doubled, AntisymmetricArray.from_dense(anti(n))),
                 (packed.tripled, AntisymmetricArray.from_dense(anti(n, 3)))):
        factor = {"halved": 0.5, "doubled": 2.0, "tripled": 3.0}.get(f.__name__, 1.0)
        assert np.array_equal(f(c).to_dense(), factor * c.to_dense())
    assert np.array_equal(packed.apply_anti(AntisymmetricArray.from_dense(anti(n)), np.ones(n)).shape, (n,))


def test_what_a_packed_parameter_refuses(packed):
    s = sym(5)
    c = SymmetricArray.from_dense(s)
    with pytest.raises(TypeError, match=r"`c` needs a blade.SymmetricArray .*SymmetricArray.from_dense"):
        packed.same(s)
    with pytest.raises(TypeError, match="symmetric group of 2 axes in Blade, not .*antisymmetric"):
        packed.same(AntisymmetricArray.from_dense(anti(5)))
    with pytest.raises(TypeError, match="float64 array, not float32"):
        packed.same(SymmetricArray.from_dense(s.astype("float32")))
    with pytest.raises(TypeError, match="symmetric group of 3 axes"):
        packed.cell3(c, 0, 0, 0)
    with pytest.raises(TypeError, match=r"`x` is a dense array in Blade.*to_dense"):
        packed.weigh(c, c)
    with refused("BL8011", "5", "`c`", "3", "`x`"):
        packed.weigh(c, a[:3])
    with refused("BL8011", "extent 5", "extent is 4"):
        packed.total4(c)
    with refused("BL8006", "`j`", "5"):
        packed.cell3(SymmetricArray.from_dense(sym(5, 3)), 0, 5, 0)
    bad = s.copy()
    bad[3, 1] = bad[1, 3] = np.nan
    with refused("BL8015", "`c`", r"\[1, 3\]"):
        packed.same(SymmetricArray.from_dense(bad))


def test_the_library_checks_the_pool_s_length(packed):
    """What the classes make impossible, the C interface refuses by itself."""
    c = SymmetricArray.from_dense(sym(5))
    for pool, shape, message in ((c.pool[:-1], (5, 5), "pool of 14 cells.*need 15"), (c.pool, (5, 4), "different extents"),
                                 (c.pool, (2**33, 2**33), "pool of 15 cells")):
        with refused("BL8011", message):
            packed.same(SymmetricArray._make(pool, shape, c.groups))


def test_written_packed_argument(packed):
    c = SymmetricArray.from_dense(sym(5))
    pool = c.pool
    assert packed.poke(c, 3, 1, 42.0) is c and c.pool is pool and c[1, 3] == c[3, 1] == 42.0      # the caller's own pool
    d = SymmetricArray.from_dense(sym(5))
    assert np.array_equal(packed.poke_other(c, d).pool, d.pool) and c[0, 0] == 0.0
    with refused("BL4005", "`c`", "`d`"):
        packed.poke_other(c, c)
    with pytest.raises(ValueError, match="contiguous"):
        packed.poke(SymmetricArray.from_pool(np.zeros(30)[::2], 5), 0, 0, 1.0)
    frozen = c.pool.copy()
    frozen.flags.writeable = False
    with pytest.raises(ValueError, match="read-only"):
        packed.poke(SymmetricArray.from_pool(frozen, 5), 0, 0, 1.0)

    @packed.function
    def poke(c: Mut[Symmetric[f64, "s"]], i: blade.i64, j: blade.i64, v: f64) -> Array[f64, "s", "s"]: ...
    dense = poke(c, 0, 1, 7.0)
    assert type(dense) is np.ndarray and np.array_equal(dense, c.to_dense()) and dense[1, 0] == 7.0


def test_a_pool_with_gaps_is_copied(packed):
    pool = np.arange(30.0)
    c = SymmetricArray.from_pool(pool[::2], 5)
    assert np.array_equal(packed.same(c).pool, pool[::2])


def test_returned_argument_is_a_copy(packed):
    c = SymmetricArray.from_dense(sym(5))
    before = c.to_dense()
    d = packed.same(c)
    twice, again, n = packed.both(c)
    c.pool[:] = -1.0
    assert np.array_equal(d.to_dense(), before) and np.array_equal(again.to_dense(), before)
    assert np.array_equal(twice.to_dense(), 2 * before)


def test_a_declared_dense_result(packed):
    """`dense_cross` declares `-> T^2`: whatever one array twice gives, the cells are right."""
    np.testing.assert_allclose(np.asarray(packed.dense_cross(a, a)), packed.cross(a, a).to_dense(), rtol=1e-12)


def test_ranked_parameters_are_generic():
    """`Float64^2` leaves the axes open: a version per call, not a function that cannot be called."""
    m = blade.source("function twice(x: Float64^2) = x * 2.0\n")
    assert np.array_equal(m.twice(a), 2 * a) and "twice" not in m.skipped


def test_functions_named_like_c_library_ones():
    """The generated C++ calls `plus` something else; the export keeps the name. (Such a function was left out.)"""
    m = blade.source("function plus(x: Array<Float64 like Idx<n>>, y: Array<Float64 like Idx<n>>) = x + y\n")
    assert "plus" in m.exports and np.array_equal(m.plus(v, v), 2 * v)


_CHILD = """
import ctypes, sys
import numpy as np
import blade

class Counters(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_uint32), ("faults", ctypes.c_uint32)] + [(n, ctypes.c_size_t) for n in
                ("peak_ws", "ws", "a", "b", "c", "d", "pagefile", "peak_pagefile")]

def committed():
    c = Counters(); c.cb = ctypes.sizeof(c)
    k = ctypes.WinDLL("kernel32"); k.GetCurrentProcess.restype = ctypes.c_void_p
    k.K32GetProcessMemoryInfo.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32]
    assert k.K32GetProcessMemoryInfo(k.GetCurrentProcess(), ctypes.byref(c), c.cb)
    return c.pagefile, c.peak_pagefile

lib = blade.load(sys.argv[1])
n = 5000
c = blade.SymmetricArray.from_pool(np.ones(n * (n + 1) // 2), n)
lib.halved(blade.SymmetricArray.from_pool(np.ones(3), 2))
before, _ = committed()
d = lib.halved(c)
_, peak = committed()
assert (d.pool == 0.5).all()
print(c.pool.nbytes, peak - before)

live = lambda: lib._own_library.dll.blade_live_blocks()
bad = c.pool[:15].copy(); bad[7] = np.nan
small = blade.SymmetricArray.from_pool(bad, 5)
good = blade.SymmetricArray.from_pool(np.ones(15), 5)
def failing(times):
    for _ in range(times):
        for f in (lambda: lib.same(small), lambda: lib.weigh(good, np.ones((3, 2))), lambda: lib.mislabelled(np.ones((50, 60)))):
            try: f()
            except blade.BladeError: pass
            else: raise SystemExit("no failure")
        lib.same(good); lib.layers(blade.MixedArray.from_pool(np.ones(30), (5, 5, 2), (("symmetric", 2), ("dense", 1))))
failing(200)
before, _ = committed()
failing(3000)
print(committed()[0] - before, live())
"""


@pytest.mark.skipif(sys.platform != "win32", reason="reads Windows memory counters")
def test_no_dense_copy_and_no_leak(packed):
    """The peak of a call on a pool of 100 MB is its result's pool; a copy of either pool, or a dense array, would show."""
    done = subprocess.run([sys.executable, "-c", _CHILD, str(HERE / "packed.blade")], cwd=HERE.parent, stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=300)
    assert done.returncode == 0, done.stderr
    pool, peak, grown, live = map(int, done.stdout.split())
    assert peak < 1.2 * pool, (peak, pool)
    assert grown < 8 * 2**20 and live == 0
