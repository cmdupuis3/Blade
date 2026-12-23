"""Arrays kept in Blade's packed layouts: symmetric, antisymmetric and Hermitian groups of axes.

A packed array is its POOL, a 1-D ndarray of the stored cells, and a shape. The layout is written down in
src/cpp/blade_library.hpp ("PACKED ARRAYS"): a group of r axes stores the cells whose indices are in order
(i1 <= ... <= ir; i1 < ... < ir for an antisymmetric group), the last axis fastest, and groups are independent.

These classes are not ndarray subclasses, because an ndarray promises strided memory. NumPy still takes them
anywhere: what has no packed form is computed on a dense copy.
"""

import abc
import itertools
import math
import operator
import warnings

import numpy as np

from ._types import BY_NUMPY

DENSE_WARNING = 2**26      # bytes: a dense copy nobody asked for by name warns above this


# ---- One group of `rank` axes over n positions --------------------------------------------------------------------

def _cells(kind, rank, n):
    if kind == "dense":
        return n
    return math.comb(n, rank) if kind == "antisymmetric" else math.comb(n + rank - 1, rank)


def _mirror(kind, cells, odd=True):
    """The values at an odd (or even) reordering of the stored cells' indices."""
    if not odd or kind == "symmetric":
        return cells
    return np.negative(cells) if kind == "antisymmetric" else np.conjugate(cells)


def _is_odd(order):
    return sum(a > b for a, b in itertools.combinations(order, 2)) % 2 == 1


def _stored(kind, rank, n):
    """The indices of the stored cells in pool order, one row per axis (ranks above 2)."""
    index = np.arange(n)[None]
    for _ in range(rank - 1):
        start = index[-1] + (kind == "antisymmetric")
        length = n - start
        parent = np.repeat(np.arange(index.shape[1]), length)
        within = np.arange(len(parent)) - (np.cumsum(length) - length)[parent]
        index = np.vstack([index[:, parent], start[parent] + within])
    return index


def _expand(block, kind, rank, n):
    """(before, stored cells, after) -> (before, n, ..., n, after)."""
    before, _, after = block.shape
    if kind == "dense":
        return block
    dense = np.zeros((before, *(n,) * rank, after), block.dtype)
    if rank == 2:
        skip, at = int(kind == "antisymmetric"), 0
        for i in range(n):
            row = block[:, at:at + n - i - skip]
            at += n - i - skip
            dense[:, i + skip:, i] = _mirror(kind, row)
            dense[:, i, i + skip:] = row            # after the mirrored column: a stored diagonal cell is itself
        return dense
    index = _stored(kind, rank, n)
    for order in itertools.permutations(range(rank)):
        dense[(slice(None), *(index[k] for k in order))] = _mirror(kind, block, _is_odd(order))
    return dense


def _pack(dense, kind, rank, n):
    """(before, n, ..., n, after) -> (before, stored cells, after): the stored half, the rest unread."""
    if kind == "dense":
        return dense
    if rank == 2:
        skip, at = int(kind == "antisymmetric"), 0
        block = np.empty((dense.shape[0], _cells(kind, rank, n), dense.shape[-1]), dense.dtype)
        for i in range(n):
            block[:, at:at + n - i - skip] = dense[:, i, i + skip:]
            at += n - i - skip
        return block
    return dense[(slice(None), *_stored(kind, rank, n))]


def _place(kind, rank, n, index):
    """One cell of a group: (its position among the stored cells, is the reordering odd), or None for a cell that is
    zero because nothing is stored there."""
    odd, index = _is_odd(index), sorted(index)
    strict = kind == "antisymmetric"
    if strict and any(a == b for a, b in zip(index, index[1:])):
        return None
    at, start = 0, 0
    for k, i in enumerate(index):
        at += _cells(kind, rank - k, n - start) - _cells(kind, rank - k, n - i)
        start = i + strict
    return at, odd


# ---- The classes ----------------------------------------------------------------------------------------------------

def _real_scalar(x):
    return isinstance(x, (int, float, np.integer, np.floating)) and not isinstance(x, bool)


def _dense(x):
    """`x` with every packed array in it, also inside lists and dicts, as a dense one."""
    if isinstance(x, BladeArray):
        return x.__array__()
    if type(x) in (list, tuple):
        return type(x)(_dense(v) for v in x)
    if type(x) is dict:
        return {k: _dense(v) for k, v in x.items()}
    return x


class BladeArray(np.lib.mixins.NDArrayOperatorsMixin, abc.ABC):
    """An array in one of Blade's packed layouts. Make one with `from_dense` or `from_pool` of a concrete class, or
    receive one from a Blade function. Neither calls `__init__`, so a subclass need not define it.

    pool     the stored cells, a 1-D ndarray, never a copy
    shape    the logical shape; also `ndim`, `size`, `dtype`
    groups   the class and rank of each group of axes, `(("symmetric", 2),)`
    """

    def __init__(self, *_, **__):
        raise TypeError(f"make a {type(self).__name__} with .from_dense(array) or .from_pool(pool, ...)")

    @classmethod
    @abc.abstractmethod
    def from_pool(cls, pool, *layout): ...

    @classmethod
    def _make(cls, pool, shape, groups):
        self = cls.__new__(cls)
        self._pool, self._shape, self._groups = pool, shape, groups
        return self

    @classmethod
    def _checked(cls, pool, shape, groups):
        """`_make` for a pool that comes from outside."""
        if not isinstance(pool, np.ndarray) or pool.ndim != 1:
            raise TypeError(f"{cls.__name__}: the pool is a numpy.ndarray of one dimension")
        _check_dtype(cls, pool.dtype, groups)
        need, d = 1, 0
        for kind, rank in groups:
            if len(set(shape[d:d + rank])) > 1:
                raise ValueError(f"{cls.__name__}: axes {d} to {d + rank - 1} form one {kind} group, and their lengths "
                                 f"are {shape[d:d + rank]}")
            need *= _cells(kind, rank, shape[d])
            d += rank
        if len(pool) != need:
            raise ValueError(f"{cls.__name__} of shape {shape} stores {need} cells, not {len(pool)}")
        return cls._make(pool, shape, groups)

    @classmethod
    def _from_dense(cls, array, groups, check):
        array = np.asarray(array)
        if sum(rank for _, rank in groups) != array.ndim:
            raise ValueError(f"{cls.__name__}: the groups {groups} have {sum(r for _, r in groups)} axes, and the array "
                             f"{array.ndim}")
        _check_dtype(cls, array.dtype, groups)
        block, before, d = array, 1, 0
        for kind, rank in groups:
            sides = array.shape[d:d + rank]
            if len(set(sides)) > 1:
                raise ValueError(f"not {kind}: axes of lengths {sides}")
            n = sides[0]
            block = _pack(block.reshape(before, *sides, math.prod(array.shape[d + rank:])), kind, rank, n)
            before *= _cells(kind, rank, n)
            d += rank
        self = cls._make(np.array(block, order="C").reshape(-1), array.shape, groups)
        if check:
            self._check_claim(array)
        return self

    def _check_claim(self, array):
        """Is `array` exactly what the stored cells stand for? (A missing value stands for itself.)"""
        want = self.to_dense()
        wrong = ~((want == array) | ((want != want) & (array != array)))
        if wrong.any():
            at = tuple(int(i) for i in np.unravel_index(np.argmax(wrong), wrong.shape))
            raise ValueError(f"not {self._claim()}: cell {at} is {array[at]}, where the claim needs {want[at]}")
        d = 0
        for kind, rank in self._groups:
            if kind == "hermitian" and np.iscomplexobj(array):
                diagonal = np.diagonal(array, axis1=d, axis2=d + 1).imag
                if diagonal.any():
                    raise ValueError(f"not {self._claim()}: a diagonal cell has the imaginary part "
                                     f"{diagonal[diagonal != 0][0]}, and a Hermitian diagonal is real")
            d += rank

    def _claim(self):
        return " by ".join(kind for kind, _ in self._groups)

    pool = property(lambda self: self._pool)
    shape = property(lambda self: self._shape)
    groups = property(lambda self: self._groups)
    dtype = property(lambda self: self._pool.dtype)
    ndim = property(lambda self: len(self._shape))
    size = property(lambda self: math.prod(self._shape))

    def to_dense(self):
        """The whole array as a new ndarray."""
        block, after = self._pool.reshape(self._stored_shape()), 1
        for g in reversed(range(len(self._groups))):       # the last group first: what follows it is dense already
            kind, rank = self._groups[g]
            first = sum(r for _, r in self._groups[:g])
            before = math.prod(self._stored_shape()[:g])
            n = self._shape[first]
            block = _expand(block.reshape(before, _cells(kind, rank, n), after), kind, rank, n)
            after *= n**rank
        dense = block.reshape(self._shape)
        return dense.copy() if np.may_share_memory(dense, self._pool) else dense

    def _stored_shape(self):
        firsts = itertools.accumulate((r for _, r in self._groups), initial=0)
        return tuple(_cells(kind, rank, self._shape[d]) for (kind, rank), d in zip(self._groups, firsts))

    def __repr__(self):
        return f"<{type(self).__name__} {self._shape} {self.dtype}, {len(self._pool)} stored cells>"

    def __len__(self):
        return self._shape[0]

    def __iter__(self):
        return iter(self.__array__())

    def __getitem__(self, index):
        if isinstance(index, tuple) and len(index) == self.ndim and all(
                isinstance(i, (int, np.integer)) and not isinstance(i, bool) for i in index):
            return self._cell([operator.index(i) for i in index])
        return self.__array__()[index]

    def _cell(self, index):
        for d, (i, n) in enumerate(zip(index, self._shape)):
            if not -n <= i < n:
                raise IndexError(f"index {i} is out of bounds for axis {d} with size {n}")
            index[d] = i % n
        at, d, value_of = 0, 0, []
        for kind, rank in self._groups:
            n = self._shape[d]
            place = (index[d], False) if kind == "dense" else _place(kind, rank, n, index[d:d + rank])
            if place is None:
                return self.dtype.type(0)
            at = at * _cells(kind, rank, n) + place[0]
            value_of.append((kind, place[1]))
            d += rank
        value = self._pool[at]
        for kind, odd in value_of:
            value = _mirror(kind, value, odd)
        return value

    # NumPy's protocols. A dense copy made here was not asked for by name, so a large one warns.

    def __array__(self, dtype=None, copy=None):
        if copy is False:
            raise ValueError(f"a {type(self).__name__} has no dense memory to share: the array is a copy")
        bytes_ = self.size * self.dtype.itemsize
        if bytes_ > DENSE_WARNING:
            warnings.warn(f"a dense copy of {self!r} takes {bytes_ / 2**20:.0f} MiB; .to_dense() makes one without this "
                          "warning", RuntimeWarning, stacklevel=3)
        dense = self.to_dense()
        return dense if dtype is None else dense.astype(dtype, copy=False)

    def __array_function__(self, func, types, args, kwargs):
        return func(*_dense(args), **_dense(kwargs))

    def __array_ufunc__(self, ufunc, method, *inputs, **kwargs):
        if any(isinstance(o, BladeArray) for o in kwargs.get("out") or ()):
            return NotImplemented
        if method == "__call__" and not kwargs:
            kept = _packed_arithmetic(ufunc, inputs)
            if kept is not None:
                return kept
        return getattr(ufunc, method)(*_dense(inputs), **_dense(kwargs))


def _packed_arithmetic(ufunc, inputs):
    """The result in packed form where its class is certain: `-a`, `a * s`, `s * a`, `a / s` for a real scalar s, and
    `a + b`, `a - b` of one layout. None: compute it on dense copies.

    The result is of the library's class even for a subclass, which may promise more than arithmetic keeps (the
    negative of a covariance is not one)."""
    packed = [x for x in inputs if isinstance(x, BladeArray)]
    first = packed[0]
    if ufunc is np.negative:
        good = True
    elif ufunc is np.multiply:
        good = len(packed) == 1 and any(_real_scalar(x) for x in inputs)
    elif ufunc is np.true_divide:
        good = len(packed) == 1 and _real_scalar(inputs[1])
    elif ufunc is np.add or ufunc is np.subtract:
        good = len(packed) == 2 and first._groups == packed[1]._groups and first._shape == packed[1]._shape
    else:
        good = False
    if not good:
        return None
    pool = ufunc(*[x._pool if isinstance(x, BladeArray) else x for x in inputs])
    # A mirrored cell is computed from the stored one's result, which equals computing it from the mirrored value while
    # negation and conjugation commute with the operation: not across a change of kind (the smallest int64 is its own
    # negative, and its float is not).
    exact = all(kind in ("symmetric", "dense") for kind, _ in first._groups) or all(x.dtype.kind == pool.dtype.kind for x in packed)
    if not exact or pool.dtype.name not in BY_NUMPY:
        return None
    return class_of(first._groups)._make(pool, first._shape, first._groups)


def _check_dtype(cls, dtype, groups):
    if dtype.name not in BY_NUMPY or not dtype.isnative:
        raise TypeError(f"{cls.__name__}: element type {dtype} is none of {', '.join(BY_NUMPY)}")
    if dtype == bool and any(kind == "antisymmetric" for kind, _ in groups):
        raise TypeError(f"{cls.__name__}: a bool has no negative, so it has no antisymmetric array")


class _OneGroup(BladeArray):
    """All axes form one group."""
    _kind = None

    @classmethod
    def from_pool(cls, pool, n, rank=2):
        """The array over `n` positions per axis whose stored cells are `pool`. No copy, and no check of the values."""
        _check_rank(cls, rank)
        return cls._checked(pool, (operator.index(n),) * rank, ((cls._kind, rank),))

    @classmethod
    def from_dense(cls, array, check=True):
        """The stored half of `array`, copied. The other half must be what the class says, exactly; check=False trusts
        it unread."""
        array = np.asarray(array)
        _check_rank(cls, array.ndim)
        return cls._from_dense(array, ((cls._kind, array.ndim),), check)


def _check_rank(cls, rank):
    if not (rank == 2 if cls._kind == "hermitian" else 2 <= rank <= 16):
        raise ValueError(f"a {cls.__name__} has {'2 axes' if cls._kind == 'hermitian' else '2 to 16 axes'}, not {rank}")


class SymmetricArray(_OneGroup):
    """Equal cells under every reordering of the indices: `SymIdx<r, I>`."""
    _kind = "symmetric"


class AntisymmetricArray(_OneGroup):
    """The sign changes when two indices are exchanged, so the diagonal is zero and not stored: `AntisymIdx<r, I>`."""
    _kind = "antisymmetric"


class HermitianArray(_OneGroup):
    """Cell (j, i) is the conjugate of cell (i, j); the upper triangle is stored: `HermitianIdx<I>`."""
    _kind = "hermitian"


class MixedArray(BladeArray):
    """Several groups of axes, such as a symmetric pair and a dense axis: `SymIdx<2, I>, J`.

    `groups` lists them in axis order: ("symmetric", 2), ("antisymmetric", r), ("hermitian", 2), ("dense", 1)."""

    @classmethod
    def from_pool(cls, pool, shape, groups):
        groups = _check_groups(groups)
        shape = tuple(operator.index(n) for n in shape)
        if sum(rank for _, rank in groups) != len(shape):
            raise ValueError(f"the groups {groups} have {sum(r for _, r in groups)} axes, and the shape {len(shape)}")
        return cls._checked(pool, shape, groups)

    @classmethod
    def from_dense(cls, array, groups, check=True):
        return cls._from_dense(array, _check_groups(groups), check)


def _check_groups(groups):
    groups = tuple((kind, rank) for kind, rank in groups)
    for kind, rank in groups:
        if not ((kind == "dense" and rank == 1) or (kind == "hermitian" and rank == 2)
                or (kind in ("symmetric", "antisymmetric") and isinstance(rank, int) and rank >= 2)):
            raise ValueError(f"no such group of axes: {(kind, rank)!r}")
    return groups


def class_of(groups):
    """The class of an array with these groups; None when every axis is dense."""
    if all(kind == "dense" for kind, _ in groups):
        return None
    if len(groups) > 1:
        return MixedArray
    return {"symmetric": SymmetricArray, "antisymmetric": AntisymmetricArray, "hermitian": HermitianArray}[groups[0][0]]
