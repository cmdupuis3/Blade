"""One built library: loading it, and calling an export with the boundary's checks.

The library checks what depends on values (lengths, index ranges, missing values, overlap with a written argument).
What depends on types is checked here, before the call: element type, rank, memory layout.
"""

import ctypes
import os

import numpy as np

from ._arrays import BladeArray, class_of
from ._compiler import library_file
from ._errors import BladeError
from ._types import demangle

_CODES = {"int32": 0, "int64": 1, "float32": 2, "float64": 3, "complex64": 4, "complex128": 5, "bool": 6}
_DTYPES = {code: np.dtype(name) for name, code in _CODES.items()}


class _CArray(ctypes.Structure):
    """`blade_array` in src/cpp/blade_library.hpp."""
    _fields_ = [("data", ctypes.c_void_p), ("rank", ctypes.c_int32), ("dtype", ctypes.c_int32),
                ("check_missing", ctypes.c_int32), ("alias", ctypes.c_int32), ("packed", ctypes.c_int32),
                ("reserved", ctypes.c_int32), ("cells", ctypes.c_int64), ("extents", ctypes.c_int64 * 16)]


class _Owner:
    """Holds one result's memory until the last array over it is gone."""

    def __init__(self, pointer, shape, dtype, release):
        self._pointer = pointer
        self._release = release
        self.__array_interface__ = {"version": 3, "data": (pointer, False), "shape": shape, "typestr": dtype.str}

    def __del__(self):
        self._release(self._pointer)


def _article(name):
    return ("an " if name[0] in "aeiou" else "a ") + name


def _scalar(value, param):
    """A Python or NumPy scalar as a 0-d array of the parameter's type. Nothing is converted across int, float, bool."""
    name, want = param["name"], param["dtype"]
    if isinstance(value, np.ndarray) and value.ndim == 0:
        value = value[()]
    if isinstance(value, np.generic):
        if value.dtype == np.dtype(want):
            return np.array(value)
    elif isinstance(value, bool):
        if want == "bool":
            return np.array(value)
    elif isinstance(value, int):
        if want in ("int32", "int64"):
            info = np.iinfo(want)
            if not info.min <= value <= info.max:
                raise OverflowError(f"argument `{name}`: {value} does not fit {want}")
            return np.array(value, want)
        if want in ("float32", "float64", "complex64", "complex128"):
            raise TypeError(f"argument `{name}` is {want}, not int: write {value}.0")
    elif isinstance(value, float):
        if want in ("float32", "float64"):
            out = np.array(value, "float64")
            with np.errstate(over="ignore"):
                narrow = out.astype(want)
            if np.isinf(narrow) and not np.isinf(out):
                raise OverflowError(f"argument `{name}`: {value} does not fit {want}")
            return narrow
    elif isinstance(value, complex):
        if want in ("complex64", "complex128"):
            return np.array(value, want)
    if isinstance(value, np.ndarray):
        got = f"an array of {value.ndim} dimensions"
    elif isinstance(value, np.generic):
        got = value.dtype.name
    else:
        got = type(value).__name__
    raise TypeError(f"argument `{name}` is {_article(want)} scalar, not {got}")


def _array(value, param):
    """`value` as C-ordered memory of the parameter's type: itself when it already is, else a copy."""
    name, want, rank = param["name"], _DTYPES[_CODES[param["dtype"]]], len(param["axes"])
    if isinstance(value, np.ma.MaskedArray):
        raise TypeError(f"argument `{name}` is a masked array, and the mask would be lost: fill it, or pass its valid cells")
    if isinstance(value, BladeArray):
        raise TypeError(f"argument `{name}` is a dense array in Blade, and a {type(value).__name__} is packed: pass .to_dense()")
    if not isinstance(value, np.ndarray):
        raise TypeError(f"argument `{name}` needs a numpy.ndarray, not {type(value).__name__}")
    if value.dtype != want:
        raise TypeError(f"argument `{name}` is {_article(want.name)} array, not {value.dtype}: "
                        f"convert it with .astype({want.name!r})")
    if value.ndim != rank:
        raise TypeError(f"argument `{name}` has {rank} axes ({', '.join(a['name'] or '?' for a in param['axes'])}), "
                        f"not {value.ndim}")
    return _laid_out(value, param)


def _groups(entry):
    """The groups of a parameter or a result of the manifest, as BladeArray.groups has them."""
    return tuple((g["class"], g["rank"]) for g in entry["groups"])


def describe_groups(groups):
    kinds = [f"{kind} group of {rank} axes" if kind != "dense" else "dense axis" for kind, rank in groups]
    return "an array of one " + " and one ".join(kinds)


def _pool(value, param):
    """The pool of a packed argument, as C-ordered memory of the parameter's type."""
    name, want, groups = param["name"], param["dtype"], _groups(param)
    cls = class_of(groups).__name__
    if not isinstance(value, BladeArray):
        raise TypeError(f"argument `{name}` needs a blade.{cls} ({describe_groups(groups)}), not {type(value).__name__}: "
                        f"blade.{cls}.from_dense(...) makes one")
    if value.groups != groups:
        raise TypeError(f"argument `{name}` is {describe_groups(groups)} in Blade, not {describe_groups(value.groups)}")
    if value.dtype != np.dtype(want):
        raise TypeError(f"argument `{name}` is {_article(want)} array, not {value.dtype}")
    return _laid_out(value.pool, param)


def _laid_out(value, param):
    """`value` when its memory is C-contiguous and aligned, else a copy that is; for a written argument, an error."""
    name = param["name"]
    if param["mut"]:
        if not value.flags.writeable:
            raise ValueError(f"argument `{name}` is written by the function, and this array is read-only")
        if not (value.flags.c_contiguous and value.flags.aligned):
            raise ValueError(f"argument `{name}` is written by the function, so it cannot be copied: "
                             "pass a C-ordered contiguous array")
        return value
    if value.flags.c_contiguous and value.flags.aligned:
        return value
    return np.require(value, requirements=["C", "A"])


class Export:
    """One function of a library."""

    def __init__(self, library, entry):
        self.entry = entry
        self.params = [dict(p, name=demangle(p["name"]), axes=p["axes"] and [dict(a, name=a["name"] and demangle(a["name"])) for a in p["axes"]])
                       for p in entry["params"]]
        self._library = library
        self._packed = [any(g["class"] != "dense" for g in p["groups"]) for p in self.params]
        self._call = getattr(library.dll, entry["symbol"])
        self._call.restype = ctypes.c_int32
        self._call.argtypes = [ctypes.c_void_p, ctypes.c_void_p]

    def __call__(self, args, check_missing, returns=None):
        """`returns`: what a packed result becomes: "dense", a BladeArray class, or None for the library's own class."""
        if len(args) != len(self.params):
            raise TypeError(f"{demangle(self.entry['name'])}() takes {len(self.params)} arguments, not {len(args)}")
        given = (_CArray * max(1, len(args)))()
        held = []                       # the memory `given` points into lives until the call returns
        for slot, value, param, packed in zip(given, args, self.params, self._packed):
            memory = _scalar(value, param) if param["axes"] is None else _pool(value, param) if packed else _array(value, param)
            held.append(memory)
            slot.data = memory.ctypes.data
            slot.dtype = _CODES[param["dtype"]]
            slot.check_missing = check_missing
            shape = value.shape if packed else memory.shape
            slot.rank = len(shape)
            slot.extents[:len(shape)] = shape
            if packed:
                slot.packed, slot.cells = 1, len(memory)
        out = (_CArray * max(1, self.entry["slots"]))()
        if returns != "dense":
            for slot in out:
                slot.packed = 1
        if self._call(given, out):
            raise self._library.failure()
        return self._result(self.entry["result"], iter(out), args, returns)

    def _result(self, shape, slots, args, returns=None):
        kind = shape["kind"]
        if kind == "none":
            return None
        if kind == "tuple":
            return tuple(self._result(item, slots, args) for item in shape["items"])
        slot = next(slots)
        if slot.alias:
            return args[slot.alias - 1]     # the caller's own array, handed back
        extents = tuple(slot.extents[:slot.rank])
        if slot.packed:
            owner = _Owner(slot.data, (slot.cells,), _DTYPES[slot.dtype], self._library.release)
            groups = _groups(shape)
            return (returns or class_of(groups))._make(np.asarray(owner), extents, groups)
        owner = _Owner(slot.data, extents, _DTYPES[slot.dtype], self._library.release)
        array = np.asarray(owner)
        return array[()] if kind == "scalar" else array


class Library:
    def __init__(self, home, manifest):
        # Only for this load: a directory left on the search list would answer for every later import too.
        found = [os.add_dll_directory(d) for d in manifest["runtime_dirs"]] if hasattr(os, "add_dll_directory") else []
        try:
            self.dll = ctypes.CDLL(str(library_file(home)))
        except OSError as e:
            raise BladeError("", f"cannot load the built library {library_file(home)}: {e}") from e
        finally:
            for d in found:
                d.close()
        self.release = self.dll.blade_release
        self.release.argtypes = [ctypes.c_void_p]
        self.release.restype = None
        self.dll.blade_live_blocks.restype = ctypes.c_int64
        self.dll.blade_module_blocks.restype = ctypes.c_int64
        for part in ("code", "message", "where", "trace"):
            getattr(self.dll, f"blade_failure_{part}").restype = ctypes.c_char_p
        self.exports = {e["name"]: Export(self, e) for e in manifest["exports"]}

    def failure(self):
        code, message, where, trace = (
            getattr(self.dll, f"blade_failure_{part}")().decode("utf-8", "replace") for part in ("code", "message", "where", "trace"))
        frames = [demangle(f) for f in trace.splitlines() if not f.startswith("py_fn_")]
        return BladeError(code, demangle(message), where, frames)
