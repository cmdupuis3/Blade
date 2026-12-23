"""xarray objects at the boundary: a dimension is a named axis, and labels come back on the result.

The labels never decide a value. The Blade function runs on the plain arrays; what the labels decide is which axis is
which (by name, never by position), whether two arguments may meet at all (equal coordinates, never aligned), and
under `units=True` which Blade type an argument has. This module imports xarray only when it sees one of its objects.
"""

import inspect
import keyword
import re
import warnings

import numpy as np

from ._adapt import resolver
from ._compiler import build
from ._errors import BladeCompileError, BladeError
from ._types import _NAME, BY_NUMPY, ArrayType, Axis, DType, MutType, Type

_UNIT_TEXT = re.compile(r"[\w .*/^()-]+", re.ASCII)     # what can stand inside `Float64<...>` and not end it


@resolver
def _find(kind):
    if not any(str(c.__module__).partition(".")[0] == "xarray" for c in kind.__mro__):
        return None
    import xarray
    return _call if issubclass(kind, xarray.DataArray) else _dataset if issubclass(kind, xarray.Dataset) else None


# ---- Datasets ----------------------------------------------------------------------------------------------------

def _dataset(function, args):
    raise TypeError(f"{function.__name__}: a Dataset stands for the arguments its variables are named after, so it is "
                    "the only positional argument; pass the others by keyword")


def _variables(function, dataset, kwargs):
    """The keyword arguments a Dataset stands for. A keyword of the call goes before a variable of that name."""
    if function._signature is None:
        raise TypeError(f"{function.__name__}: a Dataset gives its variables by name, so the parameters need names: "
                        "bind the function with @module.function")
    given = {}
    for p in function._signature.parameters.values():
        if p.name in kwargs:
            continue
        if p.name in dataset.variables:
            given[p.name] = dataset[p.name]
        elif p.default is p.empty:
            raise TypeError(f"{function.__name__}: the Dataset has no variable `{p.name}`; it has "
                            f"{', '.join(map(str, dataset.data_vars)) or 'none'}")
    return (), {**given, **kwargs}


_dataset.spread = _variables


# ---- A call ------------------------------------------------------------------------------------------------------

class _Labelled:
    """One DataArray argument, its dimensions in the order the Blade function reads them."""

    def __init__(self, name, given, array, mut):
        self.name = name
        self.given = given          # the caller's own object
        self.array = array
        self.memory = array.data
        self.mut = mut
        self.unit = None


def _call(function, args):
    import xarray as xr

    module, target = function._module, function._target
    declared = module.exports.get(target)
    if declared is not None and len(declared["params"]) != len(args):
        declared = None             # `derive` refuses the count
    params = declared["params"] if declared else [{"index": None}] * len(args)
    if function._signature is not None:
        annotations = dict(function._types)
    else:
        annotations = dict.fromkeys(_parameter_names(params))

    labelled, plain = {}, []
    for (name, annotation), value, param in zip(annotations.items(), args, params):
        if isinstance(value, xr.Dataset):
            _dataset(function, args)
        if isinstance(value, xr.DataArray):
            labelled[name] = _opened(xr, name, annotation, value, param.get("mut", False))
            value = labelled[name].memory
        plain.append(value)
    _same_coordinates(labelled.values())

    axis_of = {a.name: a.name for t in annotations.values() for a in getattr(_inner(t), "axes", ())}
    for arg in labelled.values():
        for dim in arg.array.dims:
            if dim not in axis_of:
                axis_of[dim] = _axis_name(dim, axis_of.values())
    dim_of = {axis: dim for dim, axis in axis_of.items()}

    types = dict(annotations)
    for (name, annotation), param in zip(annotations.items(), params):
        arg = labelled.get(name)
        if arg is None:
            continue
        dtype = getattr(_inner(annotation), "dtype", _inner(annotation)) or BY_NUMPY[arg.array.dtype.name]
        if function._units and dtype.numpy != "bool" and param["index"] is None:
            arg.unit = _unit(module, name, arg.given)
            dtype = DType(f"{dtype.blade}<{arg.unit}>", dtype.numpy)
        elif annotation is not None:
            continue
        t = ArrayType(dtype, tuple(Axis(axis_of[d]) for d in arg.array.dims)) if arg.array.ndim else dtype
        types[name] = MutType(t) if arg.mut else t

    try:
        bound = _binding(function, annotations, types, declared)
        result, entry = bound._described(tuple(plain))
    except BladeError as e:
        raise _in_dimension_names(e, dim_of) from None

    names = _ResultNames(function, declared, types, plain, dim_of)
    returns = function._signature.return_annotation if function._signature is not None else None
    if returns is inspect.Signature.empty:
        returns = None

    def put_back(value, shape, want):
        if shape["kind"] == "none":
            return None
        if shape["kind"] == "tuple":
            wants = want if isinstance(want, tuple) else [None] * len(value)
            return tuple(put_back(v, s, w) for v, s, w in zip(value, shape["items"], wants))
        for arg in labelled.values():
            if arg.mut and value is arg.memory:
                return arg.given
        attrs = {}
        if function._units:
            if shape["unit"] is not None:
                attrs["units"] = shape["unit"]
            elif shape["dtype"].startswith(("float", "complex")) and any(a.unit not in (None, "1") for a in labelled.values()):
                warnings.warn(f"{function.__name__}: Blade does not say what unit this result has, so it carries none "
                              "(a generic function on the way lost it, or its declared type has none)", stacklevel=4)
        if shape["kind"] == "scalar":
            return xr.DataArray(value, attrs=attrs) if attrs else value
        return _with_labels(xr, value, names.of(shape, want, value.shape), labelled.values(), attrs)

    return put_back(result, entry["result"], returns)


def _inner(annotation):
    return annotation.inner if isinstance(annotation, MutType) else annotation


def _parameter_names(params):
    """Names for an undecorated call: the file's own where it gives the function its types, else `arg0`, `arg1`."""
    own = [p.get("name", "") for p in params]
    good = len(set(own)) == len(own) and all(_NAME.match(n) and not keyword.iskeyword(n) for n in own)
    return own if good else [f"arg{i}" for i in range(len(params))]


def _axis_name(dim, taken):
    """An axis name for a dimension: its own when that is an identifier, else one spelled from it. The caller keeps
    the table that leads back."""
    name = dim if isinstance(dim, str) and _NAME.match(dim) else re.sub(r"\W", lambda m: f"_{ord(m[0]):x}_", str(dim), flags=re.ASCII)
    if not _NAME.match(name):
        name = "_" + name
    while name in taken:
        name += "_"
    return name


def _in_dimension_names(error, dim_of):
    """The same failure with the dimensions' own names, for those that could not be axis names as they were."""
    message = error.message
    for axis, dim in dim_of.items():
        if axis != dim:
            message = re.sub(rf"\b{re.escape(axis)}\b", lambda _: str(dim), message)
    return error if message == error.message else type(error)(error.code, message, error.where, error.trace)


def _opened(xr, name, annotation, value, mut):
    """The checks one DataArray can be held to alone, and its dimensions in declared order."""
    mut, inner = mut or isinstance(annotation, MutType), _inner(annotation)
    if value.chunks is not None:
        raise TypeError(f"argument `{name}` is a chunked (dask) array: pass `.compute()` of it")
    for index in value.xindexes.values():
        if isinstance(index, xr.indexes.PandasMultiIndex):
            raise TypeError(f"argument `{name}`: dimension `{index.dim}` has a MultiIndex, which has no single coordinate "
                            "to compare and give back: unstack it or call .reset_index() first")
    if value.dtype.name not in BY_NUMPY:
        raise TypeError(f"argument `{name}` has element type {value.dtype}, which Blade does not take: "
                        f"use one of {', '.join(BY_NUMPY)}")
    if isinstance(inner, Type):
        raise TypeError(f"argument `{name}` is a DataArray, and {annotation!r} does not say which axis is which "
                        "dimension: annotate it with Array[...] (and units=True for units), or pass its .values")
    if inner is None:
        array = value
    elif isinstance(inner, (ArrayType, DType)):
        want = [a.name for a in getattr(inner, "axes", ())]
        missing = [d for d in want if d not in value.dims]
        extra = [d for d in value.dims if d not in want]
        if missing or extra or len(want) != value.ndim:
            what = (f"has no dimension `{missing[0]}`" if missing else f"has the dimension `{extra[0]}` too" if extra
                    else "is asked for one dimension twice, which a DataArray cannot have")
            raise TypeError(f"argument `{name}` {what}: it is over ({', '.join(map(str, value.dims))}), and the "
                            f"annotation says ({', '.join(want)})")
        if mut and list(value.dims) != want:
            raise ValueError(f"argument `{name}` is written by the function, so it cannot be transposed: it is over "
                             f"({', '.join(value.dims)}), and the annotation says ({', '.join(want)})")
        array = value.transpose(*want)
    else:
        raise TypeError(f"argument `{name}` is a DataArray, and {annotation!r} takes none: pass its .values")
    if mut:
        if isinstance(value.variable, xr.IndexVariable):
            raise ValueError(f"argument `{name}` is written by the function, and an index coordinate cannot be")
        array = value.load()        # a file not read yet: read into the caller's object, so that the writes land there
    if not isinstance(array.data, np.ndarray):
        raise TypeError(f"argument `{name}` is a DataArray over {type(array.data).__name__}, not over a numpy.ndarray: "
                        "convert it first")
    return _Labelled(name, value, array, mut)


# ---- Coordinates ---------------------------------------------------------------------------------------------------

def _same_coordinates(arguments):
    """Arguments that share a dimension have the same coordinate values on it, or none of them has any."""
    first = {}
    for arg in arguments:
        for dim in arg.array.dims:
            here = arg.array.coords[dim] if dim in arg.array.coords else None
            if dim not in first:
                first[dim] = (arg.name, here)
                continue
            name, there = first[dim]
            if here is None and there is None:
                continue
            if here is None or there is None:
                has, lacks = (name, arg.name) if here is None else (arg.name, name)
                raise ValueError(f"dimension `{dim}`: `{has}` has coordinates and `{lacks}` has none. Give both the same, "
                                 f"or drop them with .drop_vars({dim!r})")
            if here is there or there.variable.equals(here.variable):
                continue
            a, b = there.values, here.values
            if len(a) != len(b):
                raise ValueError(f"dimension `{dim}`: `{name}` has {len(a)} coordinate values and `{arg.name}` has {len(b)}. "
                                 "Arguments are never aligned: select the common part first (xarray.align)")
            for i, (p, q) in enumerate(zip(a, b)):
                if not (p == q or (p != p and q != q)):
                    raise ValueError(f"dimension `{dim}`: the coordinates of `{name}` and `{arg.name}` differ first at "
                                     f"position {i}: {p} and {q}. Arguments are never aligned: select the common part "
                                     "first (xarray.align)")


def _with_labels(xr, value, dims, arguments, attrs):
    """`value` as a DataArray over `dims`; a repeated dimension is numbered, `station`, `station_2`."""
    names, places = [], {}                      # dimension -> [(its name here, suffix)]
    for dim in dims:
        name, k = dim, 1
        while name in names or (k > 1 and name in dims):
            k += 1
            name = f"{dim}_{k}"
        names.append(name)
        places.setdefault(dim, []).append((name, f"_{k}" if k > 1 else ""))
    coords, others = {}, {}
    for arg in arguments:
        for label, c in arg.array.coords.items():
            if label in c.dims:
                for name, _ in places.get(label, ()):
                    coords.setdefault(name, xr.Variable((name,), c.variable, c.attrs))
            elif c.ndim and all(d in places for d in c.dims):
                if label not in others:
                    others[label] = c
                elif others[label] is not None and not (others[label].dims == c.dims and others[label].variable.equals(c.variable)):
                    others[label] = None        # the arguments disagree: neither is the result's
    # Coordinates that are no index: along one dimension at each place it has here; over several, only when none repeats.
    for label, c in others.items():
        if c is None:
            continue
        if c.ndim == 1:
            for name, suffix in places[c.dims[0]]:
                new = f"{label}{suffix}" if suffix else label
                if new not in coords and new not in names:
                    coords[new] = xr.Variable((name,), c.variable, c.attrs)
        elif all(len(places[d]) == 1 for d in c.dims) and label not in names:
            coords.setdefault(label, xr.Variable(c.dims, c.variable, c.attrs))
    return xr.DataArray(value, coords=coords, dims=names, attrs=attrs)


class _ResultNames:
    """Which dimension each axis of a result is, and that its length is that dimension's."""

    def __init__(self, function, declared, types, plain, dim_of):
        self.function = function.__name__
        self.dim_of = dim_of
        self.lengths = {}
        self.own = {}               # an axis name of the Blade file -> the dimension an argument has there
        params = declared["params"] if declared else [{"axes": None}] * len(plain)
        for t, value, p in zip(types.values(), plain, params):
            for k, axis in enumerate(getattr(_inner(t), "axes", ())):
                self.lengths[dim_of[axis.name]] = value.shape[k]
                if p["axes"] and p["axes"][k]["name"]:
                    self.own[p["axes"][k]["name"]] = dim_of[axis.name]

    def of(self, shape, want, extents):
        stored = [g["axis"]["name"] for g in shape["groups"] for _ in range(g["rank"])]
        wanted = [a.name for a in want.axes] if isinstance(want, ArrayType) else [None] * len(stored)
        dims = [self._one(k, name, w) for k, (name, w) in enumerate(zip(stored, wanted))]
        lengths = dict(self.lengths)
        for k, (dim, n) in enumerate(zip(dims, extents)):
            if lengths.setdefault(dim, n) != n:
                raise BladeError("", f"{self.function}: axis {k} of the result has length {n}, and dimension `{dim}` has "
                                     f"{lengths[dim]}: it is another axis, so give it another name in the return annotation")
        return dims

    def _one(self, k, name, wanted):
        if name is not None and name.startswith("py_ax_"):
            known = self.dim_of.get(name[len("py_ax_"):])
        else:
            known = self.own.get(name)
        if wanted is not None:
            if known is not None and known != wanted:
                raise TypeError(f"{self.function}: axis {k} of the result is `{known}`, and the return annotation says `{wanted}`")
            return wanted
        if known is not None:
            return known
        if name is None or name.startswith("py_") or name in self.lengths:
            raise TypeError(f"{self.function}: Blade does not say which dimension axis {k} of the result is. Name the "
                            "result's axes in a return annotation: `-> Array[f64, 'station', ...]`")
        return name                 # an index type of the file's own, `Step`


# ---- Units and builds ------------------------------------------------------------------------------------------------

def _unit(module, name, value):
    """The unit `attrs["units"]` names, as `Float64<...>` takes it: a unit the module declares, or an expression of them."""
    text = value.attrs.get("units")
    if text is None or text == "":
        raise TypeError(f"argument `{name}` has no attrs['units'], and units=True asks for one: a unit the Blade module "
                        "declares, or '1' for a plain number")
    if text not in module._units:
        spelled = f"1 * {text}" if isinstance(text, str) and text.isdigit() and text != "1" else text    # `Float64<1000>` is no type
        known = False
        if isinstance(text, str) and _UNIT_TEXT.fullmatch(text):
            module._manifest()      # a file that does not compile says so itself
            try:
                probe = build(module._path, module._digest, f"function py_fn_unit(py_a_x: Float64<{spelled}>) = py_a_x\n",
                              ["py_fn_unit"], compile=False)[1]
                known = probe["exports"][0]["params"][0]["unit"] is not None      # None: it named an index type
            except BladeCompileError:
                pass
        module._units[text] = spelled if known else None
    if module._units[text] is None:
        raise TypeError(f"argument `{name}` has attrs['units'] = {text!r}, which is no unit the Blade module declares, nor "
                        "an expression of its units (`meters / seconds`)")
    return module._units[text]


def _binding(function, annotations, types, declared):
    """The function bound with `types`, made once for each combination."""
    if all(types[n] is annotations[n] for n in types) and function._signature is not None:
        return function
    key = tuple(None if t is annotations[n] else (getattr(_inner(t), "dtype", _inner(t)).blade, *(a.name for a in getattr(_inner(t), "axes", ())))
                for n, t in types.items())
    if key not in function._bindings:
        if function._units and declared is not None:
            _check_units(function, types, declared["params"])
        returns = {} if function._signature is None else {"returns": function._signature.return_annotation}
        function._bindings[key] = function.derive(types, **returns)
    return function._bindings[key]


def _check_units(function, types, params):
    """A function that has its types from the file is called as it stands, so the units are held to its declaration by
    a call that is checked and never built. An index into an axis has no unit: any stands for it there."""
    given, passed = [], []
    for (name, t), p in zip(types.items(), params):
        axes = [f"Idx<{a['extent']}>" if a["extent"] is not None else "Idx<py_n_%s>" % a["name"].replace(".", "_")
                for a in p["axes"] or ()]
        if p["index"] is not None:
            space = p["index"]["name"] or f"Idx<{p['index']['extent']}>"
            passed.append("[" * len(axes) + f"(0 : {space})" + "]" * len(axes))
            continue
        elem = getattr(getattr(_inner(t), "dtype", _inner(t)), "blade", BY_NUMPY[p["dtype"]].blade)
        given.append(f"py_a_{name}: {'mut ' if p['mut'] else ''}" + (f"Array<{elem} like {', '.join(axes)}>" if axes else elem))
        passed.append(f"py_a_{name}")
    export, module = f"py_fn_{function._target}", function._module
    build(module._path, module._digest,
          f"function {export}({', '.join(given)}) = {function._target}({', '.join(passed)})\n", [export], compile=False)
