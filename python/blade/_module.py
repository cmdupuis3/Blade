"""A loaded Blade file, and the Python functions bound to it."""

import functools
import inspect
import threading
from pathlib import Path

import numpy as np

from ._adapt import adapter_for, spread
from ._arrays import BladeArray, class_of
from ._compiler import build, cache_dir, digest
from ._errors import BladeCompileError, BladeError
from ._library import Library, describe_groups
from ._types import BY_NUMPY, ArrayType, DType, MutType, PackedType, Type, check_name, packed_index


def load(path, *, check_missing=True, units=False):
    """Load a Blade file. Nothing is compiled until a function is called (or `.compile()` is).

    check_missing=False skips the scan that refuses NaN and infinity in the arguments. units=True gives every labelled
    argument the unit its attrs["units"] names, so Blade checks units at the call, and labels the result with its unit."""
    path = Path(path).resolve()
    return Module(path, path.read_bytes(), check_missing, units)


def source(text, *, check_missing=True, units=False):
    """A Blade module from text, for short examples and notebooks. It can import the standard library only."""
    data = text.encode("utf-8")
    home = cache_dir() / "sources" / digest(data)[:32]
    path = home / "inline.blade"
    if not path.is_file() or path.read_bytes() != data:
        home.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    return Module(path.resolve(), data, check_missing, units)


class Module:
    """`module.name(...)` calls a function of the file; `@module.function` gives one named, typed parameters."""

    def __init__(self, path, data, check_missing, units=False):
        self._path = path
        self._digest = digest(data)
        self._check_missing = check_missing
        self._lock = threading.RLock()
        self._own = None
        self._own_library = None
        self._undeclared = {}
        self._with_units = bool(units)
        self._units = {}        # attrs["units"] text -> the type argument it becomes, None when it is no unit of the module

    def __repr__(self):
        return f"<blade module {str(self._path)!r}>"

    def __getattr__(self, name):
        if name.startswith("_"):
            raise AttributeError(name)
        with self._lock:
            if name not in self._undeclared:
                self._undeclared[name] = Function(self, name, None, self._check_missing, units=self._with_units)
            return self._undeclared[name]

    @property
    def exports(self):
        """The manifest entry of every function with concrete parameter types."""
        return {e["name"]: e for e in self._manifest()["exports"]}

    @property
    def skipped(self):
        """The functions with concrete parameter types that cannot be called from outside, each with the reason."""
        return {s["name"]: s["reason"] for s in self._manifest()["skipped"]}

    def _manifest(self):
        with self._lock:
            if self._own is None:
                self._own = build(self._path, self._digest, compile=False)[1]
            return self._own

    def _library(self):
        with self._lock:
            if self._own_library is None:
                self._own_library = Library(*build(self._path, self._digest))
            return self._own_library

    def function(self, declaration=None, *, name=None, check_missing=None, units=None):
        """Decorator: bind the Blade function of this name (or `name=`) with the types the annotations give."""
        check = self._check_missing if check_missing is None else check_missing
        with_units = self._with_units if units is None else units

        def bind(declared):
            return Function(self, name or declared.__name__, declared, check, units=with_units)
        return bind if declaration is None else bind(declaration)


def _written_out(result):
    """A result with every packed array in it written out in full: labels go on plain arrays."""
    if isinstance(result, tuple):
        return tuple(_written_out(r) for r in result)
    return result.to_dense() if isinstance(result, BladeArray) else result


def _stub(): ...
def _stub_with_doc():
    """doc"""


_EMPTY_BODIES = {_stub.__code__.co_code, _stub_with_doc.__code__.co_code}


class _Version:
    """One built function and how a call reaches it."""

    def __init__(self, export, returns=None, takes=None):
        self.entry = export.entry
        self.params = export.params
        self._export = export
        self._returns = returns     # what a packed result becomes (Export.__call__)
        self._takes = takes         # the arguments it takes, by position, when one array fills several of the call's

    def __call__(self, args, check_missing):
        if self._takes is not None:
            args = [args[i] for i in self._takes]
        return self._export(args, check_missing, self._returns)


class Function:
    """A Blade function callable from Python. Each combination of element types, and of arguments that are one and the
    same array, is compiled once and kept: Blade keeps the triangle of `cross(a, a)` only when it sees one name twice."""

    def __init__(self, module, target, declared, check_missing, types=None, returns=inspect.Signature.empty,
                 units=False):
        self._module = module
        self._target = check_name(target, "a Blade function's name")
        self._check_missing = bool(check_missing)
        self._built = {}
        self._units = bool(units)
        self._bindings = {}     # this function with the types labelled arguments gave it (_xarray.py)
        self._only = None       # the version every call uses, once no argument can select another
        self._fixed = None      # the type text of every parameter, when the annotations give them all
        self._signature = None
        self._types = {}
        self.__name__ = self.__qualname__ = target
        if declared is not None:
            if declared.__code__.co_code not in _EMPTY_BODIES:
                raise TypeError(f"{declared.__name__}: the body must be `...`. The function runs the Blade code; "
                                "Python code here would be ignored")
            functools.update_wrapper(self, declared)
            self._signature = inspect.signature(declared, eval_str=True)
            for p in self._signature.parameters.values():
                if p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD):
                    raise TypeError(f"{declared.__name__}: *{p.name} cannot be a parameter of a Blade function")
                self._types[p.name] = None if p.annotation is p.empty else p.annotation
            _check_annotations(declared.__name__, self._types)
            self.__signature__ = self._signature
        elif types is not None:
            # The same binding without a stub: parameter name -> annotation, in order (`derive`).
            self._types = dict(types)
            _check_annotations(target, self._types)
            kind = inspect.Parameter.POSITIONAL_OR_KEYWORD
            self._signature = self.__signature__ = inspect.Signature(
                [inspect.Parameter(n, kind, annotation=inspect.Parameter.empty if t is None else t) for n, t in self._types.items()],
                return_annotation=returns)

    def __repr__(self):
        return f"<blade function {self._target} of {str(self._module._path)!r}>"

    def __call__(self, *args, **kwargs):
        if len(args) == 1:
            args, kwargs = spread(self, args, kwargs)
        if self._signature is not None:
            bound = self._signature.bind(*args, **kwargs)
            bound.apply_defaults()
            args = tuple(bound.arguments.values())
        elif kwargs:
            raise TypeError(f"{self._target}: name the parameters with @module.function to pass them by keyword")
        for a in args:
            adapter = adapter_for(type(a))
            if adapter is not None:
                return adapter(self, args)
        return self._version(args)(args, self._check_missing)

    def _described(self, args):
        """A call on plain values, and the manifest entry of the version that ran: what an adapter labels a result by."""
        version = self._version(args)
        return _written_out(version(args, self._check_missing)), version.entry

    def derive(self, types, returns=inspect.Signature.empty):
        """This Blade function bound with other annotations: `types` maps each parameter name to one, in order."""
        return Function(self._module, self._target, None, self._check_missing, types=types, returns=returns)

    def compile(self, *args):
        """Build now instead of at the first call. Example arguments are needed only for parameters without an
        annotation."""
        if args or self._signature is None:
            self._version(args)
        else:
            self._version((None,) * len(self._types))
        return self

    def _version(self, args):
        """The compiled function for these arguments' types."""
        if self._only is not None:
            return self._only
        names = list(self._types) if self._signature is not None else [str(i) for i in range(len(args))]
        if self._fixed is None:
            given = [_describe(self._types.get(n), n, a) for n, a in zip(names, args)]
            if self._signature is not None and None not in self._types.values():
                self._fixed = tuple(given)
        else:
            given = list(self._fixed)
        same = _repeated(args, [self._types.get(n) for n in names], given)
        key = (tuple(given), same)
        found = self._built.get(key)
        if found is None:
            with self._module._lock:
                found = self._built.get(key)
                if found is None:
                    found = self._built[key] = self._build(names, given, same)
        return found

    def _build(self, names, given, same):
        own = self._module
        if self._target in own.skipped:
            raise BladeError("BL7001", f"`{self._target}` cannot be called from Python: {own.skipped[self._target]}")
        if self._target in own.exports and not any(_is_text(t) for t in self._types.values()):
            # The file already gives this function its types: call it as it is, and hold the annotations to them.
            if self._signature is not None:
                _check_declaration(self._target, self._types, own.exports[self._target]["params"])
                self._check_return(own.exports[self._target])
            self._only = _Version(own._library().exports[self._target], self._packed_as())
            return self._only
        axes = dict.fromkeys(a.name for t in self._types.values() for a in _axes(t))
        lines = [f"type py_ax_{a} = Idx<py_n_{a}>" for a in axes]
        export = f"py_fn_{self._target}"
        takes = [i for i, first in enumerate(same) if first == i]
        params = ", ".join(f"py_a_{names[i]}: {given[i]}" for i in takes)
        lines.append(f"function {export}({params}) = {self._target}({', '.join(f'py_a_{names[i]}' for i in same)})")
        try:
            built = Library(*build(own._path, own._digest, "\n".join(lines) + "\n", [export])).exports[export]
        except BladeCompileError:
            if len(takes) == len(names):
                raise
            # A declaration that holds for two arrays may not for one (a declared dense result, for one): the version
            # for different arrays is right for equal ones too.
            return self._version_of(names, given)
        self._check_return(built.entry)
        built = _Version(built, self._packed_as(), takes if len(takes) < len(names) else None)
        if self._fixed is not None and not _may_repeat(self._types.values(), given):
            self._only = built
        return built

    def _version_of(self, names, given):
        """The version for these types with every argument an array of its own."""
        same = tuple(range(len(names)))
        key = (tuple(given), same)
        if key not in self._built:
            self._built[key] = self._build(names, given, same)
        return self._built[key]

    def _packed_as(self):
        """What a packed result becomes, by the return annotation (Export.__call__)."""
        want = self._signature.return_annotation if self._signature is not None else None
        if isinstance(want, ArrayType):
            return "dense"
        return want if _is_packed_class(want) and want is not BladeArray else None

    def _check_return(self, entry):
        if self._signature is not None and self._signature.return_annotation is not inspect.Signature.empty:
            _check_result(self._target, self._signature.return_annotation, entry["result"])


def _is_packed_class(annotation):
    return isinstance(annotation, type) and issubclass(annotation, BladeArray)


def _is_array(value):
    return isinstance(value, BladeArray) or (isinstance(value, np.ndarray) and value.ndim > 0)


def _same_array(a, b):
    """Is this one array? The same object, or the same cells of the same memory read the same way."""
    if a is b:
        return True
    if isinstance(a, BladeArray) or isinstance(b, BladeArray):
        return (isinstance(a, BladeArray) and isinstance(b, BladeArray) and a.groups == b.groups and a.shape == b.shape
                and _same_array(a.pool, b.pool))
    # (the type too: a masked view of the same cells is refused, not dropped)
    return (type(a) is type(b) and a.dtype == b.dtype and a.shape == b.shape and a.strides == b.strides
            and a.__array_interface__["data"][0] == b.__array_interface__["data"][0])


def _repeated(args, types, given):
    """For each argument the position of the first one that is the same array, its own for a new array. Two parameters
    take one array only when their types agree; one without an annotation agrees with any, and `given` then holds the
    annotated type for both. A written argument is always its own: the library refuses it as shared memory."""
    same = list(range(len(args)))
    arrays = [i for i, a in enumerate(args) if _is_array(a) and not given[i].startswith("mut ")]
    if len(arrays) < 2:
        return tuple(same)
    typed = {i: types[i] is not None for i in arrays}
    for k, i in enumerate(arrays):
        for j in arrays[:k]:
            if same[j] == j and _same_array(args[j], args[i]) and (given[j] == given[i] or not (typed[i] and typed[j])):
                same[i] = j
                if typed[i] and not typed[j]:
                    given[j], typed[j] = given[i], True
                given[i] = given[j]
                break
    return tuple(same)


def _may_repeat(types, given):
    """Can one array fill two of these fully typed parameters?"""
    arrays = [text for t, text in zip(types, given) if not isinstance(t, DType) and not text.startswith("mut ")]
    return len(set(arrays)) < len(arrays)


def _axes(annotation):
    inner = annotation.inner if isinstance(annotation, MutType) else annotation
    return inner.axes if isinstance(inner, (ArrayType, PackedType)) else ()


def _groups_of(annotation):
    """The groups an array annotation describes, as BladeArray.groups has them."""
    if isinstance(annotation, PackedType):
        return ((annotation.kind, len(annotation.axes)),)
    return (("dense", 1),) * len(annotation.axes)


def _is_text(annotation):
    return isinstance(annotation.inner if isinstance(annotation, MutType) else annotation, Type)


def _check_declaration(function, types, params):
    """The annotations against a function whose types the file declares. Axis names may differ, one for one."""
    if len(types) != len(params):
        raise TypeError(f"{function} takes {len(params)} parameters in Blade, not {len(types)}")
    here, there = {}, {}
    for (name, t), p in zip(types.items(), params):
        if t is None:
            continue
        inner = t.inner if isinstance(t, MutType) else t
        dtype, groups = (inner, ()) if isinstance(inner, DType) else (inner.dtype, _groups_of(inner))
        declared = tuple((g["class"], g["rank"]) for g in p["groups"])
        if (dtype.numpy, groups, isinstance(t, MutType)) != (p["dtype"], declared, p["mut"]):
            has = p["dtype"] if p["axes"] is None else _array_text(p["dtype"], declared)
            raise TypeError(f"{function}: parameter `{name}` is annotated {t!r}, and Blade declares "
                            f"`{p['name']}` a {'mut ' if p['mut'] else ''}{has}")
        for a, b in zip(_axes(t), p["axes"] or ()):
            if here.setdefault(a.name, b["name"]) != b["name"] or (b["name"] and there.setdefault(b["name"], a.name) != a.name):
                raise TypeError(f"{function}: parameter `{name}`: axis `{a.name}` does not match one axis of the Blade "
                                f"declaration, where it is `{b['name']}`")


def _check_annotations(function, types):
    for name, t in types.items():
        inner = t.inner if isinstance(t, MutType) else t
        if inner is not None and not isinstance(inner, (ArrayType, PackedType, DType, Type)):
            raise TypeError(f"{function}: parameter `{name}` is annotated {inner!r}; use blade types such as f64, "
                            "Array[f64, 'station'] or Symmetric[f64, 'station']")


def _describe(annotation, name, value):
    """The Blade type text of one parameter: from its annotation, else from its value."""
    if isinstance(annotation, MutType):
        return f"mut {_describe(annotation.inner, name, value)}"
    if isinstance(annotation, Type):
        return annotation.text
    if isinstance(annotation, DType):
        return annotation.blade
    if isinstance(annotation, ArrayType):
        return f"Array<{annotation.dtype.blade} like {', '.join('py_ax_' + a.name for a in annotation.axes)}>"
    if isinstance(annotation, PackedType):
        return annotation.blade("py_ax_" + annotation.axes[0].name)
    if isinstance(value, BladeArray):
        axes = []
        for d, (kind, rank) in enumerate(value.groups):
            extent = f"py_n_{name}_{d}"
            # HermitianIdx takes a length or a name, not `Idx<...>`.
            axes.append(f"Idx<{extent}>" if kind == "dense" else packed_index(kind, rank, extent if kind == "hermitian" else f"Idx<{extent}>"))
        return f"Array<{BY_NUMPY[value.dtype.name].blade} like {', '.join(axes)}>"
    if isinstance(value, np.ndarray) and value.ndim > 0:
        dtype = BY_NUMPY.get(value.dtype.name)
        if dtype is None:
            raise TypeError(f"argument `{name}` has element type {value.dtype}, which Blade does not take: "
                            f"use one of {', '.join(BY_NUMPY)}")
        axes = ", ".join(f"Idx<py_n_{name}_{d}>" for d in range(value.ndim))
        return f"Array<{dtype.blade} like {axes}>"
    if isinstance(value, (np.generic, np.ndarray)):
        dtype = BY_NUMPY.get(value.dtype.name)
    else:
        dtype = {bool: BY_NUMPY["bool"], int: BY_NUMPY["int64"], float: BY_NUMPY["float64"],
                 complex: BY_NUMPY["complex128"]}.get(type(value))
    if dtype is None:
        raise TypeError(f"argument `{name}` needs a numpy.ndarray or a number, not {type(value).__name__}")
    return dtype.blade


def _array_text(dtype, groups):
    return f"{dtype} array of {len(groups)} axes" if class_of(groups) is None else f"{describe_groups(groups)}, {dtype}"


def _check_result(function, want, got):
    """A return annotation is a claim about the Blade function's result: refuse a build that gives something else."""
    def text(r):
        return _array_text(r["dtype"], groups) if r["kind"] == "array" else r.get("dtype", "") + " " + r["kind"]
    if isinstance(want, tuple):
        if got["kind"] != "tuple" or len(got["items"]) != len(want):
            raise TypeError(f"{function} does not return {len(want)} values, as the return annotation says")
        for w, g in zip(want, got["items"]):
            _check_result(function, w, g)
        return
    groups = tuple((g["class"], g["rank"]) for g in got["groups"]) if got["kind"] == "array" else ()
    if isinstance(want, (ArrayType, PackedType)):
        good = (got["kind"] == "array" and got["dtype"] == want.dtype.numpy and got["rank"] == len(want.axes)
                and (isinstance(want, ArrayType) or groups == _groups_of(want)))
        if good:
            names = [g["axis"]["name"] for g in got["groups"] for _ in range(g["rank"])]
            good = all(n is None or not n.startswith("py_ax_") or n == "py_ax_" + a.name for n, a in zip(names, want.axes))
            if not good:
                raise TypeError(f"{function} returns axes ({', '.join((n or '?').removeprefix('py_ax_') for n in names)}), "
                                f"and the return annotation says {want!r}")
    elif _is_packed_class(want):
        cls = class_of(groups)
        good = cls is not None and (want is BladeArray or issubclass(want, cls))
    elif isinstance(want, DType):
        good = got["kind"] == "scalar" and got["dtype"] == want.numpy
    elif want is None:
        good = got["kind"] == "none"
    else:
        raise TypeError(f"{function}: the return annotation must be a blade type such as f64 or Array[f64, 'station'], "
                        "or a packed class such as blade.SymmetricArray")
    if not good:
        raise TypeError(f"{function} returns {text(got).strip()}, and the return annotation says "
                        + (want.__name__ if _is_packed_class(want) else repr(want)))
