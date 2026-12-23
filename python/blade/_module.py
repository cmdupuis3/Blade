"""A loaded Blade file, and the Python functions bound to it."""

import functools
import inspect
import threading
from pathlib import Path

import numpy as np

from ._adapt import adapter_for, spread
from ._compiler import build, cache_dir, digest
from ._errors import BladeError
from ._library import Library
from ._types import BY_NUMPY, ArrayType, DType, MutType, Type, check_name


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


def _stub(): ...
def _stub_with_doc():
    """doc"""


_EMPTY_BODIES = {_stub.__code__.co_code, _stub_with_doc.__code__.co_code}


class Function:
    """A Blade function callable from Python. Each combination of element types is compiled once and kept."""

    def __init__(self, module, target, declared, check_missing, types=None, returns=inspect.Signature.empty,
                 units=False):
        self._module = module
        self._target = check_name(target, "a Blade function's name")
        self._check_missing = bool(check_missing)
        self._built = {}
        self._units = bool(units)
        self._bindings = {}     # this function with the types labelled arguments gave it (_xarray.py)
        self._only = None       # the version every call uses, once no argument can select another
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
        return version(args, self._check_missing), version.entry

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
        key = tuple(_describe(self._types.get(n), n, a) for n, a in zip(names, args))
        found = self._built.get(key)
        if found is None:
            with self._module._lock:
                found = self._built.get(key)
                if found is None:
                    found = self._built[key] = self._build(names, key)
        return found

    def _build(self, names, given):
        own = self._module
        if self._target in own.skipped:
            raise BladeError("BL7001", f"`{self._target}` cannot be called from Python: {own.skipped[self._target]}")
        if self._target in own.exports and not any(_is_text(t) for t in self._types.values()):
            # The file already gives this function its types: call it as it is, and hold the annotations to them.
            if self._signature is not None:
                _check_declaration(self._target, self._types, own.exports[self._target]["params"])
                self._check_return(own.exports[self._target])
            self._only = own._library().exports[self._target]
            return self._only
        axes = dict.fromkeys(a.name for t in self._types.values() for a in _axes(t))
        lines = [f"type py_ax_{a} = Idx<py_n_{a}>" for a in axes]
        export = f"py_fn_{self._target}"
        params = ", ".join(f"py_a_{n}: {t}" for n, t in zip(names, given))
        lines.append(f"function {export}({params}) = {self._target}({', '.join(f'py_a_{n}' for n in names)})")
        built = Library(*build(own._path, own._digest, "\n".join(lines) + "\n", [export])).exports[export]
        self._check_return(built.entry)
        if self._signature is not None and None not in self._types.values():
            self._only = built
        return built

    def _check_return(self, entry):
        if self._signature is not None and self._signature.return_annotation is not inspect.Signature.empty:
            _check_result(self._target, self._signature.return_annotation, entry["result"])


def _axes(annotation):
    inner = annotation.inner if isinstance(annotation, MutType) else annotation
    return inner.axes if isinstance(inner, ArrayType) else ()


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
        dtype, rank = (inner.dtype, len(inner.axes)) if isinstance(inner, ArrayType) else (inner, None)
        if (dtype.numpy, rank, isinstance(t, MutType)) != (p["dtype"], p["axes"] and len(p["axes"]), p["mut"]):
            has = p["dtype"] if p["axes"] is None else f"{p['dtype']} array of {len(p['axes'])} axes"
            raise TypeError(f"{function}: parameter `{name}` is annotated {t!r}, and Blade declares "
                            f"`{p['name']}` a {'mut ' if p['mut'] else ''}{has}")
        for a, b in zip(_axes(t), p["axes"] or ()):
            if here.setdefault(a.name, b["name"]) != b["name"] or (b["name"] and there.setdefault(b["name"], a.name) != a.name):
                raise TypeError(f"{function}: parameter `{name}`: axis `{a.name}` does not match one axis of the Blade "
                                f"declaration, where it is `{b['name']}`")


def _check_annotations(function, types):
    for name, t in types.items():
        inner = t.inner if isinstance(t, MutType) else t
        if inner is not None and not isinstance(inner, (ArrayType, DType, Type)):
            raise TypeError(f"{function}: parameter `{name}` is annotated {inner!r}; use blade types such as f64 or "
                            "Array[f64, 'station']")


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


def _check_result(function, want, got):
    """A return annotation is a claim about the Blade function's result: refuse a build that gives something else."""
    def text(r):
        return f"{r['dtype']} array of {r['rank']} axes" if r["kind"] == "array" else r.get("dtype", "") + " " + r["kind"]
    if isinstance(want, tuple):
        if got["kind"] != "tuple" or len(got["items"]) != len(want):
            raise TypeError(f"{function} does not return {len(want)} values, as the return annotation says")
        for w, g in zip(want, got["items"]):
            _check_result(function, w, g)
        return
    if isinstance(want, ArrayType):
        good = got["kind"] == "array" and got["dtype"] == want.dtype.numpy and got["rank"] == len(want.axes)
        if good:
            names = [g["axis"]["name"] for g in got["groups"] for _ in range(g["rank"])]
            good = all(n is None or not n.startswith("py_ax_") or n == "py_ax_" + a.name for n, a in zip(names, want.axes))
            if not good:
                raise TypeError(f"{function} returns axes ({', '.join((n or '?').removeprefix('py_ax_') for n in names)}), "
                                f"and the return annotation says {want!r}")
    elif isinstance(want, DType):
        good = got["kind"] == "scalar" and got["dtype"] == want.numpy
    elif want is None:
        good = got["kind"] == "none"
    else:
        raise TypeError(f"{function}: the return annotation must be a blade type such as f64 or Array[f64, 'station']")
    if not good:
        raise TypeError(f"{function} returns {text(got).strip()}, and the return annotation says {want!r}")
