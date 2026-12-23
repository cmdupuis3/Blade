"""What a decorator's annotations are made of: element types, named axes, array types.

An annotation is turned into Blade type text. Every name that comes from Python is mangled on the way (`py_ax_`), so
it can neither clash with the module's own names nor be a word Blade reserves; `demangle` undoes it in messages.
"""

import re

_NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z", re.ASCII)
_MANGLED = re.compile(r"\bpy_(?:ax|a|n|fn)_(\w+)")


def check_name(name, what):
    if not isinstance(name, str) or not _NAME.match(name):
        raise ValueError(f"{what} must be a plain identifier, not {name!r}")
    return name


def demangle(text):
    return _MANGLED.sub(r"\1", text)


class DType:
    """An element type: `f64` is Blade's `Float64` and NumPy's `float64`."""

    def __init__(self, blade, numpy):
        self.blade = blade
        self.numpy = numpy

    def __repr__(self):
        return f"blade.{self.numpy}"

    def __call__(self, *_):
        raise TypeError(f"{self!r} is an element type for annotations; make values with numpy.{self.numpy}")


i32 = DType("Int32", "int32")
i64 = DType("Int64", "int64")
f32 = DType("Float32", "float32")
f64 = DType("Float64", "float64")
c64 = DType("Complex64", "complex64")
c128 = DType("Complex128", "complex128")
bool_ = DType("Bool", "bool")

BY_NUMPY = {d.numpy: d for d in (i32, i64, f32, f64, c64, c128, bool_)}


class Axis:
    """A named axis; `Array[f64, "station"]` makes one from the string. Arguments that use one name must agree in
    length, and Blade refuses to mix it with another name.
    """

    def __init__(self, name):
        self.name = check_name(name, "an axis name")

    def __repr__(self):
        return f"Axis({self.name!r})"


class ArrayType:
    def __init__(self, dtype, axes):
        self.dtype = dtype
        self.axes = axes

    def __repr__(self):
        return f"Array[{', '.join([self.dtype.numpy] + [a.name for a in self.axes])}]"


class Array:
    """`Array[f64, "station", "time"]`: a dense array, one named axis per dimension."""

    def __class_getitem__(cls, items):
        items = items if isinstance(items, tuple) else (items,)
        if len(items) < 2 or not isinstance(items[0], DType):
            raise TypeError("write Array[f64, 'station', 'time']: an element type, then one axis per dimension")
        return ArrayType(items[0], tuple(a if isinstance(a, Axis) else Axis(a) for a in items[1:]))


class MutType:
    def __init__(self, inner):
        self.inner = inner

    def __repr__(self):
        return f"Mut[{self.inner!r}]"


class Mut:
    """`Mut[Array[f64, "n"]]`: the Blade function writes this argument, and the caller's array changes."""

    def __class_getitem__(cls, inner):
        if not isinstance(inner, (ArrayType, Type)):
            raise TypeError("Mut[...] takes an array type")
        return MutType(inner)


class Type:
    """Blade type text taken as it stands, for what the names above do not cover: `Type("Float64<meters>")`.

    It may name the types and units the module declares.
    """

    def __init__(self, text):
        self.text = text

    def __repr__(self):
        return f"Type({self.text!r})"
