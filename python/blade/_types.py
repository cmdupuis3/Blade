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


class PackedType:
    """One group of `rank` axes of one name, stored packed; `axes` has one entry per dimension, as in ArrayType."""

    def __init__(self, kind, dtype, axis, rank):
        self.kind = kind
        self.dtype = dtype
        self.axes = (axis,) * rank

    def __repr__(self):
        rank = len(self.axes)
        return f"{self.kind.capitalize()}[{self.dtype.numpy}, {self.axes[0].name}{'' if rank == 2 else f', {rank}'}]"

    def blade(self, axis):
        """The Blade type text, `axis` being the text of the axis's index type."""
        return f"Array<{self.dtype.blade} like {packed_index(self.kind, len(self.axes), axis)}>"


def packed_index(kind, rank, axis):
    """Blade's index type for a group of `rank` axes, each `axis`."""
    if kind == "hermitian":
        return f"HermitianIdx<{axis}>"
    return f"{'SymIdx' if kind == 'symmetric' else 'AntisymIdx'}<{rank}, {axis}>"


def _packed_type(kind, items):
    name = kind.capitalize()
    items = items if isinstance(items, tuple) else (items,)
    dtype, axis, rank = (*items, 2) if len(items) == 2 else items if len(items) == 3 else (None, None, None)
    if not isinstance(dtype, DType) or not isinstance(rank, int):
        raise TypeError(f"write {name}[f64, 'station']: an element type and the one axis every dimension has"
                        + ("" if kind == "hermitian" else "; a third item gives a rank other than 2"))
    if not (rank == 2 if kind == "hermitian" else 2 <= rank <= 16):
        raise ValueError(f"{name}[...] has {'2 axes' if kind == 'hermitian' else '2 to 16 axes'}, not {rank}")
    return PackedType(kind, dtype, axis if isinstance(axis, Axis) else Axis(axis), rank)


class Symmetric:
    """`Symmetric[f64, "station"]`: a SymmetricArray over (station, station); `Symmetric[f64, "station", 3]` has rank 3."""

    def __class_getitem__(cls, items):
        return _packed_type("symmetric", items)


class Antisymmetric:
    """`Antisymmetric[f64, "station"]`: an AntisymmetricArray; a third item gives the rank."""

    def __class_getitem__(cls, items):
        return _packed_type("antisymmetric", items)


class Hermitian:
    """`Hermitian[c128, "station"]`: a HermitianArray over (station, station)."""

    def __class_getitem__(cls, items):
        return _packed_type("hermitian", items)


class MutType:
    def __init__(self, inner):
        self.inner = inner

    def __repr__(self):
        return f"Mut[{self.inner!r}]"


class Mut:
    """`Mut[Array[f64, "n"]]`: the Blade function writes this argument, and the caller's array changes."""

    def __class_getitem__(cls, inner):
        if not isinstance(inner, (ArrayType, PackedType, Type)):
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
