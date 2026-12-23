"""Call functions written in Blade on NumPy arrays.

    import blade
    from blade import Array, f64

    stats = blade.load("mystats.blade")

    @stats.function
    def covariances(x: Array[f64, "station", "time"]): ...

    c = covariances(a)

See python/README.md for the rules at the boundary.
"""

from . import _xarray  # noqa: F401  (labelled arrays; imports xarray only when one is passed)
from ._errors import BladeCompileError, BladeError
from ._module import Function, Module, load, source
from ._types import (Array, ArrayType, Axis, Mut, Type, bool_, c64, c128, f32,
                     f64, i32, i64)

__all__ = [
    "Array", "ArrayType", "Axis", "BladeCompileError", "BladeError", "Function", "Module", "Mut", "Type",
    "bool_", "c64", "c128", "f32", "f64", "i32", "i64", "load", "source",
]
