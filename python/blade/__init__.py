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
from ._arrays import AntisymmetricArray, BladeArray, HermitianArray, MixedArray, SymmetricArray
from ._errors import BladeCompileError, BladeError
from ._module import Function, Module, load, source
from ._types import (Antisymmetric, Array, ArrayType, Axis, Hermitian, Mut, PackedType, Symmetric, Type, bool_, c64,
                     c128, f32, f64, i32, i64)

__all__ = [
    "Antisymmetric", "AntisymmetricArray", "Array", "ArrayType", "Axis", "BladeArray", "BladeCompileError", "BladeError",
    "Function", "Hermitian", "HermitianArray", "MixedArray", "Module", "Mut", "PackedType", "Symmetric", "SymmetricArray",
    "Type", "bool_", "c64", "c128", "f32", "f64", "i32", "i64", "load", "source",
]
