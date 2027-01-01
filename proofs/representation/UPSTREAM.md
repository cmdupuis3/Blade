# Credit to gln

BladeRep draws on the Lean project **gln**. The supplied source archive identifies its author as
“anonymous” in its README, dated 12/25/26. The archive has no Git metadata. It pins Lean 4.34.1
and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The upstream Apache 2.0 license is
reproduced in [LICENSE-gln](LICENSE-gln). The identifiers below are the first 16 hexadecimal
digits of SHA-256 for the files in the supplied archive.

## Adaptations and sources of ideas

The paths in the first table are relative to `AnabelianGeometry/Foundations/`.

| Upstream file | Digest prefix | Use in BladeRep |
| --- | --- | --- |
| `GaloisRepresentations/Purity/SymmetricPowerTraces.lean` | `EEB006FF127DD55E` | Basis, Action, Triangular and Spectrum adapt the orbit map, fibre bijection, row invariance, diagonal and root reindexing arguments. We use sorted representatives and a pullback identity for multiplication. |
| `GaloisRepresentations/Purity/Part06.lean` | `C5068F1965983EA6` | Motivates the reindexed roots statement in the compatibility test. |
| `LinearAlgebra/ExteriorPowerEigenvalues/Triangularization.lean` | `140EAB910610E663` | Spectrum adapts the eigenline and quotient induction and returns a basis of prescribed size. |
| `LinearAlgebra/ExteriorPowerEigenvalues/Minors.lean` | `B8D734AD7FAA6329` | Exterior and Triangular follow the minor and characteristic polynomial strategy. A common sorted matching argument replaces the subset code. |
| `LinearAlgebra/ExteriorPowerEigenvalues/SubsetProducts.lean` | `09B3E1FB64D5FB68` | PowerRoots follows the subset-product argument using the finite-set embedding. |

The following paths are relative to the root of gln.

| Upstream file | Digest prefix | Use in BladeRep |
| --- | --- | --- |
| `Results/Clauses/AutomorphicForms/Functoriality/PowerEigenvalues.lean` | `5643A9D6A6E385D2` | Polynomial follows the column substitution convention and proves its coefficients agree with the transposed orbit action. |
| `GaussianModel/LanglandsGroup/AutomorphicForms/RepresentationOperations/SymmetricExteriorPowers.lean` | `FC7E7BEDE772A26A` | Exterior adapts the exterior functor and minor computation. Normalized adapts the orthonormal orbit columns and proves the relation to the unnormalized action. |

The optional `check_gln.py` test reads the local upstream text from `eqv` through `sy_apply`
verbatim into a temporary Lean file. It appends Blade's equality and reindexing proofs.
The library does not import that excerpt. The design also draws on Blade's own
`BladeDMWF.v`, `BladeLex.v`, `BladeObject.v`, and `SymPowerTables.fs`. The storage
recursion, executable coefficient tables, and multiplicity work are developed here in
Blade's conventions. These notes describe provenance, without claiming priority for
the underlying mathematics.
