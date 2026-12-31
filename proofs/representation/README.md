# Blade representation bases

This independent Lean package connects Blade's packed indices to Mathlib's
symmetric and exterior bases. It needs Lean and Mathlib 4.37.1. The compiler,
Rocq build and `gln` are independent of this package.

See [Applications.md](Applications.md) for the compiler opportunities, including
per-cell cardinality columns, mixed product indices and the limits of ordinary
exchange signs. [UPSTREAM.md](UPSTREAM.md) credits the specific definitions,
proof strategies and conventions adapted from `gln`.

## Run it

From `proofs/representation`, run the following on a fresh checkout.

```sh
lake exe cache get
lake build
lake test
```

Import `BladeRep` for the full library. For row computation alone,
import `BladeRep.Compute`. All public names below are in `BladeRep`.

```lean
import BladeRep.Compute
import Mathlib.LinearAlgebra.Matrix.Notation

open BladeRep

def A : Mat 2 ℤ := !![2, 3; 0, 5]
#eval (states 2 2).map address
-- [[0, 0], [0, 1], [1, 1]]
#eval (states 2 2).map (packedRow A)
-- [[4, 12, 9], [0, 10, 15], [0, 0, 25]]
```

## From storage to eigenvalues

The next emitted index becomes the lower bound for the next slot in
[BladeDMWF.v](../BladeDMWF.v). `feedback` uses the same recursion. A gap of
zero allows equality and a gap of one requires strict increase. `storage_sym`
and `storage_ext` identify the resulting **lists in order** with the inverse
rank maps. `sym_rank` and `ext_rank` recover each zero-based list offset.
These are mathematical statements about the enumeration. They do not verify
the compiler's emitted index arithmetic.

| Blade layout | Mathlib type | Representative | Size |
| --- | --- | --- | --- |
| Dense | `Fin k → Fin n` | Ordered word | $n^k$ |
| `SymIdx<k,n>` | `Sym (Fin n) k` | Nondecreasing word | $\binom{n+k-1}{k}$ |
| `AntisymIdx<k,n>` | `Set.powersetCard (Fin n) k` | Strictly increasing word | $\binom nk$ |

`orbit_eq_iff` identifies fibres with position permutations. `ext_orbit_iff`
does the same on injections. The exterior action `extHom` uses Mathlib's
exterior power functor. Its entries are signed minors by `ext_minor`.

The row of `symHom k A` fixes one representative of the input multiset and
sums over all ordered words in the column orbit. `row_congr` makes the choice
irrelevant. If $A$ is upper triangular, a nonzero term gives a matching
$f_i \le g_{e(i)}$. At least $j+1$ column entries are at most the sorted
entry $g_j$. Their matched row entries are also at most $g_j$, so the sorted
row entry $f_j$ is at most $g_j$. This is `matching_le`. It gives both
`sym_support` and `ext_support`, and hence triangularity in storage order.

| Theorems | Coefficients | Result |
| --- | --- | --- |
| `symHom`, `polyHom`, `weighted` | Commutative semiring | Multiplicative actions and the weight identity |
| `sym_charpoly`, `ext_charpoly` | Commutative ring | Product of linear factors for upper-triangular inputs |
| `sym_eigenvalues`, `poly_eigenvalues`, `ext_eigenvalues` | Algebraically closed field | All roots with multiplicity for any square matrix |
| `poly_conjugate` | Field where every orbit size is nonzero | Change of basis by the weight matrix |
| `orthonormal`, `normalized_eq`, `normalized_adjoint` | Complex numbers | Orthonormal compression and compatibility with adjoints |

In particular, `sym_eigenvalues` states

```lean
(symHom k A).charpoly.roots = eigenProducts k A.charpoly.roots
```

The proof triangularizes $A$ once, transports the change of basis through
the monoid homomorphism, and reads the diagonal. It uses no trace recovery
and includes singular matrices, repeated eigenvalues, degree zero and
positive characteristic.

## Which matrix acts on which basis?

Write $J_{f,s}=1$ when the word $f$ belongs to $s$, and zero otherwise.
For the dense tensor power $T$, the orbit action $S$ and the monomial action
$P$, the package proves

$$
TJ=JS, \qquad J^\mathsf{T}T=PJ^\mathsf{T}, \qquad
D=J^\mathsf{T}J, \qquad DS=PD.
$$

`poly_aeval` proves that $P_{s,t}$ is the coefficient of monomial $s$
after substituting $X_j \mapsto \sum_i A_{ij}X_i$ in monomial $t$.
In the example above, $P$ has rows $[4,6,9]$, $[0,10,30]$ and $[0,0,25]$.
`orbitSize_correct` computes $D_{s,s}=k!/\prod_j m_j!$ in the naturals
before casting. In characteristic two the weight of $01$ vanishes.
The test suite checks an example where $S$ and $P$ differ and $DS=PD$ holds.

Over the complex numbers set $H=\sqrt D$ and $V=JH^{-1}$. The proofs give
$V^*V=I$ and $V^*TV=HSH^{-1}$. The definition of `normalized` starts from
tensor compression so the conjugation formula has independent content.

## Computation

Use `packedRow` for a complete row or retain `table A f` for individual
lookups by sorted list. Each step extends every previous multiset by each
possible column. A balanced tree adds contributions at equal keys.
`table_correct` proves equality to the dense sum. `packedRow_correct` also
proves the returned order. The executable route uses `states` and avoids
enumerating the dense tensor space. The abstract `symHom`, `weight` and
generic finite-type rank are specifications and can be expensive to evaluate.

For an all-ones matrix with $n=k=8$, the test builds one row with 6,435 keys.
The distinct-index coefficient is $8!$, the constant-index coefficient is
one and the row sums to $8^8$. Computing a full square action still requires
one row per input orbit.

## Multiplicity and product indices

`symWeights 3 2` returns `[1,2,2,1,2,1]` in storage order. A signed count
has a positive and a negative bin. Structural zeros contribute separately.
The product of independent blocks multiplies signs and combines the counts.
The generic proofs can be applied to products recursively.

```lean
import BladeRep
open BladeRep

#eval symWeights 3 2
#eval (states 2 3).map fun s => sliceWeight s 0
-- [1, 2, 1, 0]
#eval (mixedRows 3 2 3 2).take 4
```

| Module | Main results |
| --- | --- |
| [Multiplicity](BladeRep/Multiplicity.lean) | `sym_valid`, `Census.Valid.prod`, `cover`, `unsigned` and `dot` |
| [ExteriorCounts](BladeRep/ExteriorCounts.lean) | `rearrange_bijective`, `sign_sum` and `ext_valid` including collisions |
| [Slice](BladeRep/Slice.lean) | `sliceWeight_mul`, `sliceWeight_correct` and `slice_sum` for one fixed output coordinate |
| [Product](BladeRep/Product.lean) | `pairRank_apply`, `column_at`, `Valid.histogram`, `Valid.reduceColumn`, `Valid.factor` and `swap_phase_sq` |
| [Mixed](BladeRep/Mixed.lean) | `mixed_valid`, `mixed_zeros` and `mixedRows_correct` for a symmetric block times a strict one |

`mixedRows 3 2 3 2` produces 18 entries for 81 logical positions. It
generates keys and counts directly. The inverse permutation in `extCensus`
is a noncomputable specification used to prove the counting law.

## Checking the link to gln

After building, run `python check_gln.py /path/to/gln` with a trusted local
checkout containing `AnabelianGeometry`. The check compiles the definitions
from `eqv` through `sy_apply` in `SymmetricPowerTraces.lean` under this
package's toolchain. It proves `blade_eq` for the original
`MatrixSymmetricPowerHom` and `roots_direct` after any reindexing, including
the one in `Purity/Part06.lean`. The input used for development pins 4.34.1.
Its `if_true` spelling produces a deprecation warning on 4.37.1. This is a
focused compatibility test. The full Galois representation development and
its continuity obligations remain in the upstream project.

The polynomial convention follows `Results/Clauses/AutomorphicForms/Functoriality/PowerEigenvalues.lean`.
The normalized columns match the construction in
`GaussianModel/LanglandsGroup/AutomorphicForms/RepresentationOperations/SymmetricExteriorPowers.lean`.
The matrix proofs here stand on their own. The eigenline and quotient
construction in `BladeRep/Spectrum.lean` adapts the local gln triangularization
proof. See [LICENSE-gln](LICENSE-gln) for the upstream Apache 2.0 license.
