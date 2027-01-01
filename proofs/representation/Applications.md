# What the representation proofs buy Blade

A packed address answers **where** to read. An orbit count answers **how many times** a logical walk would read that address. A reduction needs both. The same count is the diagonal entry of the Gram matrix in the representation proofs.

## 1. A count column alongside the values

Consider `SymIdx<2,3>`. Keys, values and counts have a common rank.

| Offset | Key | Value | Logical reads |
| ---: | --- | ---: | ---: |
| 0 | 00 | 2 | 1 |
| 1 | 01 | 3 | 2 |
| 2 | 02 | 5 | 2 |
| 3 | 11 | 7 | 1 |
| 4 | 12 | 11 | 2 |
| 5 | 22 | 13 | 1 |

The six stored values sum to 41. The nine logical values sum to **60**. A reduction over all logical coordinates with a pointwise kernel $f$ gives

$$
\sum_{d} f(x_{\pi(d)}) = \sum_i w_i f(x_i), \qquad
w_i=\#\{d:\pi(d)=i\}=\frac{k!}{\prod_a m_a(i)!}.
$$

The count scales the **result** of the kernel. Squaring a value after weighting it would count an off-diagonal cell four times. For matching real tensors the inner product is $\sum_i w_i x_i y_i$. For complex tensors with conjugation on the first input it is $\sum_i w_i \overline{x_i} y_i$. Both operands see the **same** dense coordinates, so the count appears only once.

`symWeights` generates the column in packed order. `Census.column_at` proves alignment, `Valid.histogram` proves the counts by cell and orientation, and `Valid.reduceColumn` proves that a zipped reduction agrees with the logical walk over a commutative ring. `Valid.cover` accounts for the whole domain. These proofs concern exact arithmetic.

## 2. The same counts explain the matrix conventions

Write $J$ for the incidence matrix from packed cells to dense words. Expansion is $Jx$. Folding back by summation gives $J^\mathsf{T}Jx=Dx$, where $D$ is precisely the count column on a diagonal. This identifies the dense inner product on packed values. A packed vector with one off-diagonal unit has squared norm two.

The orbit action $S$ and polynomial substitution action $P$ satisfy $DS=PD$. Inverting $D$ is an additional step that requires units. In characteristic two an orbit of size two remains a pair of logical reads even though its scalar weight vanishes. Keep the count in the naturals until the reduction chooses its arithmetic. Over the complex numbers, scaling each column of $J$ by $1/\sqrt{w_i}$ makes the basis orthonormal.

## 3. A support test stronger than triangularity

If $A$ is upper triangular, a nonzero entry of either power requires $s_i\le t_i$ at every position in the sorted words. For instance, the row $02$ precedes column $11$ lexicographically, yet this entry is zero. For a single requested coefficient the componentwise test can reject work before building the row. A row generator could restrict each transition to the nonzero columns of the relevant row of $A$. A full square table can still be large.

## 4. Why this helps gln

The direct characteristic polynomial proof reads the products of diagonal entries after triangularization. It avoids recovering a multiset of roots from traces. In characteristic $p$, the $p$ copies of any one eigenvalue contribute zero to every positive power trace. The characteristic polynomial keeps the multiplicity. The checked roots theorem works over algebraically closed fields in all characteristics. The comparison script targets the upstream matrix definition. See [UPSTREAM.md](UPSTREAM.md) for the proofs and conventions adapted from gln.

## 5. Compiler optimizations

### What changed in the compiler

[OrbitFold.fs](../../src/OrbitFold.fs) already calculates exact multinomial weights for eligible single groups. It can bin symmetric cells by weight, and distinguish strict permutations and repeated-coordinate zeros. The new recognizer accepts different permutations of the same symmetric read inside a pure, licensed additive walk.

In [the rank-three regression](../../tests/corpus/symmetry/124_canonical_reads_in_a_logical_walk.blade), the body reads `t(k,i,j) * t(i,j,k)`. Both operands refer to one packed cell. Previously the order comparison declined this walk. Now the plan visits the following cells for extent 11.

| Pattern | Stored | Weight | Logical contributions |
| --- | ---: | ---: | ---: |
| Three equal | 11 | 1 | 11 |
| Exactly two equal | 110 | 3 | 330 |
| All distinct | 165 | 6 | 990 |
| Total | **286** | | **1,331** |

This removes 1,045 evaluations of the kernel. The ratio describes plan counts. Elapsed time also depends on grouping, memory access and code generation. A repeated axis, a different source, a swapped strict read or reproducible mode prevents the new match. The optimizer still checks that the kernel cannot observe the coordinates independently.

### From counts to a weighted reduction

For exact arithmetic the inner loop for a full symmetric walk can be as simple as

```text
acc += count[r] * f(value[r])
```

An explicit floating-point contract allowing fusion can use `fma(count[r], f(value[r]), acc)`. This still pays for the kernel. An inner product also needs the product of the two values. A complex result with a real weight can use one weighted update per component.

Reordering addition alone does not authorize a new fused operation. In binary64 with round-to-nearest-even, take $x=1+2^{-52}$ and $a=-3$. The tree $((x+x)+x)+a$ gives $2^{-50}$, while $\operatorname{fma}(3,x,a)$ gives $3\cdot 2^{-52}$. The implemented path preserves Blade's existing repeated-addition strategy and keeps the serial fallback for the permuted example in reproducible mode.

### Which metadata to generate

| Case | Representation to try | Required check |
| --- | --- | --- |
| Full symmetric walk | One shared count array per layout, or its existing bins of equal weights | Same dimension, rank, order and coverage |
| Strict block | A constant factorial, plus an optional count of logical zeros | Kernel parity, rank and value at zero |
| Independent product | One column per factor, scaling once per row | Independent axes and legal regrouping |
| Several aligned operands | Read matching offsets together, use one weight | Same orbit partition and orientation rule |
| Mean or norm | Use the logical count as denominator, or weight the squared magnitudes | Empty domain, coefficient type and rounding |
| Repeated reductions on one layout | Hoist count generation, share across fused outputs | Amortize setup and extra memory traffic |
| Triangular power action | Skip forbidden output cells or constrain transitions | Proven triangular input and coordinatewise support |
| Partial or filtered walk | Count the surviving members by output key | Retain the coordinates observable by each output |

### A certified partial reduction

For an unrestricted symmetric block of rank $k>0$, fixing any one coordinate to $a$ keeps $w_i m_a(i)/k$ words of cell $i$. For $001$ the global weight is three. Output zero gets two and output one gets one.

| Output | 000 | 001 | 011 | 111 |
| --- | ---: | ---: | ---: | ---: |
| 0 | 1 | 2 | 1 | 0 |
| 1 | 0 | 1 | 2 | 1 |
| Full weight | 1 | 3 | 3 | 1 |

[Slice.lean](BladeRep/Slice.lean) proves exact divisibility by counting occurrences of $a$ two ways. There are $w_i m_a(i)$ occurrences over all slots of all words in the orbit. A slot swap bijects the words contributing at any two positions, so each of the $k$ positions sees the same count. `slice_sum` proves the weighted result for any additive commutative monoid. The division takes place in the naturals, even if $k$ vanishes in the coefficient ring.

An implementation could visit each packed key once, evaluate the kernel once and send a contribution to each distinct output named in the key. This can avoid $n$ separate scans. Parallel code needs an accumulation strategy when several cells update one output. With an arbitrary filter the analogous count is a grouped count over surviving words. If two tensors partition the **same** walk differently, group by the pair of packed addresses and signs. Multiplying their separate counts would assume independence.

The logical column can be exposed uniformly while its physical representation varies. An eight-byte count alongside an eight-byte value doubles the bytes read in a simple streaming pass. For ranks up to six, the largest symmetric weight is $720$, which fits in 16 bits. Factorial and product bounds must still be checked before narrowing. Benchmark explicit columns against generated weights and class bins across reuse counts before choosing a default. The new compiler change only expands recognition. The other lowering choices in this section are design proposals.

## 6. Product indices and mixed exchange rules

For a product $I\times J$ the right coordinate varies fastest. `pairRank_apply` proves $r(i,j)=r_I(i)|J|+r_J(j)$. For independent blocks a sign-insensitive sum with zero contribution at structural zeros factors as

$$
\sum_i w_i \left(\sum_j v_j\, F(i,j)\right).
$$

`Census.Valid.factor` proves this identity. It needs $|I|+|J|$ weights in place of $|I||J|$, with one outer scaling per row. If $J$ is a strict block, all valid entries have the same total weight $\ell!$. If the kernel is separable and the arithmetic permits redistribution, the two sums can be computed independently.

### Signed counts

An antisymmetric read can return the stored value, its negative, or a structural zero when coordinates repeat. For an arbitrary scalar kernel the exact rule is

$$
Z f(0)+\sum_i\left(p_i f(x_i)+q_i f(-x_i)\right).
$$

Here $Z$ is the number of structural zeros, distinct from stored entries whose value happens to be zero. The two counts are even and odd orientations. A strict block has $(1,0)$ at rank zero or one, and $(\ell!/2,\ell!/2)$ from rank two on. A symmetric block has $(w_i,0)$. For independent blocks the counts compose as

$$
(p,q)\cdot(r,s)=(pr+qs,ps+qr).
$$

This is sign multiplication followed by grouping. `Census.Valid.prod` proves the counting rule, including positions missing from both blocks counted just once. Recursive products follow by applying it again. For an even kernel use $p_i+q_i$. For a sign-sensitive dot product with the same orientation on both operands, the two minus signs cancel. `Census.Valid.dot` proves this for a commutative ring. Odd kernels cancel in balanced bins in exact arithmetic when $f(0)=0$.

### A mixed example

For `SymIdx<2,3> × AntisymIdx<2,3>`, there are $9\times9=81$ logical positions and $6\times3=18$ stored values. `mixedRows` constructs the following metadata directly in packed order.

| Symmetric key | Strict keys | Counts per stored cell $(+,-)$ | Logical positions represented by row |
| --- | --- | ---: | ---: |
| 00 | 01, 02, 12 | (1,1) | 6 |
| 01 | 01, 02, 12 | (2,2) | 12 |
| 02 | 01, 02, 12 | (2,2) | 12 |
| 11 | 01, 02, 12 | (1,1) | 6 |
| 12 | 01, 02, 12 | (2,2) | 12 |
| 22 | 01, 02, 12 | (1,1) | 6 |

There are 27 positive and 27 negative reads. The remaining 27 positions come from repeated coordinates in the strict block. If all stored values are two, the logical sum is zero. The sum of $x^2+1$ is $54\cdot5+27=297$. Ignoring structural zeros gives 270. [Checks.lean](Checks.lean) compares the packed computation with a separate dense walk.

### Measuring the count column

[mixed_counts.cpp](../../src/microkernels/mixed_counts.cpp) measures a squared norm on `SymIdx<2,n> × AntisymIdx<2,m>`. It compares four ways to represent the **same** counts. The first two stream an aligned column of doubles or bytes. The third uses one byte per outer row and factors out the constant strict weight of two. The last exploits the iteration order. Each symmetric row begins with a diagonal cell followed by a contiguous run of off-diagonal cells. That lets two accumulators handle the entire product without loading a count.

For $n=96, m=64$, the four representations need 75,091,968 bytes, 9,386,496 bytes, 4,656 bytes and zero bytes of count arrays respectively. All four read the same packed values. The runs method still needs the shape.

Run these commands from `src/microkernels` to reproduce the experiment.

```sh
g++ -std=c++17 -O3 -march=native -fopenmp-simd -ffp-contract=fast mixed_counts.cpp -o mixed_counts
./mixed_counts
```

The measurements below use GCC 16.2.0 on the development machine. Entries give nanoseconds per packed cell. Lower is faster. Each execution rotates the order of the four loops over nine rounds and reports the median. The table takes the median of three executions. Timings exclude table construction and the logical oracle. Inputs are small integer-valued doubles to keep every sum exact. This checks the counting logic. Different floating-point inputs can round differently.

| $n$ | $m$ | Packed cells | Double column | Byte column | Row factors | Runs |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 32 | 3 | 1,584 | 0.282 | 0.356 | 1.807 | 0.417 |
| 32 | 16 | 63,360 | 0.267 | 0.342 | 0.258 | 0.261 |
| 64 | 32 | 1,031,680 | 0.446 | 0.386 | 0.294 | 0.279 |
| 96 | 64 | 9,386,496 | 0.571 | 0.482 | 0.391 | 0.393 |

The fastest layout changes with the inner width. At $m=3$ each inner row has just three cells. A row reduction pays its setup cost 528 times, and the flat double column wins. At $m=64$ the inner width is 2,016. Both row factors and runs take about 0.39 ns per cell, versus 0.57 for the double column. This supports choosing by row width and available bandwidth. Four cases cannot establish a portable crossover threshold. These figures compare standalone loops, with no claim about end-to-end compiler speedup.

### How to tell whether the weight fused

Take a rank-three symmetric array over two coordinates. Its stored keys
are `000`, `001`, `011`, `111`, with weights $1,3,3,1$. Set the first two
values to $y=-3-2^{-50}$ and $x=1+2^{-52}$ and the others to zero.
In Float64, $(x+x)+x$ rounds to $-y$. The default class sum therefore gives
zero. A single rounding of $3x+y$ gives $-2^{-52}$.

```blade
type M = Idx<2>
let hi: Float64 = 1.0000000000000002
let lo: Float64 = -3.000000000000001
let S: Array<Float64 like SymIdx<3,M>> = [[[lo,hi],[0.0]],[[0.0]]]
let cls = reduce(S,(+),axes = 3)
let residual = cls * 4503599627370496.0
let reference = fma(hi,3.0,lo) * 4503599627370496.0
```

The scale makes one unit of error in the last place of `hi` visible.
C++ and LLVM gave the following results on the same input.

| Build | `residual` | `reference` |
| --- | ---: | ---: |
| Default class totals | 0 | −1 |
| `BLADE_FP_REASSOC=1` | −1 | −1 |
| `BLADE_FP_REASSOC=1 BLADE_FP_CONTRACT=off` | 0 | −1 |
| `BLADE_FP_REPRO=1` (serial logical walk) | −2 | −1 |

The serial walk accumulates one cell at a time in a different order.
This example distinguishes the three evaluations. It does not imply that
one rounding order minimizes the error for every tensor.

### Where an anyon calculation needs more data

An ordinary swap squares to the identity. `swap_phase_sq` proves that every multiplicative map out of the permutation group preserves this constraint. Independent symmetric and antisymmetric blocks therefore describe separate ordinary exchange rules. They impose no rule for exchanging positions *between* the blocks.

In two dimensions two consecutive exchanges can retain a phase even when the final permutation is the identity. See [the discussion of exchange statistics and braids, page 6](https://phas.ubc.ca/~berciu/TEACHING/PHYS502/PROJECTS/20-Anyons-AD2.pdf). A concrete extension for a scalar phase $u$ would group a finite set of paths by packed endpoint and signed crossing number $e$, then sum $c_{i,e} u^e$. This would require a path model and a proof that this summary is sufficient for the chosen action. General noncommuting braid actions require the ordered action as well. The current proofs cover independent permutation blocks.

## Implementation boundary

The Lean model verifies the counts, layout laws and reduction identities. The F# recognizer and emitted programs are tested separately. The compiler shares eligible symmetric reads across operand permutations and derives the logical count from each independent index type. [OrbitProjection.fs](../../src/OrbitProjection.fs) uses the remaining permutations after fixing a prefix. It plans full products and partial sums for both C++ and LLVM. [The language guide](../../docs/features/symmetric-arrays.md#how-blade-represents-counts) describes the queries, limits and choice of physical layout.

For [the mixed regression](../../tests/corpus/symmetry/804_orbit_mixed.blade) the compiler visits 30 packed values, representing 96 non-colliding logical positions, and accounts for the other 48 positions through the kernel's value at zero. It loads no counts. [The rank-four example](../../tests/corpus/symmetry/803_orbit_reused_column.blade) uses a 20-byte column shared across four output rows. Both are counts of work or storage derived from the generated plan. The microbenchmark above measures separate C++ loops. The compiler can fuse written products into floating-point orbit accumulators. With explicit reassociation and contraction enabled it can also fuse a class weight or stream a shared byte column into the accumulator. These [rounding choices](../../docs/features/symmetric-arrays.md#automatic-fused-multiply-add) are tested in the compiled lanes. The Lean identities concern exact arithmetic.
