# Blade Proof System

Machine-checked kernel of the Blade formalism. Rocq 9.0, stdlib only.

The sources are written to the Rocq 9 standard and build with no
deprecation warnings: stdlib modules are loaded `From Stdlib Require ...`,
and the 8.20 / 9.0 names are used (`length_map`, not `map_length`;
`Nat.Div0.mul_mod`; `Z.eqb`).  Coq 8.18 does not know those names, so it
cannot build this tower.  CI builds with Rocq 9.0
(`.github/workflows/proofs.yml`); locally, the Rocq Platform 9.0 supplies
`coqc` and `coqchk`.

The [representation bases package](representation/README.md) connects Blade's
symmetric and exterior index layouts to matrix actions and eigenvalues in Lean.
It builds separately with Mathlib and is outside the Rocq counts below.

## Build

    coq_makefile -f _CoqProject -o Makefile
    make

or manually with `coqc -Q . Blade <file>` in _CoqProject order.

`reals/` and `floats/` are NOT part of this tower.  `reals/` depends on the
axioms of Coq's real numbers; `floats/` trusts the kernel's primitive
binary64 evaluation.  Each has its own `_CoqProject` and is excluded from
every count below (see "Outside the tower" at the end). Build them after
the tower, in their `_CoqProject` order:

    cd reals  && coqc -Q .. Blade -Q . BladeReals <file>.v
    cd floats && coqc -Q . BladeFloats BladeBinary64Witness.v

## Checks

After building the tower:

    pwsh -File count-theorems.ps1 -Check   # counts, and every .v in its manifest
    pwsh -File check-assumptions.ps1       # every counted result axiom-free

`check-assumptions.ps1` runs `Print Assumptions` on every counted result
and fails unless each is "Closed under the global context".  It takes about
2.5 minutes.  `coqchk -o` alone is not that check: it lists every axiom in
the loaded environment, stdlib real axioms included.  CI runs all of this,
plus `coqchk` on the tower, in `.github/workflows/proofs.yml` whenever
`proofs/` or `docs/proofs.md` changes (added 2026-10-15; before that, no CI
lane checked the proofs).

## Counting convention

One item per `Lemma`, `Theorem`, `Corollary`, or `Example` that begins a
line, in the files listed in `_CoqProject`, comments stripped.
`Definition` and `Fixpoint` are constructions, not claims, and are not
counted; `Example` is, because here the Examples are the concrete
computed pins.  `count-theorems.ps1` is the mechanical implementation --
run it with `-Check` to verify the numbers below and the headline in
`docs/proofs.md`, which quotes the same total.

## Contents (2468 theorems total)

- BladeCore.v (16): Group Law both halves (diagonal swap sound; per-dim
  product swap refuted), counting lemma (no lossless product layout),
  Reynolds soundness + lossless canonical access, left-justified
  bijections (r=2,3), canonicalization exactness, bounds-safety
  skeleton, versioning explosion.
- BladeDMWF.v (20): index universe; DMWF as structural unfold over
  residual index types; enumeration sound/complete/unique; general
  left-justified storage bijection; kernel-independence of the index
  level; T-dimension relationality; residual non-constancy; shapes.
- BladeBinomial.v (7): NEW -- the storage-cardinality closed form:
  mscard r l u = C(u - l + r - 1, r) via the hockey-stick identity;
  |SymIdx<r, n>| = C(n + r - 1, r).
- BladeCurrying.v (8): arrow dependence boundary (RectIdx redundant,
  SymIdx not factorable); identity needs every position (9.23);
  commutativity needs the kernel (9.24); two maximal curryings (9.26).
- BladeCurryingGeneral.v (10): information-theoretic detection;
  characterization theorems; generalized 9.26 over abstract
  properties; identity/commutativity instance; positional counterpoint.
- BladeLowering.v (18): H-and-Stab framework with OPAQUE index type
  (soundness, monoid closure); sign-tracked variant
  (output_antisymmetry_soundness); lower-2-1 (9.9) as framework
  instance; DIAGONAL GROUP LAW over composite pair indices
  (diagonal_group_law); antisymmetric lower-2-1; shared units
  insufficient (9.17); input symmetry consumed (9.13/9.14);
  raise-1-2 (9.16/9.18).
- BladeArrow.v (14): arrow as coalgebra; general enumeration theorems
  for ANY arrow; trivial-feedback <-> rectilinear dichotomy; Sym
  instance equal to BladeDMWF enum; Antisym (StrictOffset) with strict
  storage bijection; Compound (masked) instance denotes the mask.
- BladeTrinity.v (7): <*> IS shape concatenation; multiplicative
  cardinality; fold closure (arity polymorphism by construction);
  Cantor; arity-indexed output family not constant.
- BladeCompleteness.v (11): NEW -- H-and-Stab EXACTNESS. The
  maximally symmetric kernel fsum (invariant under every permutation,
  by Permutation reindexing) detects any stabilizer violation via
  indicator data (stab_violation_detected); non-invariant kernels are
  distinguished by free data (kernel_invariance_necessary);
  license_exactness: uniformly licensed permutations = stabilizer,
  as an iff. Theorem 9.11 may now be stated as exactness.
- BladeTrinityAsym.v (14): NEW -- Trinity asymmetry. AP is the free
  closure of loop reification under the applicative monoid
  (ap_semantics_is_free_fold); every n-ary loop is generated by unary
  loops (nary_generated_by_unary); sprod monoid laws checked;
  evaluation is a strict monoid homomorphism (enumShape_monoid_hom),
  the checked core of V-P monoidality.
- BladeFusionDuality.v (5): NEW -- fusion => duality. The fused
  primitive (loop welded to indexing, kernel/arrays abstract) yields
  the method_for/object_for duality: bridge lemmas connect identity
  detection to Stab and commutativity to H; detections_jointly_license
  instantiates the license from exactly the two detected properties;
  fusion_duality restates the two-maximal-curryings theorem under the
  fusion reading.
- BladeAffine.v (8): NEW -- affine feedback descriptor: the
  delta-parameterized arrow unifying lj (delta=0) and alj (delta=1),
  round trips proved once, instance corollaries recover both exactly.
- BladeShape.v (3): NEW -- enumShape NoDup via fixed canonical lengths
  and unique app-splitting.
- BladeCompound.v (11): rank-k Compound arrow; compoundk_denotation at
  positive rank, compound_enum_denotation at every rank (a rank-zero
  wrapper that tests M []; compound_rank_zero_ignores_mask pins why it is
  needed -- audit 2026-10-15, F05).
- BladeSafety.v (9): NEW -- bounds safety with a failure model:
  verified triangular offset arithmetic (total, correct, in-range,
  injective; closed form checked), sigma-typed access where
  typability alone discharges safety, and buffer-elimination fusion
  correctness (12.1 with a real store between stages). BladeCore
  sec 7 re-annotated; indexing_total marked do-not-cite.
- BladeMonad.v (18): the computation monad (MonadPlus laws
  exactly as the text states them; right distribution honestly fails);
  plan-level plus with evaluation homomorphism; rank-changing
  pipelines (veval_blocks, curry_concat, pipeT); section 12.5 laws
  (parallel assoc exact, commutativity as Permutation, application
  non-commutativity witness).
- BladeCauchy.v (15): the r = 2 Cauchy storage split: any
  jointly-symmetric tensor = sym(x)sym + antisym(x)antisym components,
  each per-dim product-canonical, with signed lossless access and
  exact cell accounting (36 + 9 = 45 from live enumerations).
- BladeDichotomy.v (26): the r >= 3 storage dichotomy, closing
  BladeCauchy's boundary both ways at r = 3: an explicit nonzero
  symmetric witness whose sym AND alt components vanish identically;
  NO width-2 scalar-access scheme over ANY commutative ring (three
  indicator tensors + a 3x3 determinant, storage not even assumed
  linear); the m = 3! = 6 scheme reconstructs everywhere; the
  division-free isotypic access rule through integer S_3 irrep
  matrices (6T = triv + sgn + 2*trace, Wedderburn 1+1+4 = 6); double-
  coset cell accounting = C(LM+2,3) pinned at extents 2 and 3.
- BladeDichotomyTies.v (27): the dichotomy BELOW the free cell (extents
  L or M < r, where a tie-breaking rule picks each tuple's sorter).  Of
  the 4096 rules at (3,2,2) exactly 4 admit width 2 -- the parity-graded
  ones (four_of_4096); a 001-type and a 011-type tuple sharing a sorter
  refutes width 2 at extent (2,2) and width 3 at (2,3) over any ring
  (lat_overlap_refutes_width2/3: 3x3 and 4x4 unitriangular determinant
  certificates); explicit width-2 / width-3 schemes for the
  parity-graded rules at both extents (scheme322_sound,
  scheme323_sound).  Not an exception to r!, which needs a free cell; the
  old "dies at (3,2,3)" was wrong.  Scripts: proofs/scripts/dichotomy-ties/.
- BladeCompute.v (24): the computation model: materialized
  evaluation; V o P = id (counit identity / Theorem 2.1 core);
  non-faithfulness (12.7); compose-apply duality (12.1) via map_map;
  slot interchange (2-slot instance of the currying/composition
  correspondence); rank-0 convergence + fuse2_pairs (12.2); wrap
  round trips (12.3/12.4); MonadPlus value laws; deduced
  commutativity (9.19/9.20).
- BladeDeduce.v (20): soundness kernel of the stage-3 signature
  deduction (src/Deduce.fs): table-1 mirror rules (comm -> invariant,
  antisym -> anti-invariant); table-2 sign composition
  (PNeg.PNeg = PInv through sign-multiplicative ops, mixed product,
  joint-linear sum); the sign chain rule (one odd position flips, two
  cancel); adjacent transpositions generate Sn (list form, via
  Permutation induction); the all-arity AC-fold pack license
  (exchange_law + packfold_permutation, proved BY the adjacent
  theorem); no signed exchange law (abstract collapse + Z subtraction
  refutation) -- why packs never claim antisymmetry. Consumers:
  output_symmetry_soundness / output_antisymmetry_soundness
  (BladeLowering) take exactly the facts produced here.
- BladeLex.v (12): lex-sortedness at the arrow level; enum,
  affine, and Compound instances inherit; offset order embeds lex
  order (enum_offset_respects_lex).
- BladeCounting.v (15): the general counting theorem: no
  lossless product layout at any d >= 2, n_j >= 2, r >= 2, in both
  enumeration and binomial form; injection-plus-witness proof over the
  enumerations, pigeonhole via NoDup_incl_length. has_completion
  (the FilteredIdx residual, executable); denotation theorem at every
  rank (exactly the in-bounds mask-true tuples, each once); rank-2
  concrete instance subsumed.
- BladeMixedRadix.v (20): NEW -- the product-shape rank/unrank
  bijection, the POSITIVE complement to BladeCounting: across
  DISTINCT identity groups, per-group ranks composed mixed-radix
  form a lossless layout (srank_in_range, sunrank_srank, sunrank_in,
  srank_sunrank, srank_injective; packaged as
  mixed_radix_bijection), with cell count
  prod_j C(u_j - l_j + r_j - 1, r_j) (shapeCard_binom).  None of the
  arithmetic is new: per-group ranks are classical (combinadics;
  ADOL-C tensor_address; Neidinger 2005) and the composed mixed-radix
  layout is CTF's calc_idx_arr / sy_calc_idx_arr with sy_packed_size
  as its size formula (Solomonik et al., IPDPS 2013).  The contribution
  is the machine-checked two-sided layout CONTRACT (range, membership,
  both round trips) over the tower's own enumeration -- not a new
  layout principle.
- BladeJacobian.v (47): the AD seam, at the level the compiler actually
  differentiates: SYMBOLIC differentiation over a small expression
  language (Grad.fs's derivRule table as a FORMAL derivative slot; no
  real analysis anywhere).  Differentiation is equivariant under
  renaming (d_ren_equivariant) and a congruence for the ring-law
  equivalence aceq (d_respects_aceq); the JACOBIAN SYMMETRY TRANSFER --
  a structurally symmetric primal has partials that are each other's
  swap images (jacobian_symmetry_transfer).  That is EQUIVARIANCE, not
  per-partial symmetry (single_partial_not_symmetric: d/dx of x*y); the
  pair of partials is stored losslessly through the channel-exchanging
  chan_read (jpair_equivariant, channel_aware_round_trip; audit
  2026-10-15, F02) -- and the emitted jvp tangent is invariant under
  the JOINT pair swap (tangent_joint_swap).  Refutation half: SEMANTIC
  primal symmetry alone does NOT transfer
  (semantic_hypothesis_insufficient), so the license must come from the
  structural judgment, never from semantic accident.  The multiplicity
  rule: d/d(stored canonical cell) of the canonical-access contraction
  is the orbit sum of cotangents, off-diagonal x2 and diagonal x1
  (symmetric_accumulation), with n = 3 pins computed.  Rank 2 and one
  transposition; joint swaps only (per_dim_swap_not_symmetry stands);
  nat semiring, so quotient/negation kernels are out of scope.
- BladeSymPower.v (47): NEW -- the ML elaborator's counting obligations
  (retired transforms-as-types plan, 3.2/3.3b).  The S2 partition:
  a diagonal path's free cells are the tau-triangle (s2_cells_spec),
  the two halves are exhibited division-free as tri_le / tri_lt with
  2*tri_le m = m(m+1) and 2*tri_lt m = m(m-1), and over any kept-path
  list sym_total + alt_total = dense_total (s2_split_is_partition =
  MLSpec.s2TpSplitIsPartition; 3.2's tables 10 = 7+3, 48 = 28+20
  computed).  The copy-splitting counts: the sum over degree
  compositions of prod_i C(n_i+k_i-1, k_i) is C(sum n_i + k - 1, k)
  (sym_copy_splitting) and the exterior twin is Vandermonde
  (alt_copy_splitting) -- the cardinalities MLSpec.powerSpec asserts,
  over an explicit enumeration of the compositions.
- BladePartition.v (61): NEW -- set partitions as restricted growth
  strings, the stage 5a-i obligations of the retired transforms-as-types
  plan 3.6 (MLPermSpec).  The RGS enumeration is an ARROW instance
  (heads b = seq 0 (S b), step b x = max b (S x)), so sound/complete/
  NoDup/lex-sorted are BladeArrow + BladeLex instantiated.  Counts: the
  block-count fibre is a Stirling number (rgs_enum_block_fibres, via a
  first-position recurrence proved equal to Stirling's last-position
  one), the whole enumeration is Bell (rgs_enum_length; Bell 0..6 =
  1,1,2,5,15,52,203 computed), and the <= N-block filter the compiler
  ships is the truncated Stirling sum (rgs_enum_le_count_min);
  perm_weight_dim/perm_bias_dim = Bell at N >= K+L, with 3.6's DeepSets
  (2) and Maron (15 + 2) anchors as pins.  THE KEYSTONE,
  rgs_lex_extends_refinement: coarsening implies lex-<=, so the
  coarsest-first emission order extends refinement -- PROVED AS STATED,
  no convention swap.  The 3.6 fallback order is discharged too
  (coarsens_blocks_le by pigeonhole + P2 as tiebreak).  The witness
  certificate, over the compiler's list (the s2_cells_spec discipline):
  B_spec unfolds indicator evaluation to the coarsening relation, and
  witness_matrix_unitriangular turns P2 + lex-sortedness into
  unitriangularity of the witness-evaluation matrix -- integer
  independence, no float, no rank decision.  Orientation pinned by
  computed matrices at m = 2, 3.  Spanning (orbit-basis completeness) is
  cited, not proved (6.1(a)).
- BladePointGroup.v (58): NEW -- the point-group registry
  (MLPointSpec.fs) checked by computation, stage 5b-0 of the retired
  transforms-as-types plan 3.6/7.  Integer matrices over the two
  3.6-canonical tables C4 and D4 (every entry in {-1,0,1}), the word
  sets and Cayley tables FIXED as data: the tables are groups
  (c4/d4_table_is_group), the word set is multiplication-closed in every
  irrep (c4/d4_word_set_closed), the faithful E enumerations are 4 and 8
  distinct matrices (c4/d4_element_count), the generator images satisfy
  the presentations and respect the group law (c4/d4_generator_relations,
  c4/d4_rep_property).  FS INDICATORS COMPUTED, NOT DECLARED:
  sum_g tr(rho(g)^2) is 4,4,0 at C4 and 8,8,8,8,8 at D4, exactly |G|
  times the indicator (c4/d4_fs_exact), matching MLPointSpec's FsType
  column (c4/d4_fs_computed_eq_declared) -- C4's E is the only C-type
  label.  e is e_of_fs of that computed indicator, so the 3.6 contrast
  anchor is a CHAIN: pg_hom_dim_c4_contrast = 9 vs
  pg_hom_dim_d4_contrast = 5 on one spec shape, with the e == 1 naive
  control collapsing 9 onto 5.  J identities for the [Id, J] emitted
  basis (J_square_is_neg_id, J_commutes_with_generator/_C4_E) plus
  Gram = d*I (c4E_end_gram_is_d_id) and both negative controls
  (a spurious diag(1,-1) End column dies at R90; J fails at D4's
  R-type E).  R-Burnside sum d^2/e = |G| with the quotient exhibited
  (c4/d4_rburnside, _exact).  End-basis completeness (Schur over R) is
  cited per 6.1's closure and oracle-discharged (Test_PgOracle.fs).
- BladeWordClosure.v (18): NEW -- word closure for the finite
  equivariance discharge, stage 6b of the retired transforms-as-types
  plan 3.5/7 and the discrete row of 8's BladeGenerator split.  A map
  intertwining the GENERATORS of a finite group intertwines every
  element: word_closure by induction on word length over arbitrary
  carriers and arbitrary generator-indexed actions,
  generators_suffice_on_word_set as the form the discharge uses (a
  group presented by its word set), wact_app and
  wact_triv as the word-action algebra.  The same content over an
  ABSTRACT MULTIPLICATION TABLE, no words:
  equivariance_closed_under_product, whose hypotheses are exactly
  BladePointGroup's c4/d4_rep_property.  Instantiated at the C4/D4 E
  plane over Z*Z and PINNED to the shipped matrices (rot_is_R90,
  mir_is_Sref), with the three corpus anchors: hand-written J = R90 is
  C4-equivariant everywhere from one generator check
  (J_equivariant_on_c4_words, _at_every_c4_element) and fails at D4's
  mirror (J_not_d4_equivariant); x^2+y^2 is invariant at both groups
  (nsq_invariant_on_c4_words, _on_d4_words); x^2-y^2 is not, and it
  SIGN-FLIPS at the generator r (diffsq_not_c4_invariant,
  diffsq_flips_under_r).  BELT AND BRACES IN OPPOSITE DIRECTIONS:
  MLPolyExtract.fs checks all |G| <= 8 elements, this file proves the
  generators would have sufficed.  The polynomial layer is absent by
  design -- f is an arbitrary function, so the lemma covers extracted
  normal forms by being indifferent to them.
- BladeRepStatus.v (18): NEW -- soundness of the typed representation-status
  transfer table, the retired equivariance-in-types plan stage B4 (src/ml/compiler/
  MLEquiv.fs's `judge`).  Modeled abstractly (no concrete group, no
  concrete representation): a function of a G-set input is INVARIANT if it
  cannot see the action, and TRANSFORMS AS a representation rho if moving
  the input by g is the same as applying rho g to the output -- exactly
  MLEquiv's Inv / Rep spec conditional-theorem reading.  One theorem per
  transfer-table row that ever answers Rep or Inv: neg_covariant /
  sum_covariant / diff_covariant (unary pass-through and Rep +/- Rep, same
  spec -- diff derived from sum through negation via three bookkeeping
  lemmas, rho_zero/rho_neg/group_idempotent_is_zero, that get from "rho is
  additive" to "rho commutes with 0 and -"); scalar_scale_covariant
  (Inv-scalar * Rep -> Rep); inv_closure_binop (Inv op Inv -> Inv, any
  operator); const_invariant (literals); certified_call_sound and
  certified_call_inv_arg_sound (the pinned-callee arm -- an equivariant F
  composed with a covariant f stays covariant, with and without an extra
  invariant argument); inv_call_inv (the uncertified-callee arm, modeled
  over a list of arguments so one theorem covers every arity);
  branch_agree_sound (ExprIf under joinStatus: invariant condition, arms
  agreeing on the same rho); equivariance_downward + the
  subgroup_action_and_representation corollary (the A3/D1 subgroup-meet
  direction's soundness anchor -- not yet a MLEquiv table row).  Opaque
  needs no theorem: it asserts nothing (closing remark in the file).
- BladeWreath.v (85): NEW -- product symmetry over DECLARED-SYMMETRIC
  inputs (formalism 3.4/12.5), the INPUT-side companion to BladeCore's
  output-side refutations.  Two rank-r symmetric tensors and a pointwise
  kernel T[I,J] = f(A[I], B[J]): block-wise S_r x S_r is licensed at
  general r for ANY kernel, no hypothesis on f at all
  (block_product_symmetry_soundness), with the hypotheses shown
  satisfiable at every r (symsum_symmetric,
  block_product_symmetry_nonvacuous).  Commutativity does NOT buy the
  BLOCK SWAP for DISTINCT inputs (block_swap_not_licensed -- Theorem
  9.17 / BladeLowering's SharedUnitsInsufficient raised from r = 1 to
  r = 2); with the argument REPEATED it does, and the licensed group
  becomes the WREATH product S_r wr S_2 at general r, swap flag and both
  block permutations in one statement (wreath_full_invariance).  The
  wreath group is STRICTLY inside S_{2r}: two tuples in one S_4 orbit
  carry different values (s4_orbit_not_licensed, same_s4_orbit), so the
  sound joint form for a comm-repeated symmetric argument is the wreath
  product, not S_{2r} (docs/plan-orbit-index-types.md).  EXACTNESS AT
  r = 2 BY ENUMERATION over all 24 slot permutations and all 16 index
  tuples: the distinct-input stabilizer is EXACTLY the 4-element block
  group and the repeated-input stabilizer EXACTLY the 8-element wreath
  group (distinct_stabilizer_is_block_group,
  repeated_stabilizer_is_wreath), both sets checked to be
  composition-closed permutation groups.  The
  exactness is not witness luck: degeneracy_criterion sweeps every
  symmetric 2x2 table with entries < 5 and shows the stabilizer jumps to
  all of S_4 exactly on the rank-one locus a*c = b^2 (where the output is
  a 4-fold tensor power), and is the wreath group everywhere else.
  Lossless per-block canonical access closes it
  (block_canonical_access, and block_canonical_access_general at any r):
  SymIdx<r,n> (x) SymIdx<r,n> product-simplex storage, C(n+r-1,r)^2
  cells, is exact for distinct symmetric inputs -- no contradiction with
  BladeCore's counting_lemma_r2, which refutes product storage for the
  JOINT-symmetric object of ONE identity group (different object,
  different group; the contrast is stated in the file).  Extent-6
  re-enumeration (24 permutations x 1296 tuples, kernel a parameter):
  the same groups EXACTLY at 6x6 for multiplication AND addition
  (distinct6_stabilizer_is_block_group, repeated6_stabilizer_is_wreath,
  repeated6_add_stabilizer_is_wreath); the rank-one degeneracy scales
  (rank1_6_degenerates_to_s4), and the degeneracy locus is
  KERNEL-RELATIVE -- the additive analogue u (+) u collapses to full
  S_4 under f = + while staying exactly wreath under f = *
  (additive_rank1_6_degenerates_to_s4, additive_locus_is_kernel_relative).
  EXACTNESS ONE RANK PAST THE SEED (section 10): the same question at
  r = 3, where the margin is wide -- 648 of the 720 permutations of S_6
  must fail, 6-cycles and block interleavings included -- enumerated
  completely against all 3^6 = 729 index tuples.  The permutation list is
  GENERATED and then certified to BE S_6 (720 entries, pairwise distinct,
  each a bijection: perms720_card, perms720_are_bijections,
  perms720_distinct), and both candidate groups are DEFINED by the
  block-preserving predicate and then shown closed and correctly sized
  (block36_card, wreath72_card, block36_is_group, wreath72_is_group,
  block36_subgroup_of_wreath72); the rank-3 accessor goes through
  (min, median, max), so S_3 input symmetry is definitional
  (symtab3_perm, symtab3_S3).  Four regimes, exactly as predicted:
  repeated + commutative gives EXACTLY the 72-element wreath group
  (repeated_r3_stabilizer_is_wreath, also under Nat.add:
  repeated_r3_add_stabilizer_is_wreath), distinct inputs EXACTLY the
  36-element block group (distinct_r3_stabilizer_is_block_group),
  repeated + NONcommutative drops to the same 36
  (noncomm_r3_loses_the_swap -- same input, same enumeration, kernel
  x^2 y instead of a commutative one, so exactly the 36
  swap-containing permutations die: the Z_2 factor IS the commutativity
  license and nothing else), and rank-one collapses to all 720
  (rank1_r3_admits_the_pinned_refutations).  Chain
  block36_lt_wreath72_lt_s6 (36 < 72 < 720) derived, not re-enumerated.
  Three permutations S_6 allows and the wreath group forbids are pinned
  with the tuple where the output disagrees -- a 6-cycle, a full
  interleaving, and the MINIMAL departure of one slot across the block
  boundary (r3_pinned_are_not_wreath, r3_cross_one_violates,
  r3_interleave_violates, r3_sixcycle_violates).  SCOPE: the orders are
  now computed by complete enumeration at r = 2 (extents 2 and 6) and
  r = 3 (extent 3); past r = 3 the enumeration leaves Coq's reach
  (r = 4 is 40320 permutations x 3^8 tuples) and r = 4, r = 5 are
  confirmed only EXTERNALLY by exhaustive exact-integer witness
  enumeration -- evidence, not a Coq proof.  General-r exactness is
  still open.
- BladeLayout.v (173): NEW -- STRIDING PARITY: the layout group and the
  4-element character ceiling the H/Stab framework puts on it.  A layout
  assigns d axes to memory levels and a direction to each, so layouts are
  the hyperoctahedral group B_d = Z_2^d : S_d, order 2^d d! (orders 8, 48,
  384 computed; closure, inverses, associativity and normality of the flip
  subgroup all checked as theorems over the enumerated tables).  THE
  HEADLINE: BladeLowering's framework has exactly two grant forms, so the
  grade of a licensed move composes by XOR (graded_invariant_compose,
  licensed_compose) -- anti composed with anti is INVARIANT
  (licensed_anti_anti) -- the grade is unique off the degenerate locus
  where neg has no non-fixed point (sign_determined), and there is no
  third form (grant_forms_exhausted).  All of that is at arbitrary rank,
  arbitrary kernel, arbitrary index type.  So the licensing vocabulary is
  Hom(B_d, Z_2), and that group has EXACTLY 4 elements: four exhibited and
  checked (trivial, permutation sign, flip parity, their xor), pairwise
  distinct, and complete by the generator argument -- B_d is generated by
  the COXETER set (all d-1 adjacent transpositions plus one flip;
  b2/b3_generated_by_coxeter, with a word carried for every element), one
  transposition plus one flip is NOT enough past d = 2
  (tau_phi_does_not_generate_b3, 8 of 48), conjugacy forces one value on
  all transpositions and one on all flips while keeping the two classes
  apart (transposition_not_conjugate_to_flip_3), hence
  b2/b3_character_classified: every character equals chi_of on its two
  generator values.  FORWARD CANONICALIZATION IS A QUOTIENT, not a
  restriction: direction is free gauge exactly when the reduce monoid is
  commutative AND associative (direction_is_free_gauge, with both
  hypotheses separately refuted), Z_2^d is normal, B_d/Z_2^d has d! cosets
  (quotient_coset_count at d = 2,3,4), and the rule-out factor is
  MULTIPLICATIVE -- 2^d from direction with no declaration at all, times
  |G_S| from the declaration (ruleout_no_declaration,
  ruleout_full_symmetry, with orbit representatives proved stable).
  Exactly the 2 characters trivial on the flips descend
  (exactly_two_characters_descend) -- they are SymIdx (+1) and AntisymIdx
  (-1), so the whole representation theory needed for forward layout
  selection is already in the type system; the other 2 are the sign a
  backward layout picks up on the way to its forward representative.
  CONTRAST: 2 (resp. 4) characters, constant in d, against #irreps = the
  partition count 1,2,3,5,7,11,15,22,30,42 (resp. the bipartition count
  2,5,10,20,36,65,110,185,300,481), both computed here and both growing
  without bound; the irrep classifications themselves are classical and
  cited.  THE GUARANTEE (section 5): reference cost is the Kendall-tau
  inversion count between a reference's memory-axis order and the loop
  order, cost 0 is formalism section 9's outermost-slowest ideal and is
  attained (kendall_self_is_zero); the licensed search space -- every
  combination of licensed moves crossed with every loop order -- is
  enumerated EXHAUSTIVELY, and canonical form (minimum cost, lex tie-break)
  is proved to lie in that space and to be a cost minimizer of it at ANY d,
  ANY licensed group, ANY reference set (canonical_is_in_space,
  canonical_is_cost_minimal), and the reported minimum best_cost (folded
  from the first candidate; it used to be seeded with 99 and capped there,
  audit 2026-10-15, S02) equals the canonical schedule's cost on every
  nonempty space (best_cost_agrees_canon, best_cost_is_canon_cost; pin
  best_cost_no_sentinel_cap = 100), with uniqueness decided per instance and
  is_canonical the decision procedure -- the layout analogue of asking
  whether an index tuple is sorted.  Worked case where the declaration is
  load-bearing: C[i,j] = A[i,j] A[j,i], where NO loop order reaches cost 0
  (tpair_zero_unreachable_without_declaration) and the symmetry rewrite
  does (tpair_symmetry_reaches_zero), value-preserving up to the character
  (canonicalization_preserves_value_up_to_character) and simply wrong
  without one.  Matrix square is recorded as the honest CONTRAST: loop
  reordering alone already reaches 0 there
  (msq_loop_reordering_suffices), so it is not evidence for the
  declaration.  Propagation closes it: characters compose by xor along a
  pipeline (character_composes), instantiated on the transpose bridge
  (A B)^T = eps_A eps_B (B A) in all four sign cases at general n and
  pinned at 3x3 over Z.  Scope limit stated in the file: total cost 0 is
  NECESSARY but not SUFFICIENT for fastest -- the metric ranks stride
  coherence, not reuse or vectorization -- and no claim about cache
  hardware is made anywhere.
- BladeOptimal.v (73): NEW -- UNIFORM OPTIMALITY, one nest
  (docs/plans/plan-uniform-optimality.md T1/T1'/T2).  Soundness and
  exactness compare the compiler's choice against other GRANTS; this file
  compares it against every PROGRAM.  The kernel is an oracle known only
  to lie in the declared law class; a program (prog: adaptive, any order)
  owes the right output for every kernel in the class.  ABSTRACT BOUND:
  cells whose argument tuples lie in pairwise distinct classes, each
  class perturbable inside the law class, cost one query each
  (orbit_lower_bound -- the adversary moves the kernel on the one class
  never asked about, and run_agree says the program cannot tell); an
  opaque-cell store is the non-adaptive program that asks every cell, so
  the cell count obeys the same bound (orbit_storage_bound).  INSTANCES,
  each closed by an attaining program: H = S_r over one array --
  C(n+r-1, r) forced and attained by BladeDMWF's enum, which also serves
  every cell of the dense index space by sorting the index tuple
  (sym_nest_lower_bound, sym_nest_storage_bound, sym_nest_attained,
  uniform_optimality_sym); the law class is the tower's own
  (invariant_under every perm_pair), proved equal to constant-on-sorted-
  tabulations (Kcls_Ksym, Ksym_Kcls -- the converse turns a list
  Permutation into a position permutation with an inverse).  H-AND-STAB
  PROPER: H = S_R over several arrays, so G is the Young subgroup and the
  forced count is BladeMixedRadix's shapeCard = prod_j C(n_j+r_j-1, r_j)
  (young_nest_lower_bound, young_nest_attained, uniform_optimality_young);
  new content svals_separate (generic data remembers its array, so a
  permutation of the whole value tuple restricts to one per block);
  shargs_is_Out ties the shape to BladeLowering's Out at binding sgrp;
  uniform_optimality_young_nat discharges genericity by Cantor pairing.
  SIGNED, r = 2 (antiinvariant_under, neg = Z.opp): the strict pairs are
  free -- coherently orientable -- and cost C(n, 2) queries
  (antisym_lower_bound, antisym_attained); the diagonal is not, every
  kernel in the class vanishes there (antisym_diagonal_forced_zero), and
  the attaining program spends nothing on it: AntisymIdx storing no
  diagonal is forced, not chosen.  REFUTATION: on a constant array one
  query answers every cell (nongeneric_data_beats_bound) -- the bound is
  about generic data, hence about every data-oblivious schedule.  Scope:
  H = S_R at any binding, plus the sign character at r = 2; a proper
  subgroup H, the signed case at general r, and non-opaque storage are
  prose.  Cost is evaluations and cells, NOT time -- with BladeLayout a
  second necessary condition for fastest, still no sufficient one.
- BladeOrbitWork.v (42): NEW -- UNIFORM OPTIMALITY, pipelines (plan T3).
  Output cells are terms over data leaves and several kernel symbols
  (unary/binary, some declared commutative), every symbol an oracle.
  Perturbing one kernel changes what every downstream kernel sees, so the
  proof runs in a FREE MODEL: kfree is a perfect hash of its canonical
  query, so a value is the name of a subterm class.  An unasked class has
  a minimal unasked subterm (min_bad); moving the oracle there leaves
  everything below unchanged and sends the subterm to a spare value
  (below_same, root_fresh); injectivity carries the change to the root
  (taint_up, clean_not_taint).  Hence orbit_work_lower_bound: at least
  one question per distinct subterm class modulo the laws -- the size of
  the maximally shared term DAG.  ATTAINED by the memoized evaluator
  (memo_prog: look the CANONICAL query up before asking), correct for
  every oracle in the class and never more than one question per class
  (memo_prog_correct, memo_prog_cost), exactly one in the free model
  (orbit_work_attained, uniform_optimality_pipeline).  THE ORBIT WORK
  FORMULA W = sum_v omega(G_v, X_v), each node over its own support modulo
  its own group, checked on Out(i,j) = g(h(A i), h(A j)) with g comm:
  W = n + C(n+1, 2) (two_node_orbit_work) against 3 n^2 class occurrences
  in the fused dense nest (two_node_fused_work) -- the support gap and the
  group gap in one number; forced and attained (two_node_optimal).  Every
  hypothesis closed over nat by Cantor pairing (orbit_work_nat,
  two_node_orbit_work_nat); two_node_computed pins n = 3 by vm_compute
  (9 questions, 27 occurrences).  Scope: arity <= 2, commutativity only;
  FOLDS NOT MODELLED (sharing across overlapping fibers is Ensemble
  Computation, NP-complete); the general schema formula is prose.
- BladeDeduceExact.v (34): NEW -- WHAT SYMMETRY DEDUCTION IS EXACT FOR
  (plan T4; implementation src/Deduce.fs).  BladeDeduce proves every rule
  that ANSWERS sound; this file asks whether silence was warranted.  In
  BladeOrbitWork's term model (a kernel body is a term over its
  parameters, operator symbols uninterpreted up to a declared
  commutativity): two bodies agree under EVERY interpretation respecting
  the laws, on all data, iff they are equal modulo the laws
  (uniform_equality_exact -- soundness by induction, completeness because
  the free model is faithful, free_faithful); so the uniform symmetry
  group of a body is its syntactic automorphism group modulo the laws,
  decidable by a structural walk (uniform_symmetry_is_automorphism, teqb).
  src/Deduce.fs's mirrorEq, modelled node for node, IS that walk composed
  with the swap (mirror_spec), and the deduction rule answers PInv on a
  transposition EXACTLY when it is a uniform symmetry (parfix_exact).  The
  granted group is the one generated by the certified adjacent
  transpositions: sound (deduced_group_sound), and containing every group
  generated by adjacent transpositions inside the symmetry group
  (deduced_is_maximal, deduced_group_largest) -- the largest
  contiguous-block Young subgroup, which young_generated shows is
  generated by its interior adjacent transpositions (BladeDeduce's
  adjacent_transpositions_generate, from one block to a shape).  THE
  FINDING: par models the rule in the order it shipped until 2026-09-19 --
  mirror first, a mirror hit answering from the op's swap class alone --
  which was sound (par_sound, par_le_parfix) but missed (x + y) / (y + x)
  (shipped_rule_incomplete): under a non-commuting op the mirror hit
  answered "no claim" without looking at the operands.  The compiler
  confirmed it (no BL4010, and a false `anticomm` pin accepted where
  BL4013 should refuse); parityOf now falls through to the chain rule and
  tests/corpus/symmetry/049-051 pin it.  OUT OF REACH BY DESIGN, each a
  closed witness: a symmetry that is no product of adjacent ones
  (nonadjacent_symmetry_missed, g(h(a,c), b)) and a non-Young group
  (wreath_symmetry_missed, g(h(a,b), h(c,d)): S_2 x S_2 deduced, order-8
  wreath product present).  Scope: the UNSIGNED fragment -- PNeg, PConj,
  call summaries, reduce, if/match and let-flattening are not modelled;
  associativity is deliberately not a law.
- BladeSummary.v (41): NEW -- EXACT RECURRENCE REDUCTION, the certificate
  calculus (research draft
  docs/research/exact-recurrence-reduction-proofs.md, P1-P3; backs NO
  shipped compiler feature).  A recurrence F observed through h may be
  replaced by a recurrence G on summaries q when q (F u x) = G u (q x)
  and h x = hb (q x) hold on an invariant set.  Then every prefix
  observation of every finite execution agrees (summary_run_sound,
  summary_trace_sound); a policy choosing inputs from the observation
  history chooses the same inputs (summary_feedback_sound); a guard that
  factors through the summary stops both at the same step, with budget
  exhaustion (BL8010) preserved as an outcome (summary_guard_sound), and
  the frozen-after-stop recurrence is itself certified
  (summary_guard_certificate, guarded_state).  Certificates compose
  (summary_compose_sound) and pair (summary_product_sound) -- the pairing
  only with the shared arguments in its premise, and
  isolated_certificates_do_not_compose is the closed witness.  Beyond a
  time-shaped chain: a finite dependency graph in topological order with
  per-node summaries and shared predecessors (summary_dag_sound), terms
  (summary_tree_sound), and a k-lag recurrence under the zero-history
  convention as a first-order recurrence on its window
  (lag_window_sound).  THE LOWER-BOUND HALF WITHOUT ANALYSIS: a certified
  summary never identifies two states some input word tells apart
  (summary_refines_future); future-equivalence is the coarsest congruence
  preserving the observation (future_equiv_coarsest); so ONE pair of
  states with equal summaries and different next summaries refutes a
  candidate summary against EVERY update function
  (collision_refutes_update, collision_refutes_reduction), n pairwise
  distinguishable states force n summary values
  (summary_card_lower_bound, countdown_needs_n_values), and a consumer
  that reads the whole state admits no compression
  (identity_observation_forces_injective).  Abstract types, induction and
  equality only.
- BladeMomentClosure.v (86): NEW -- EXACT RECURRENCE REDUCTION, the
  algebra (same draft, P4, P5, P8-P10 and polynomial forms of P4a, P6,
  P7), over an ABSTRACT commutative ring.  Under the shared-coefficient
  update x_i' = a x_i + b the power sums close at every k and every
  extent, p_k' = sum_j C(k,j) a^j b^(k-j) p_j with the tower's own Pascal
  C (affine_moment_tower_closed, bcl_binomial; r = 2:
  affine_sum_closed, affine_square_sum_closed); with a and b ARBITRARY
  functions of the input and the current summary this is a BladeSummary
  certificate, so r coordinates carry every finite execution at every
  extent (moment_certificate, moment_reduction_sound).  Polynomial
  summaries: closure of the generated algebra is decided on generators
  and supplied expressions are a certificate
  (generators_closed_algebra_closed, poly_certificate_sound).
  DERIVATIVES WITHOUT ANALYSIS: the dual numbers are a commutative ring
  (dual_ring_theory), so the closure theorem holds AT them and its
  tangent part is forward-mode compatibility, with no chain rule invoked
  (moment_tangent_sound; dual_psum is Dq; pullback_SQ is the draft's
  cotangent formula).  REFUSALS: squaring admits no update of (S, Q) of
  any kind at any extent N >= 3, even on strictly positive arrays, and
  the threshold is exact -- the relation holds iff N <= 2
  (square_not_closed_SQ, square_SQ_threshold; the draft's 674/1250 pair
  is pinned, and its P8 threshold N >= d r turns out sufficient, not
  sharp); x -> x^d never closes the sum alone (power_not_closed_S).
  Against POLYNOMIAL encodings, by formal Jacobian rank with the chain
  rule read as dual-number evaluation: poly_rank_bound_1_2 and _2_3,
  hence SQ_needs_two_coordinates and
  squaring_three_steps_need_three_coordinates (minor 96 at (1,2,3)).
  P10: x y^(T+1) is not a polynomial in x, xy, ..., x y^T
  (p10_next_observable_is_new) -- the chain of observable subalgebras
  never stabilizes although (x, y) is an exact state, which no certified
  summary can shrink (p10_needs_two_coordinates, p10_no_identification).
  Units (the draft's 11.3): rescaling x and b by c rescales p_k by c^k
  (affine_update_unit_covariant) -- the summary is a graded product.
  D_factor / lift_basis are the interface BladeRankBound builds the
  general-size bound on.  NOT REACHED: anything against C^1 encodings
  (Rolle / inverse function theorem; Coq's Reals are axiomatic), P8 for
  the general fragment with coefficient polynomials, reverse-mode AD as
  emitted -- each since reached: reals/, and BladeReductionAD.  Exact
  arithmetic only -- floating point is not a ring (BladeNumericContract).
- BladeRankBound.v (49): NEW -- EXACT RECURRENCE REDUCTION, the lower
  bounds at EVERY size (same draft: P6, P4a, P7, P8's refusal and P10 in
  their polynomial forms), with no determinants and no analysis.  The
  one fact of linear algebra needed is that an integer homogeneous system
  with more unknowns than equations has a nonzero solution
  (homogeneous_has_solution, fraction-free elimination;
  elimination_identity is the whole step).  Hence: if s observations
  factor, as identities over the dual numbers, through m < s polynomial
  summary coordinates, then at every point one nonzero combination of
  their differentials vanishes along every direction
  (poly_rank_bound_rows), and along any s directions one nonzero
  combination of the directions is invisible to every observation
  (poly_rank_bound_cols).  poly_rank_certificate is the soundness theorem
  of a certificate checker: a point and s directions whose integer matrix
  of differentials has trivial kernel refute every m < s, and for a
  concrete matrix that premise is `lia`.  With many_roots (a polynomial
  with more distinct roots than coefficients is zero; Horner division
  whose quotient coefficients are tail evaluations):
  moment_summary_needs_r_coordinates (P4a at every r),
  squaring_needs_min_N_H_coordinates (P7 at every N and horizon -- at the
  point x_i = 2^i, along directions 2^l e_l, the draft's GENERALIZED
  Vandermonde matrix is an ordinary one in the nodes 2^(2^t), so neither
  Descartes nor Rolle is needed), power_not_poly_closed (P8's refusal for
  x -> x^d at every d >= 2, r >= 1, with the draft's threshold N >= d r,
  against polynomial G), power_not_closed_SQ (at r = 2 against EVERY G,
  uniformly in d, by one collision), and p10_not_finitely_generated (P10
  to the end: given any finite list of elements of the least observable
  algebra, some observable is not a polynomial in them).  Scope:
  polynomial summaries only -- narrower than the draft's C^1 statements
  and not a substitute for them; P7 is proved here at one point, which is
  all a lower bound needs (the rank at EVERY point is BladeDescartes);
  P8 for pure powers only.
- BladeDescartes.v (28): NEW -- EXACT RECURRENCE REDUCTION, the P7 thread
  (same draft: P7a, P7b, and the rank statements of P7 and P4a AT EVERY
  POINT).  The draft proves P7a by Rolle's theorem, and Rolle's theorem
  is FALSE over Q, so that proof has no axiom-free reading; the statement
  does, by Descartes' rule of signs, whose algebraic proof never asks for
  a root of anything but the polynomial itself.  Multiplying by (X - a),
  a > 0, adds at least one sign variation (mulxc_adds_a_variation;
  descartes_step scans W and (X - a) W together with a two-state
  invariant, AHEAD or TIED); hence a nonzero integer polynomial has at
  most V distinct positive roots (descartes_bound, with BladeRankBound's
  Horner division as the exact factor theorem, mulxc_quot), and at most s
  nonzero monomials with s distinct positive roots force zero
  (sparse_roots = P7a).  P7b in both forms: generalized_vandermonde
  (distinct positive nodes, DISTINCT exponents, trivial kernel) and
  generalized_vandermonde_transpose, by square_kernel_transpose -- a
  square integer matrix with a nonzero left kernel vector has a nonzero
  right one, "row rank = column rank" without determinants.  Hence
  squaring_jacobian_full_rank: at EVERY point with pairwise distinct
  positive coordinates the differentials of the sums observed over
  min(N, Hor) steps of squaring are linearly independent; and
  moment_jacobian_full_rank, the same for p_1 .. p_r at every point with
  distinct coordinates.  Scope: INTEGER points (rational ones reduce by
  homogeneity; real ones do not); independence over Z, equivalently Q;
  what a rank forbids is still BladeRankBound's theorem, against
  polynomial encodings only.
- BladeRankDomain.v (14): NEW -- EXACT RECURRENCE REDUCTION, the algebra of
  the draft's P6 over any integral domain, and the transfer of an integer
  rank -- the axiom-free half of the C^1 thread.  P6 is two facts: the
  chain rule, and "a matrix that factors through m columns has rank at
  most m".  The second is algebra: homogeneous_has_solution_dom
  (BladeRankBound's elimination over ANY integral domain with decidable
  equality) and factor_rows_dependent (if A = C . B with fewer columns in
  C than rows, the rows of A are dependent).  So is the step that carries
  a rank computed exactly over Z to a field one cannot compute in:
  integer_right_inverse_col (a square integer matrix with trivial left
  kernel has a right inverse up to a nonzero scalar, column by column)
  and left_kernel_transfer (along any ring map Z -> K that kills no
  nonzero integer, trivial left kernel over Z gives trivial left kernel
  over K).  Decidable equality, no zero divisors and 1 <> 0 are
  HYPOTHESES on K; nothing about order or completeness.  Written so that
  the file which needs axioms contains nothing but analysis.

- BladeDichotomyGeneral.v (77): the storage dichotomy at EVERY rank: the
  minimal width of a scalar-access per-dimension-canonical scheme at a free
  cell (L, M >= r) is exactly r!, over any integral domain with decidable
  equality (free_cell_needs_factorial, minimal_width_is_factorial); the r!
  scheme reads T(s.a, t.b) as T(a, s^-1 t . b) at every index, values in
  any type (factorial_component_access, factorial_scheme_sound); width 2
  exists iff r <= 2 (width2_iff_rank_le_2).  No Q[S_r]: elimination on the
  r! x r! identity of the orbit indicators (BladeRankDomain) plus index
  algebra over image-list permutations (perms r: length r!, NoDup,
  complete).  BladeDichotomy's Part B hypothesis is the r = 3 instance
  (part_b_hypothesis_refuted_via_general).  Cell accounting through
  general definitions pinned at (3,3,3), (4,2,2), (4,2,3); the general
  identity is not proved.
- BladeProuhet.v (37): NEW -- EXACT RECURRENCE REDUCTION, P8's refusal
  against EVERY update function, by Prouhet-Tarry-Escott collisions.  The
  draft refuses closure of q_r = (p_1 .. p_r) under a degree-d update by
  moving p_(dr) while p_1 .. p_(dr-1) stand still -- local coordinates,
  hence the inverse function theorem.  The algebra in that argument needs
  only a PAIR OF ARRAYS agreeing on p_0 .. p_(dr-1) and disagreeing on
  p_(dr), and such pairs have been known since 1851.  aff_low / aff_top
  (how power-sum differences move under an affine map: the P4 theorem
  read twice); pte, pte_spec (PROUHET'S CONSTRUCTION: (A ++ (B+1),
  B ++ (A+1)) agrees one power further, and its first disagreement is
  -(m+1) times the old one; sizes 2^(m-1)); psum_Fgen / plpow_top (the
  draft's expansion P2: p_r of the image is sum_k c_k p_k with top
  coefficient a_d^r); closure_refused_at_collision (any such pair, where
  a_d does not vanish, refutes every G -- continuous or not; the a_j are
  ARBITRARY functions of the summary); closure_refused_prouhet (every
  d >= 2, r >= 1, N >= 2^(dr-1)); power_never_closes and
  power_never_closes_Z (x -> x^d, unconditionally);
  closure_refused_orthogonal_array (the draft's OWN threshold N = d r
  wherever the ring has an array whose first dr-1 power sums vanish and
  whose (dr)-th does not -- the roots of unity).  Over an abstract
  integral domain of characteristic zero, so it reads at Z, Q, R, C.
  THE THRESHOLD IS 2^(dr-1), NOT THE DRAFT'S d r, and that gap is not
  slack: a pair of extent m agreeing on p_1 .. p_(m-1) is an IDEAL
  Prouhet-Tarry-Escott solution, known over Z only for small m, open in
  general; over R they exist for every m but only by analysis.  For
  coefficient POLYNOMIALS whose leading one vanishes at the Prouhet
  point another collision point is needed; BladeProuhetShift.v supplies
  it, and lowers the pure-power extent to 2^r.

- BladeNewton.v (22): NEW -- EXACT RECURRENCE REDUCTION, Newton's
  identities and what they buy: the axiom-free half of the draft's P8
  threshold N >= d r.  elist / cf (E(Y) = prod (1 - x_i Y) as a
  coefficient list); newton_identities (sum_(j<k) c_j p_(k-j) + k c_k = 0
  for every k, over ANY commutative ring, by induction on the roots:
  adding a root x sends N(k) to N(k) - x N(k-1), newton_cons, the cross
  terms telescoping); newton_difference (the top m coefficients determine
  p_1 .. p_(m-1), and p_m moves with c_m at rate -m); many_roots_dom and
  coefficients_from_values (root counting over any integral domain, so
  two coefficient lists that agree as FUNCTIONS at enough points agree
  coefficient by coefficient); ideal_pair_from_bump (if E(xs) with its
  m-th coefficient bumped by t <> 0 is again some E(ys), then xs and ys
  agree on p_0 .. p_(m-1) and differ on p_m by m t -- an ideal pair of
  their common extent).  Nothing here PRODUCES the second array; that a
  bumped polynomial still splits into real linear factors is analysis
  and lives in reals/.
- BladeProuhetShift.v (52): NEW -- EXACT RECURRENCE REDUCTION, P8's
  refusal at a smaller extent and for every polynomial leading
  coefficient.  power_refused_translated (THE TRANSLATION LEMMA: for
  x -> x^d a pair agreeing on p_0 .. p_r and disagreeing at SOME p_m,
  r < m <= d r, refutes every G -- map both arrays by y -> t y + 1,
  Delta p_(dr) of the images is sum_l C(dr, l) Delta p_l t^l
  (dp_aff_poly), its t^m coefficient is nonzero, and a closing G would
  make it vanish at t = 0 .. dr); power_never_closes_2r and _Z (every
  d >= 2, r >= 1, N >= 2^r, was 2^(dr-1)); squaring_refused_at_3 and
  ideal_pair_squared ((0,3,3) / (1,1,4) at r = d = 2, N = 3, computed);
  prouhet_step / pgen / pgen_spec (Prouhet's step from ANY seed, exact
  new disagreement -(m+1) Delta p_m); seed_closed_form (from (0,3,3) /
  (1,1,4) the first disagreement at p_m is 2 (-1)^m m! at extent
  3 2^(m-3)); power_never_closes_seeded and _Z (N >= 3 2^(r-2), r >= 2);
  lead_forced_zero (a closing G forces a_d to vanish at every
  collision); blocks_vanishing_is_identical (THE DESCENT: append w_k
  copies of Prouhet's stage-(k+1) A_k and D - w_k of its partner B_k;
  the summary moves along TRIANGULAR directions Delta(A_k, B_k), so a
  polynomial of degree <= D vanishing at every grid choice w in
  {0..D}^r vanishes at every r-vector, one coordinate at a time -- no
  determinant, no algebraic independence); closure_refused_polynomial
  (P8's refusal as the draft states it, axiom-free: a_d a polynomial in
  the summary nonzero at SOME r-vector, the lower a_j arbitrary,
  N >= 2^(dr-1) + deg(a_d) (2^r - 1), against every G).  The sharp
  real/complex thresholds (Waring, Ritt) need the fundamental theorem
  of algebra and are not here; the free-entries route pays
  deg(a_d) (2^r - 1) entries, not r.
- BladeNumericContract.v (39): NEW -- EXACT RECURRENCE REDUCTION, the
  numerical contract (the draft's 11.2): which arithmetic the certificate
  theorems may be run in.  Zm / Zm_ring_theory (integers modulo m as a
  ring with LEIBNIZ equality -- proofs of a boolean equation are unique,
  Eqdep_dec, no axiom); wrapped_moment_reduction_sound (the reduction
  theorem read in it: exact in wrapping arithmetic, overflow included);
  wrapped_observation_exact / int64_observation_exact (the wrapped
  REDUCED run carries the residues of the true ORIGINAL moments, so a
  representable moment is returned exactly whatever overflowed on the
  way); rational_moment_reduction_sound (Qc).  rne (round to nearest,
  ties to even, precision p, on integer data):
  rounding_breaks_update_original_inexact and ..._reduced_inexact (at
  EVERY precision p >= 2 the S' formula and the particle-wise fold
  disagree -- once each way round, so neither is the accurate one);
  no_ordering_recovers_the_reduced_value (three particles, p in
  {24, 53, 64, 113}: every ordering and parenthesization of the original
  fold gives one value, every ordering of the reduced form another -- a
  reassociation license is not a distributivity license).  FINDING:
  Blade emits int64_t without -fwrapv, so signed overflow is undefined in
  the emitted C++ and the wrapping theorems describe it only where
  nothing overflows.
- BladeReduceCompiler.v (63): NEW -- EXACT RECURRENCE REDUCTION, the
  draft's section-12 research target on P8's fragment: a source fragment
  (particles updated by x' = sum_j a_j x^j, the a_j integer-coefficient
  polynomial expressions in the moments and in run-constant parameters),
  a classifier, a GENERATED reduced program, and the theorem that they
  agree.  grid_complete / nonroot / nonroot_none / nonroot_some_K (THE
  ZERO TEST: a computable grid search, sound and COMPLETE over integral
  domains of characteristic zero -- one coordinate at a time, by root
  counting); strip; classify with classify_total (three outcomes as the
  draft asks; on this fragment Unknown never occurs) and classify_refused
  (a refusal carries the effective degree, the leading coefficient and an
  integer point where it is nonzero); Gk / rprog_of / compile (r
  expressions over the summary, the parameters and ONE variable for the
  extent -- built once, uniformly in N); compile_certificate /
  compile_sound (THE COMPILER THEOREM: every prefix observation of every
  finite execution, every extent, every parameter vector);
  compile_sound_unstripped (ANY commutative ring when the zero test
  stripped nothing -- wrapping integers, dual numbers); compiler_runs /
  compiled_affine_runs (the classifier and the generated program run by
  the kernel, including an identically-zero quadratic term and the
  draft's "special parameter value" case).  A MODEL fragment: nothing in
  src/ implements or is checked against it.  That a refusal means the
  FIXED summary (the first r power sums) does not close is
  reals/BladeReduceClassification.v.  It does not mean no reduced program
  exists: the classifier ignores the observer, and a squaring program with
  a constant observer is refused yet has a one-state reduction (audit
  2026-10-15, R02).  compile itself does not check wf
  (compile_does_not_validate_wf: an escaped variable compiles to the wrong
  summary); the checked entry compile_checked has compile_checked_sound /
  compile_checked_certificate with NO wf premise and refuses the
  escaped-variable and rank-zero programs (audit 2026-10-15, R01).
- BladeReductionAD.v (24): NEW -- EXACT RECURRENCE REDUCTION, the AD
  contract (the draft's 11.4): the rules src/Grad*.fs applies, modelled on
  polynomial expressions.  tan / tan_is_dual (the forward rules compute
  exactly the dual-number tangent of P5); adj / adj_pairing (the reverse
  rules -- add: both sides get the cotangent; mul: c r left, c l right;
  accumulate at a variable -- are the TRANSPOSE of the forward rules);
  sweep_pairing (the reverse sweep over a straight-line block, reading
  the forward values left behind); carry_pairing (a recurrence: the
  descending sweep over the STORED trajectory is the transpose of the
  T-step tangent run -- the executed algorithm, never an implicit fixed
  point); reduction_commutes_forward / reduction_commutes_reverse (jvp on
  the reduced program carries the pushed tangent at every horizon;
  sweeping the reduced program then pulling back through q at the initial
  state equals pulling back at the final state then sweeping the
  original); compile_sound_dual; ex_affine_reverse_commutes (both modes
  with the ACTUAL compiler output as the reduced side).  A model written
  from a reading of Grad*.fs, + and * only; the link to the F# is by
  inspection.
- BladeShiftedMoments.v (21): NEW -- EXACT RECURRENCE REDUCTION in the
  coordinates a floating-point implementation needs.  Raw power sums
  cancel catastrophically in floats (floats/BladeBinary64Witness.v Part D:
  variance 2 instead of 2/3); shifted sums M_k(c) = sum (x_i - c)^k do not.
  smom_aff (THE UPDATE: move the shift like a particle, c' = a c + b, and
  M_k' = a^k M_k -- a pure rescaling, over any commutative ring, no
  division); raw_from_shifted / shifted_from_raw (the same information as
  the raw sums, both directions, so every refusal and lower bound
  carries over); central_preserved / mean_tracked (started at the mean,
  the shift stays the mean); variance_numerator_shift_free /
  variance_numerator_aff / rho_invariant (N M_2 - M_1^2 = N Q - S^2 for
  every shift and scales by a^2, so rho = M_1^2/(N M_2) is invariant);
  shifted_certificate /
  shifted_reduction_sound (the ORIGINAL moment-fragment program,
  unchanged, with the shift as a GHOST beside it -- ANY starting shift,
  e.g. a rounded mean); shifted_run_is_shifted_sums (what the rounding
  analysis compares against).
- BladeObject.v (40): NEW -- THE ONE MODEL: the DMWF is the quotient
  (docs/plans/plan-one-model-surface-calculus.md, item 1).  The tower's
  four models (index universe, materialized values, oracle programs, free
  terms) are projections of one object: the DMWF with its quotient
  property explicit.  canonical_iff_nondecr (canonical = dense and
  nondecreasing); the transversal theorem -- enum_hits_every_orbit,
  enum_hits_each_orbit_once, isort_fibres_are_orbits, enum_is_quotient
  (enum r l u is the image of the dense box under insertion sort, fibres
  = S_r-orbits), orbit_count (C(u-l+r-1, r) counts orbits); blockwise for
  shapes under the Young action (block_perm, shape_box, scanon_in_shape,
  scanon_block_perm, enumShape_hits_each_orbit_once,
  scanon_fibres_are_orbits, enumShape_is_quotient, shape_box_length vs
  shapeCard_is_orbit_count); arrays on the quotient (qread = the
  canonicalizing read: qread_invariant, qread_fixes_transversal,
  qread_is_storage, veval_one_per_orbit); the object as a program
  (object_prog, object_prog_run = veval, object_prog_trace = the
  transversal, object_work = shapeCard, young_prog_is_object_prog,
  object_is_optimal with uniform_optimality_young_nat).
- BladeSurface.v (68): NEW -- THE SURFACE CALCULUS (plan item 2): the
  structure-first core over a top-level binding environment (identity by
  name).  kernel/kwf (Fun-Intro's metadata premise: comm only when the
  body is invariant under every perm_pair); expr/ty/has_ty (13.2) with
  out_shape = identity groups (rle) and, under comm, a group of g rank-1
  operands as the ONE DMWF record (g, l, u); cvalue/value/step (14.4);
  progress, preservation, step_size, normalizes; den into the object,
  step_den (on the nose), eval_sound, eval_veval; typed_app_is_quotient
  (the typed output is out_shape, every dense cell is recovered by qread,
  one cell per orbit = object_work), via apply_kernel_canon /
  group_quotient / groups_quotient and BladeOptimal's Ksym_Kcls;
  comm_license_needed, covariance_shape (+ covariance_cells_5 = 15),
  aba_unlicensed, swidth_out_shape, method_vs_zip_rank;
  deduced_comm_is_licence (BladeDeduceExact's teq of the swap gives a
  kwf comm kernel: deduction is a licence source), perm_pair_2,
  eval_local.  Scope in-file: rank-0 kernels, rank-1 identity groups,
  nat values, no local let, no folds, no let rec.
- BladeTransport.v (103): functoriality of the quotient through every
  combinator (plan item 3).  A shape is the group data
  (enumShape_is_quotient).  <*>: rle_app / out_shape_app_clean (identity
  groups glued at the seam; concatenation when clean), block_perm_app,
  shapeCard_product_seam (count <= product, = when clean).  zip_transport
  (operands' common group).  pipe_transport.  Pair layer for <&> / <&!>:
  par_group_product (sigma1 x sigma2), fuse_meet, fuse_is_par,
  fuse_object_prog (one traversal of the meet), fusion_evaluations (never
  saves evaluations; 50 vs 40 on mismatched licences), pair_sound.  Orbit
  work of a pipeline: pipeline_attains_orbit_work, stage_is_surface (every
  stage is a typed surface term; group_of reads its shape),
  two_node_translation (the calculus's program is a free-model program
  meeting BladeOrbitWork's bound n + C(n+1,2)).  Scope pins: D1 not built
  (16 vs 10), typed work not optimal (12 vs 9).
- BladeAttain.v (115): NEW -- THE ORBIT BOUND AT PROPER SUBGROUPS (plan
  item 4, partial).  Klab: kernels commutative only in declared blocks
  (fb in Kblock [2;1], not in Ksym 3).  The MEET of kernel blocks and
  binding arrays: meet_lower_bound / meet_storage_bound force shapeCard s,
  meet_attained / meet_prog_is_object_prog attain it (scanon reads);
  uniform_optimality_subgroup closed; block nest (one array) and Young
  nest (margs_id_is_shargs) as instances; meet_ex_forced: 400 at blocks
  [3;2] over (A,A,B,B,B).  Surface: out_shape is the meet
  (surface_comm_optimal, distinct-name groups), surface_den_is_call_site
  ties den to the call site, surface_nocomm_optimal; (A,B,A): n^3 stored,
  n*C(n+1,2) forced and sufficient, strictly smaller for n >= 2.  Signed
  at every r: Kalt (adjacent swaps) = full sign character
  (Kalt_sign_character), alt_vanishes, C(n,r) forced and attained with a
  computing signed read (alt_read_pin, Vandermonde).
- BladeInduction.v (101): NEW -- THE INDUCTIVE SIDE (plan item 5): let rec
  as the structural induction along the leading axis.
  letrec_is_wf_fixpoint, letrec_fixpoint_self + letrec_unique (rec_build
  is the unique solution of the zero-extended recurrence),
  letrec_prefix_stable, letrec_zero_history (unconditional prefix(n - j) =
  the guarded form; integer reads).  Work: letrec_work (N ordered
  questions), letrec_lower_bound / letrec_work_optimal (N forced for every
  R-local class), letrec_work_shape(_lower_bound, _optimal) (N * shapeCard
  s, one per (ordinal, orbit), forced and attained).  Composition: traj
  over mkIx 1 0 N :: s; block_perm_lead (leading ordinal never permuted);
  dense_agrees_with_quotient (orbit-invariant steps: quotient = dense
  recurrence); letrec_commutes_with_quotient.  Those need orb_inv (EVERY
  reader) and rd_dense_ext (every tuple), which the file's own sym_step
  fails (sym_step_not_orb_inv, sym_step_not_rd_dense_ext; audit
  2026-10-15, S03).  Under the weaker orb_inv_sym / rd_dense_ext_sym
  (orbit-invariant readers, dense tuples only):
  dense_prefix_is_orbit_invariant, letrec_commutes_with_quotient_sym, and
  sym_step_commutes_with_quotient (every record, every N, every ordinal).
  while guard: gbuf_spec,
  letrec_guard_total/_prefix_agrees/_frozen/_budget (BL8010),
  letrec_seeded_guard.  rec_arr / letrec_veval: the object an ERec
  denotes.
- BladeLicence.v (96): NEW -- NUMERICS AS A PARAMETER (plan item 6): the
  licence is a declared relation R.  invariant_under_R / Ksym_R / Kcls_R /
  kwf_R, with R = eq giving the tower exactly.  has_ty_R (has_ty with
  kwf_R in the kernel rules), has_ty_R_eq_iff, progress_R /
  preservation_R / eval_sound_R; typed_app_is_quotient_R (R reflexive +
  transitive) from a has_ty_R derivation -- direct application only: an
  arbitrary post-pipe can break R (pipe_breaks_R_old; audit 2026-10-15,
  S01).  has_ty_RC requires pipes to be R-congruent and gets
  typed_is_quotient_RC over the full typed grammar (has_ty_RC_eq_iff,
  has_ty_RC_has_ty_R).  licensed_not_exact (v0 + 3 v1:
  refused by has_ty, typed by has_ty_R Rmod2).  Reduce:
  fold_perm_invariant (exact), fold_perm_invariant_R (reordering,
  congruence), reassoc_licence / tree_reduce_R (any bracketing, with e an
  R-identity).  Rounding at every p >= 2: kfold_opr_not_kwf (arity 3),
  rounded_fold2_exact (arity 2, representable data, exact),
  rounded_licence_coarse / assoc_congruence_collapses (a float licence
  relates 2^p and 2^p + 2).  Only attainment is restated up to R.
- BladeBoundary.v (51): the scope boundary of the orbit bound (plan item
  7).  support_lower_bound (width-w orbit bound; perturbable_is_sperturbable,
  orbit_bound_from_support: w = 1).  free_on / Ksym_free /
  free_class_bound restate orbit_lower_bound for any law class;
  indicator_closed(_free), Ksym_indicator_closed; canonical_task_attained.
  Separable kernels Ksep (g a + g b): Ksep_Ksym, sep_determined,
  separable_nowhere_free / separable_not_free / Ksep_not_indicator_closed;
  sep_prog answers the dense square with n queries
  (structured_kernel_beats_bound) but the opaque-cell store still needs
  C(n+1, 2) (sep_storage_bound).  Query count: worst case exactly n
  (shift_exists, sep_positive_lower_bound, sep_query_complexity); per
  kernel >= n/2, ceil(n/2) at zero (nat artefact).  orbit_bound_boundary
  packages it (converse open); genericity_two_sides pairs it with
  nongeneric_data_beats_bound.  Pins 6 vs 3, 15 vs 5.
- BladeStructuralIdentity.v (18): Oriented-key laws: transpose is an
  involution preserving origin/epoch; bind_alias copies a key, hence its
  read. Same and distinct keys select compact and dense layouts by
  definition, with computed layout and outer-addition witnesses. No theorem
  connects layout selection to symmetric reads; no mutation transition
  increments epoch. Alias substitution is only the key-copy update lemma,
  not the paper's general substitution theorem.
- BladeCompositionalOptimization.v (35): Reindexing and unsigned packing
  laws under assumed rank/enumerate bijections and reconstruction, with no
  link to BladeDMWF's bijections. Same-state componentwise dominance is a
  partial order; pruning and frontier coverage preserve an optimum for
  every cost_le-monotone objective at a fixed depth. These guarantees also
  hold for prune := id: no antichain or size bound, comparison across
  depths, or composite structural-transpose theorem is proved.
- BladeLayoutOptimizationBridge.v (10): Argmin properties over an admissible
  filter of BladeLayout schedules; existing_canon_if_admissible reuses
  canonical_is_cost_minimal. Schedules carry no direction and admissible
  is an opaque Boolean predicate: forward legality requires checker_sound.
  Resource dominance requires resource_factor and resource_monotone;
  no traversal checker or hardware cost model is verified.
- BladeMaterialization.v (21): Denotational finite-buffer readback:
  packed_read_equals_virtual uses locate_bound and keeps structural zeros
  ahead of reconstruction actions. Congruence lifts it through producer
  graphs and an unchanged ordered persistent-store effect/snapshot skeleton,
  preserving final store, trace and result for every retention policy.
  Both readers use the same scalar tree and predecessor environment;
  no operational retention, allocation/evaluation counts, lifetimes or
  physical old-version availability are modelled. Pure nodes never read
  mutable backing and scalars are total; failing/effectful cells and
  source-to-graph lowering remain outside the theorem.

- BladeStructuralCalls.v (22): First-occurrence classes over any number of
  relevant arguments, with opaque positions kept fresh. Alias substitution
  preserves the inferred pair layout and canonical reader. An exact exchange
  law permits comparison to dense reads. Checked arbitrary-rank swap
  composition and commuting involutions preserve structural reads, including
  implicit zeros. A late identity chain can still have a dense call type.
- BladeBorrowExecution.v (18): Simulates deferred reads of current backing
  against finite caches under the live and dirty transfer rules. Includes
  branches, unknown writes, detached snapshots, a slot count, and a reserved
  temporary elimination theorem. Requires complete root/use summaries and
  pure total cells. No lifetime or summary extraction proof.
- BladeBorrowLoop.v (15): Two passes over a fixed summarized body cover
  any finite iteration count with varying branch choices under scope_ok.
  The equal-dirty shortcut is sufficient with stable live membership.
  Includes concrete witnesses for cross-iteration reads and the scope
  obligation. The proof does not establish scoping from the F# IR.

- BladeBorrowScope.v (11): Lexical dominance of binds permits the range
  shortcut when Live grows. The continuation can see outer IDs and its
  own bindings. Covers a fixed body with fresh branch choices.
- BladeBorrowIR.v (19): Finite graph closure, forward and reverse
  mentions, footprints and print forcing for a restricted IR. Connects
  these summaries to finite cell evaluation and use-trace simulation.
- BladeStoredAlias.v (4): Checks a single-binder module's sharing and
  writing closures. Stored reads survive writes under a coverage premise.
- BladeRelativeAction.v (25): Alias guards, neutral chains, relative
  actions, exact exchange and triangle reconstruction. Includes an
  integer Gram instance using BladeLayout, and counterexamples to
  deriving compactness from commutativity or a fixed action alone.
- BladeKernelMirror.v (7): A candidate detector over two-variable integer
  kernels with addition, subtraction and products of affine expressions.
  Its inclusive, strict and dense readers agree with direct evaluation.
  The arithmetic is mathematical Z. This detector runs only in the probe.
- BladeIndexedAction.v (22): Compose arbitrary words of coordinate maps
  with indexed payload operations. Derive relative maps by inversion or
  factorization. Normalize permutations, signs and offsets over Z.
- BladeOrbitEmission.v (17): Generator paths agree on reached payloads.
  Certified routes read back a forward packed stream and preserve strict
  folds. A translated, permuted outer sum uses the rank-two DMWF
  enumeration and the closed-form triangular offset from BladeSafety.
- BladeBorrowEffects.v (10): Close view, splice, extent and call edges.
  A clean call preserves indirect queries under graph coverage.
- BladeNestedBorrow.v (6): Check a supplied invariant at each range entry
  and back edge. Private cache elimination holds for all finite executions
  of the certified nested block.
- BladeWrapMirror.v (9): The sign detector also preserves result bits when
  every addition, subtraction and multiplication wraps modulo 2^32 or 2^64.
- BladeSharedTransform.v (10): The shared F# fold modeled in Rocq agrees
  with the permutation and parity equations. Proves replay, relative
  detection, sign dispatch for exact +, - and *, and wreath obligations.
- BladeStructuralAB.v (12): A preserves canonical pair layout and reads
  under equal oriented keys. B realizes a fixed dense reader through a
  private forward triangle under an exact kernel exchange law. The
  substitution preserves downstream materialization observations.
- BladeFloatMirror.v (20): A deduced pair law over floats without error
  analysis. For a kernel of two cells whose tree is its own exchange up to
  the operand order of + and *, and jointly even or odd, the value a packed
  pair space stores for (i, j) is, up to the sign of a zero, a LEGAL value
  of the dense cell (j, i) under the floating-point contract (every sum
  beside a product evaluated as an addition or as one fused operation, each
  site on its own): exchange, joint_sign, mirrored_cell, symmetric_cell,
  antisymmetric_cell; and a legal value of an odd kernel's diagonal is a
  zero or not a number (diagonal). THE PLAIN CASE, which the compiler uses:
  with no product below a sum there is nothing to fuse, the kernel has one
  value (plain_single), and that value satisfies the laws outright
  (plain_mirrored_cell, plain_antisymmetric_cell, plain_symmetric_cell,
  plain_diagonal). An abstract model: its hypotheses are IEEE 754
  round-to-nearest facts, assumed, not derived from binary64.

- BladeViewAlias.v (6): A certified alias contributes an empty word of
  structural operations. Flattening arbitrary certified chains preserves
  the version, layout and canonical reads. Inserting a certified alias
  preserves every label of the call, even among unknown arguments.
- BladeFloatDecision.v (6): An executable decision on floating-point
  kernel trees. Every accepted strict triangle satisfies the exchange,
  joint parity, diagonal and plainness premises of BladeFloatMirror.
- BladeErasedViews.v (7): Checked identity steps preserve the residual
  word, alias guards, sharing partition and canonical evaluation.
- BladeLiteralDivisor.v (5): Resolving local signed literals agrees with
  substitution and transfers the floating-point mirror premises.
- BladeTypedProvenance.v (7): Incremental checking and source projection
  agree through tuple flattening. Pairwise sharing agrees with the call
  partition for known and unknown operands alike.
- BladeLiteralUses.v (5): A prefix of local signed literals can be resolved
  once. The decision for all reads agrees with full substitution.

### Comparing structural calls and borrow transfers with the compiler

Build the tower and run `dotnet build Blade.fsproj -c Release` from the repo
root. Then run `dotnet fsi --exec proofs/check-structural-borrows.fsx` there,
optionally passing the path to `coqc` as the last argument. The script calls
the Release assembly and CLI and checks the observations in a temporary Rocq
file. It uses private helpers, so changes to their shapes can require a
harness update. See [the plan](../docs/plans/plan-identity-transpose-compute.md)
for the finite test domain and the proof boundary. The generated comparisons
are outside the theorem count.

Run `dotnet fsi --exec proofs/check-view-float.fsx` with the same optional
`coqc` argument for the view and float checks. This projects typed lambdas
from the Release assembly, compares all fields of `Deduce.floatPairLaw`
(including refusals), and checks selected result layouts and generic calls.
It compares four-argument call partitions from `blade plan` with the
identity classes of both direct and tuple-expanded applications. Signed
literal cases exercise repeated reads in the numerator and divisor.
A mismatch prints the source case and fails the run.

## Outside the tower: conditional on Coq's Reals axioms

NOT counted above, NOT in `_CoqProject`, NOT covered by the "no axioms"
claim.

- reals/BladeSmoothRank.v (24): the draft's P6, and P4a and P7 against
  DIFFERENTIABLE summaries, over Coq's standard-library real numbers.
  `Print Assumptions` reports exactly two axioms:
  ClassicalDedekindReals.sig_forall_dec and
  FunctionalExtensionality.functional_extensionality_dep.  diff_at is
  differentiability AT A POINT in two-point form -- weaker than C^1 on a
  neighbourhood, so each theorem is stronger than its C^1 reading.
  diff_at_unique; chain_rule (the epsilon-delta argument for Frechet
  derivatives, no mean value theorem); smooth_rank_bound (P6: if s
  observations equal reconstructions of m < s summary coordinates near x,
  all differentiable at the point, the gradients of the observations at x
  are linearly dependent); Ppow_diff (power sums are differentiable; the
  one import from one-variable calculus is the derivative of t -> t^n).
  Hence moment_summary_needs_r_smooth_coordinates (P4a over R) and
  squaring_needs_min_N_H_smooth_coordinates (P7 over R: no bounded
  differentiable summary serves every horizon as N grows).  The ranks are
  not recomputed: BladeDescartes and BladeRankBound establish them exactly
  over Z and BladeRankDomain.left_kernel_transfer carries them along IZR.
  power_never_closes_R is BladeProuhet's axiom-free P8 theorem read at
  K = R (no analysis; here only because R is axiomatic).  The draft's P8
  at ITS threshold N >= d r is not here: it needs real arrays agreeing on
  p_1 .. p_(dr-1) at extent d r, which is analysis.
- reals/BladeRealCollision.v (30): the draft's P8, negative half, AT ITS
  OWN THRESHOLD N >= d r over the reals.  Three axioms (the two above
  plus ClassicalDedekindReals.sig_not_dec, because the intermediate value
  theorem is used).  The draft moves p_(dr) with p_1 .. p_(dr-1) fixed by
  the inverse function theorem in several variables, which Coq's stdlib
  does not have; ONE-variable calculus is enough.  EN_sign_change
  (prod (1 - Y / rt_i), for any increasing positive roots, changes sign
  between consecutive midpoints); perturbed_roots (bump the coefficient
  of Y^m by a small t: every sign survives, so the IVT returns N real
  roots); ideal_partner (the bumped polynomial IS prod (1 - Y / rho_j),
  by BladeNewton.coefficients_from_values, and Newton's identities read
  off the power sums: EVERY array of distinct positive reals has a
  partner of the same extent agreeing on p_0 .. p_(m-1) and differing on
  p_m, for every m <= N).  Hence closure_refused_R_at_point (P8 as
  section 9 argues it: at ANY such array where a_d is nonzero, no G of
  any kind, N >= d r; the a_j arbitrary functions of the summary),
  power_never_closes_R_at_threshold (x -> x^d, unconditionally) and
  closure_refused_R_at_threshold (a_d nowhere zero).  The draft's
  existence claim -- "a_d not identically zero" (a polynomial) yields
  such an array -- is the next file.
- reals/BladeRealDensity.v (32): the LAST sentence of the draft's P8 --
  "Choose such a point with a_d(q_r(x)) <> 0.  It exists."  Same three
  axioms.  SP / SP_box (a function of an environment that is a polynomial
  in each variable SEPARATELY and nonzero somewhere is nonzero somewhere
  with its first r coordinates in any box -- one coordinate at a time, by
  root counting in one variable, no multivariate normal form); ptab / phi
  / phi_psum (THE NEWTON MAP: the power sums of an array are phi of the
  coefficients of prod (1 - x_i Y), BladeNewton's identities read as a
  recursion); SP_phi, phi_onto (it is separately polynomial and ONTO --
  solving for c_k one index at a time is where division by k enters);
  perturbed_roots_multi / chamber_family (bump the coefficients of
  Y^1 .. Y^r all at once, each by at most eps: the real roots persist, so
  the coefficient vectors of admissible arrays FILL A BOX);
  nonzero_at_admissible_array; and closure_refused_R_polynomial -- P8,
  NEGATIVE HALF, AS THE DRAFT STATES IT: leading coefficient a polynomial
  in the summary, not identically zero; N >= d r; no function G of the
  first r power sums, continuous or not; lower coefficients arbitrary.
- reals/BladeRoundingBound.v (20): the THIRD numerical contract of the
  draft's 11.2, a finite-precision error theorem.  Two axioms.  The
  standard model (every operation exact up to relative error u, no
  underflow or overflow) is a HYPOTHESIS of the section.  fsum_error
  (recursive summation); original_error / reduced_error (the
  particle-wise fold of a x_i + b and the reduced form a S + N b each lie
  within ((1+u)^(N+2) - 1) * sum (|a| |x_i| + |b|) of the exact value --
  the SAME radius against the SAME condition number);
  reduction_rounded_distance; g_le_gamma (the radius is at most
  n u / (1 - n u)).  Rank one only.
- reals/BladeReduceClassification.v (6): BladeReduceCompiler's classifier
  is EXACT over the reals.  Three axioms.  real_compile_sound;
  refused_no_reduction (at the witness parameters there is NO update
  function of the summary, continuous or not, at any extent N >= d r --
  BladeRealDensity's theorem applied to the leading coefficient with its
  parameters frozen); classification_exact (on every well-formed program
  the classifier answers, and is right both ways);
  special_value_program_refused (x' = x + theta x^2 is affine at
  theta = 0 and still refused).
- reals/BladeShiftedRounding.v (16): THE FLOAT CONTRACT for the shifted
  reduction.  Two axioms; the standard model of rounded arithmetic is a
  section HYPOTHESIS.  mex_is_shifted_sum (the exact reduced run is the
  shifted sums of the true array about the propagated shift);
  crun_is_mean; mfl (the float reduced run, M <- fl(fl(a^k) M));
  shifted_moment_float_bound (after |w| steps the float M_k is within
  relative error (1 + e0)(1 + u)^(k |w|) - 1 of the true shifted sum --
  independent of N, of the spread, of any condition number);
  central_moment_float_bound (the same against the TRUE central moment
  when started at the mean); shifted_moment_gamma_bound (radius
  n u / (1 - n u), n = k |w|).  Coefficients from the input.
- reals/BladeShiftedFeedback.v (68): the float contract when the
  coefficient READS the summary -- computed by the float program from its
  own rounded moments.  Four axioms (the reals' three plus
  Classical_Prop.classic, through the stdlib's exp lemmas).  The moments
  are a closed loop because b never enters them (M_k' = a^k M_k).  rcl
  (LOG-RELATIVE error: products add; rcl_pow, rcl_inv, rcl_sqrt,
  rcl_add_pos give the stability constant L of the coefficients people
  write); alpha_stable (the one new hypothesis: moments to log-error l give
  the coefficient to L l + eps); feedback_bound / rad_closed (log-error
  after T steps <= (1 + r L)^T l0 + r (eps + lu) ((1 + r L)^T - 1)/(r L),
  lu = -ln(1 - u); rad_no_feedback: LINEAR in T when L = 0);
  feedback_particles (against the TRUE particle system, coefficient from
  the TRUE moments, b arbitrary); normalizing_coefficient_stable /
  normalized_ensemble_bound (x' = (g / sqrt M_2) x + b: L = 1/2,
  eps = 2 lu).  Coefficients reading the mean (the shift) are not
  covered.  Part F (audit 2026-10-15, RF-1): mcl / mcl_step /
  mixed_seed_input_bound / feedback_bound_read /
  normalized_ensemble_bound_seed (a MIXED relative + absolute seed; only
  the moments the coefficient reads need relative accuracy; the
  [3, -1e16, 1e16] obstruction is pinned by seed_no_relative_radius).
  Part G (RF-2, RF-3): normalized_exact_resets,
  normalized_m2_radius_constant (6 lu, non-compounding),
  normalized_particles_linear (linear in T), normalized_ensemble_bound_dom
  (positive denominator and radicand); piter_length.  The geometric radius
  is a conservative worst-case upper bound, not a lower bound.
- reals/BladeShiftedVariance.v (39): the VARIANCE in a float coefficient.
  The same four axioms.  rcl_diff_dominant (SUBTRACTION WITH A DOMINANT
  MINUEND: 0 <= z <= rho y, rho < 1, operands at log-errors ly, lz give
  y - z to log-error -ln Lo, Lo = (exp(-ly) - exp(lz) rho)/(1 - rho),
  while Lo > 0); variance_rcl (the float variance from moments at
  log-error l); feedback_bound_inv (the feedback theorem for a general,
  non-linear error rule and an invariant of the true run -- rho, by
  BladeShiftedMoments.rho_invariant); renormalized_by_stddev_bound
  (x' = (g / sd) x + b, sd the float standard deviation, against the TRUE
  particle system).  Audit 2026-10-15 additions: variance_rcl_mixed /
  renormalized_by_stddev_mixed (an absolute M_1 error, squared at
  rho = 0; RF-1); rho_certified_upper / stddev_admission_sound /
  renormalized_by_stddev_(mixed_)admitted (a CERTIFIED run-time rho,
  exp(2 l1 + l2) inflation; the raw ratio can underestimate,
  uninflated_rho_fails_true_invariant; RF-4); vex_is_population_variance /
  renormalized_particles_admitted (N = the particle count; RF-5).

## Outside the tower: trusting the kernel's primitive floats

NOT counted above, NOT in `_CoqProject`.  `Print Assumptions` lists the
primitive float type and operations; nothing else.

- floats/BladeFloatMirrorWitness.v (4): on real binary64, why the float
  pair law is read off the tree and not proved by algebra: absorption,
  a real-polynomial law whose diagonal overflows, a divisor that cancels to
  a constant over the reals and not in floats; and the tree law holding.
- floats/BladeBinary64Witness.v (10): IEEE binary64 does not preserve the
  reduction, checked by kernel evaluation.  binary64_original_inexact
  (a = b = 1, x = (2^53, -2^53): exact answer 2, original fold 1, reduced
  form 2) and binary64_reduced_inexact (the other way round);
  binary64_no_ordering_recovers_the_reduced_value (three particles: all
  twelve orderings of the original give 2^53 + 6, all orderings of the
  reduced form 2^53 + 8); binary64_reduced_overflows /
  binary64_reduced_nan (infinity, or NaN, where the original is finite).
  With a = 1 the product is exact, so these do not depend on
  -ffp-contract.  binary64_raw_moments_lose_the_variance: at 1e8, 1e8 + 1,
  1e8 + 2 the raw formula Q / N - (S / N)^2 returns 2 (1 when g++ contracts
  to FMA); the central form returns 2/3 correctly rounded.
  binary64_two_pass_seed_first_moment (on [3, -1e16, 1e16] the two-pass
  seed gives mean 1 and M_1 = 2 where the true M_1 is 0);
  binary64_zero_spread_normalization_nan / binary64_negative_radicand_nan
  (NaN where the totalized reals give 0).
