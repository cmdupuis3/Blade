// The links from the compiler to the theorems behind what it does
// (docs/proofs.md "The Lean layer"; docs/reference/compiler-guide.md "Citing a
// theorem").
//
// A source comment does not name a proof file. It cites an entry of this table:
// `proof link <id>`. `blade test proof-links` checks that every citation names an
// entry, that every entry is cited in the files it names, that the theorems exist,
// and that `proofs/lean/compiler-links.tsv` is this table, row for row. The Lean
// audit (`proofs/lean/scripts/Audit.lean`) reads that file and checks the names
// against the built library.
//
// A THEOREM CARRIES A LEAN NAME ONLY WHILE LEAN HAS CHECKED IT: its ledger row is
// `ported`, `subsumed` or `mathlib` under that name. Until then the link is to the
// Rocq result, and says so. The test fails either way round: a Lean name the
// ledger does not carry, or a row that was ported while the link still says Rocq.
//
// Every theorem is about a MODEL of the compiler's code. No entry says that the F#
// was verified. `blade test proof-bridge` compares the two on finite inputs, and
// names the link each comparison stands behind.
module Blade.ProofLinks

/// One counted result of the proof tower.
type Theorem =
    { /// The Rocq file, as its `_CoqProject` names it (`reals/BladeX.v` for the reals).
      RocqFile: string
      RocqName: string
      /// The Lean name, fully qualified, once Lean has checked it; "" until then.
      Lean: string }

/// One link: where the compiler relies on it, and what the theorems say there.
type Link =
    { Id: string
      /// (repo-relative file, function or type) of every place that cites the link.
      Seams: (string * string) list
      Licenses: string
      Theorems: Theorem list }

let private lean (file: string) (rocqName: string) (leanName: string) : Theorem =
    { RocqFile = file; RocqName = rocqName; Lean = leanName }

let private rocq (file: string) (rocqName: string) : Theorem =
    { RocqFile = file; RocqName = rocqName; Lean = "" }

let all : Link list =
    [ { Id = "float-pair-law"
        Seams = [ ("src/Deduce.fs", "floatPairLaw") ]
        Licenses =
          "When the judgment accepts a float kernel (its two orders agree, it is jointly sign-odd, zero on the diagonal, and no product stands below a sum), the model's stored cell is the mirrored dense cell negated, up to the sign of a zero, and its diagonal is a zero or not a number."
        Theorems =
          [ lean "BladeFloatMirror.v" "plain_antisymmetric_cell" "Blade.FloatMirror.plain_antisymmetric_cell"
            lean "BladeFloatMirror.v" "plain_diagonal" "Blade.FloatMirror.plain_diagonal"
            lean "BladeFloatDecision.v" "strict_sound" "Blade.FloatDecision.strict_sound" ] }
      { Id = "literal-prefix"
        Seams = [ ("src/Deduce.fs", "floatLawBody") ]
        Licenses =
          "Resolving a prefix of signed literal bindings once decides a float kernel as substituting them does."
        Theorems =
          [ lean "BladeLiteralUses.v" "prefix_substitution" "Blade.LiteralUses.prefix_substitution"
            lean "BladeLiteralUses.v" "all_decisions" "Blade.LiteralUses.all_decisions"
            lean "BladeLiteralDivisor.v" "sum_decision" "Blade.LiteralDivisor.sum_decision" ] }
      { Id = "relative-action"
        Seams =
          [ ("src/TypeCheckInferApply.fs", "relativePairLaw")
            ("src/StructuralTransform.fs", "relative") ]
        Licenses =
          "Two views of one stable array that differ by a payload action may share one packed pair space when the kernel has an exchange law under that action; a strict triangle also needs the diagonal proved the stored zero."
        Theorems =
          [ lean "BladeRelativeAction.v" "relative_sound" "Blade.RelativeAction.relative_sound"
            lean "BladeRelativeAction.v" "derive_exchange" "Blade.RelativeAction.derive_exchange"
            lean "BladeRelativeAction.v" "triangle_read" "Blade.RelativeAction.triangle_read"
            lean "BladeRelativeAction.v" "strict_triangle" "Blade.RelativeAction.strict_triangle"
            lean "BladeKernelMirror.v" "detect_sound" "Blade.KernelMirror.detect_sound" ] }
      { Id = "private-mirror"
        Seams =
          [ ("src/OptimizePrivateMirror.fs", "selectModule")
            ("src/TypeCheckInferApply.fs", "mirrorTraversal") ]
        Licenses =
          "Under a declared dense layout the kernel may be evaluated on the packed triangle only, written forward in packed order, and the dense value rebuilt by the exchange law: every read of the rebuilt value is the dense read, for any consumer."
        Theorems =
          [ lean "BladeStructuralAB.v" "b_forward" "Blade.StructuralAB.b_forward"
            lean "BladeStructuralAB.v" "b_exact" "Blade.StructuralAB.b_exact"
            lean "BladeStructuralAB.v" "b_context" "Blade.StructuralAB.b_context" ] }
      { Id = "structural-identity"
        Seams = [ ("src/TypeCheckSupport.fs", "structuralChainIdentity") ]
        Licenses =
          "Operands are shared by the key of their view (root, version, axis permutation, payload action), not by their spelling: equal keys read equal cells, and a neutral chain is its root."
        Theorems =
          [ lean "BladeStructuralAB.v" "sharing_exact" "Blade.StructuralAB.sharing_exact"
            lean "BladeStructuralAB.v" "neutral_key" "Blade.StructuralAB.neutral_key"
            lean "BladeStructuralAB.v" "substituteA" "Blade.StructuralAB.substituteA" ] }
      { Id = "view-alias"
        Seams = [ ("src/TypeCheckSupport.fs", "recordStructuralViewMember") ]
        Licenses =
          "A named view that nothing writes adds no operations: a chain over the name has the key of the chain it abbreviates, and a checked identity step in the name's value adds none either."
        Theorems =
          [ lean "BladeViewAlias.v" "resolve_key" "Blade.ViewAlias.resolve_key"
            lean "BladeViewAlias.v" "alias_partition" "Blade.ViewAlias.alias_partition"
            lean "BladeErasedViews.v" "erased_partition" "Blade.ErasedViews.erased_partition" ] }
      { Id = "name-identity"
        Seams = [ ("src/TypeCheckSupport.fs", "nameOperandIdentity") ]
        Licenses =
          "A name takes its alias root's identity only under the guards of the model (same binder, same module, not in a body, not dotted), and then both names read one value."
        Theorems =
          [ lean "BladeRelativeAction.v" "chosen_guard" "Blade.RelativeAction.chosen_guard"
            lean "BladeRelativeAction.v" "alias_read_sound" "Blade.RelativeAction.alias_read_sound" ] }
      { Id = "sharing-partition"
        Seams = [ ("src/TypeCheckSupport.fs", "sharingInstanceHead") ]
        Licenses =
          "Two operand positions get one class exactly when their identities are equal, and an operand without a known identity is a class of its own; a call and the loop it reaches agree on the classes."
        Theorems =
          [ lean "BladeStructuralCalls.v" "classes_exact" "Blade.StructuralCalls.classes_exact"
            lean "BladeStructuralCalls.v" "opaque_unique" "Blade.StructuralCalls.opaque_unique"
            lean "BladeTypedProvenance.v" "call_loop_agreement" "Blade.TypedProvenance.call_loop_agreement" ] }
      { Id = "structural-key"
        Seams =
          [ ("src/Types.fs", "ArrayIdentity")
            ("src/StructuralTransform.fs", "summarize") ]
        Licenses =
          "The summary of a chain of transposes, negations and conjugations is its axis permutation and the two parities, and two chains with equal summaries over one root read equal cells."
        Theorems =
          [ lean "BladeSharedTransform.v" "summarize_correct" "Blade.SharedTransform.summarize_correct"
            lean "BladeStructuralAB.v" "key_read" "Blade.StructuralAB.key_read" ] }
      { Id = "transpose-normal-form"
        Seams =
          [ ("src/StructuralTransform.fs", "normal")
            ("src/TransposeReplay.fs", "check")
            ("src/OptimizeTranspose.fs", "normalizeTransposesModule") ]
        Licenses =
          "Equal summaries preserve structural reads under commuting involutions. Replaying a shorter nonempty dense swap chain at the same base does not authorize removing the last copy."
        Theorems =
          [ lean "BladeStructuralCalls.v" "checked_normalization" "Blade.StructuralCalls.checked_normalization"
            lean "BladeSharedTransform.v" "replay_sound" "Blade.SharedTransform.replay_sound" ] }
      { Id = "sign-routes"
        Seams = [ ("src/StructuralTransform.fs", "signRoute") ]
        Licenses =
          "For addition, subtraction and multiplication over mathematical integers the route preserves the sign and required diagonal zeros, assuming the inputs have their declared zeros. Division has decision tests only."
        Theorems =
          [ lean "BladeSharedTransform.v" "dispatch_mirror" "Blade.SharedTransform.dispatch_mirror"
            lean "BladeSharedTransform.v" "dispatch_zero" "Blade.SharedTransform.dispatch_zero" ] }
      { Id = "storage-mirrors"
        Seams = [ ("src/StructuralTransform.fs", "mirrorOf") ]
        Licenses =
          "The action that reads the mirrored half of each packed class undoes itself, and a wreath class negates exactly when one of its levels does."
        Theorems =
          [ lean "BladeSharedTransform.v" "exchange_twice" "Blade.SharedTransform.exchange_twice"
            lean "BladeSharedTransform.v" "wreath_needs_sign" "Blade.SharedTransform.wreath_needs_sign" ] }
      { Id = "wrapping-triangle"
        Seams = [ ("src/TypeCheckInferApply.fs", "relativePairLaw") ]
        Licenses =
          "In 32-bit and 64-bit wrapping arithmetic the triangle the detector chooses for an integer kernel reads as the dense result, at every value, the minimum integer included."
        Theorems =
          [ lean "BladeWrapMirror.v" "wrapping_int32" "Blade.WrapMirror.wrapping_int32"
            lean "BladeWrapMirror.v" "wrapping_int64" "Blade.WrapMirror.wrapping_int64" ] }
      { Id = "deferred-borrow"
        Seams = [ ("src/Lowering.fs", "judgeBorrowsTables") ]
        Licenses =
          "A program the borrow walk accepts has the same stores, saved buffers and outputs whether an uncomputed value is kept from its binding or evaluated again at each use, also through a loop body walked twice."
        Theorems =
          [ lean "BladeBorrowExecution.v" "borrow_elimination" "Blade.BorrowExecution.borrow_elimination"
            lean "BladeBorrowIR.v" "projected_elimination" "Blade.BorrowIR.projected_elimination"
            lean "BladeBorrowScope.v" "scoped_range_elimination" "Blade.BorrowScope.scoped_range_elimination"
            lean "BladeBorrowScope.v" "decision_exact" "Blade.BorrowScope.decision_exact" ] }
      { Id = "stored-alias"
        Seams = [ ("src/TypeCheck.fs", "storedAliasWriteProof") ]
        Licenses =
          "When the proof accepts a stored alias class, no writing declaration names a member, and every write leaves the class's cells as they were."
        Theorems =
          [ lean "BladeStoredAlias.v" "alias_criterion" "Blade.StoredAlias.alias_criterion"
            lean "BladeStoredAlias.v" "stored_read_preserved" "Blade.StoredAlias.stored_read_preserved" ] }
      { Id = "aba-orbit-count"
        Seams =
          [ ("src/TypeCheckInferApply.fs", "buildApplySymmetry")
            ("src/IRLoopStructure.fs", "rawAxisGroups") ]
        Licenses =
          "For operands (A, B, A) under a kernel symmetric in three positions, any correct program evaluates at least n*C(n+1, 2) cells: the by-name quotient is optimal, and the dense result the compiler stores is correct and not optimal."
        Theorems =
          [ lean "BladeAttain.v" "aba_orbit_count_forced" "Blade.Attain.aba_orbit_count_forced" ] }
      { Id = "wreath-repeat"
        Seams = [ ("src/IRLoopStructure.fs", "deduceWreathTie") ]
        Licenses =
          "A repeated argument alone gives the (r!)^k factor: a kernel that does not commute loses the swap of the blocks."
        Theorems =
          [ lean "BladeWreath.v" "noncomm_r3_loses_the_swap" "Blade.Wreath.noncomm_r3_loses_the_swap" ] }
      { Id = "tangent-joint-swap"
        Seams = [ ("src/GradSweeps.fs", "tangentOfMap") ]
        Licenses =
          "The tangent of a structurally symmetric primal is invariant under the joint pair swap, so the tangent loop may run over canonical cells only."
        Theorems =
          [ lean "BladeJacobian.v" "tangent_joint_swap" "Blade.Jacobian.tangent_joint_swap" ] }
      { Id = "cost-model"
        Seams = [ ("src/CostModel.fs", "cacheBudgetBytes") ]
        Licenses =
          "The cost record and its order mirror the model's `cost`, `compose` and `cost_le` field for field; a frontier pruned by dominance keeps an optimum of any objective monotone in that order, within the enumerated family."
        Theorems =
          [ lean "BladeCompositionalOptimization.v" "compose_monotone" "Blade.CompositionalOptimization.compose_monotone"
            lean "BladeCompositionalOptimization.v" "optimal_frontier_is_globally_optimal" "Blade.CompositionalOptimization.optimal_frontier_is_globally_optimal" ] }
      { Id = "compound-arrow-heads"
        Seams =
          [ ("src/StructIdxSpec.fs", "routeHeads")
            ("src/OptimizeEquiJoin.fs", "planEquiJoin") ]
        Licenses =
          "Extending only prefixes that have a completion reaches exactly the cells the predicate keeps, and in lexicographic order."
        Theorems =
          [ lean "BladeCompound.v" "compoundk_sound" "Blade.Compound.compoundk_sound"
            lean "BladeCompound.v" "compoundk_complete" "Blade.Compound.compoundk_complete"
            lean "BladeLex.v" "enumA_lex_sorted" "Blade.Lex.enumA_lex_sorted" ] }
      { Id = "sym-copy-splitting"
        Seams = [ ("src/ml/compiler/MLSpec.fs", "polyCopies") ]
        Licenses =
          "Splitting a symmetric power into sectors by copies loses no cell: the sector sizes sum to the size of the whole power."
        Theorems =
          [ lean "BladeSymPower.v" "sym_copy_splitting" "Blade.SymPower.sym_copy_splitting" ] }
      { Id = "word-closure"
        Seams =
          [ ("src/ml/compiler/MLPolyExtract.fs", "discharge")
            ("src/ml/compiler/MLEquiv.fs", "pointActions") ]
        Licenses =
          "Checking the generators of a finite group would suffice; the compiler checks every element."
        Theorems =
          [ lean "BladeWordClosure.v" "word_closure" "Blade.WordClosure.word_closure"
            lean "BladeWordClosure.v" "generators_suffice_on_word_set" "Blade.WordClosure.generators_suffice_on_word_set" ] }
      { Id = "deduce-exact"
        Seams = [ ("src/Deduce.fs", "parityOf") ]
        Licenses =
          "The parity rule shipped before was incomplete on a mirrored pair; the repaired rule finds every invariance under a transposition that its fragment has."
        Theorems =
          [ lean "BladeDeduceExact.v" "shipped_rule_incomplete" "Blade.DeduceExact.shipped_rule_incomplete"
            lean "BladeDeduceExact.v" "parfix_exact" "Blade.DeduceExact.parfix_exact" ] }
      { Id = "mixed-radix-placement"
        Seams = [ ("src/Types.fs", "PositionGroup") ]
        Licenses =
          "A product of full symmetric groups has a closed-form placement: the mixed-radix rank is a bijection onto as many cells as the product of the binomials."
        Theorems =
          [ lean "BladeMixedRadix.v" "mixed_radix_bijection" "Blade.MixedRadix.mixed_radix_bijection"
            lean "BladeMixedRadix.v" "shapeCard_binom" "Blade.MixedRadix.shapeCard_binom" ] }
      { Id = "shifted-moments"
        Seams = [ ("src/ppl/compiler/PplElaborate.fs", "poolRowName") ]
        Licenses =
          "The variance numerator does not depend on the shift, and shifted sums carry a relative error that does not mention the mean, for any shift, a rounded mean included."
        Theorems =
          [ lean "BladeShiftedMoments.v" "variance_numerator_shift_free" "Blade.ShiftedMoments.variance_numerator_shift_free"
            lean "reals/BladeShiftedRounding.v" "shifted_moment_float_bound" "Blade.Reals.ShiftedRounding.shifted_moment_float_bound" ] } ]

let find (id: string) : Link option =
    all |> List.tryFind (fun l -> l.Id = id)

/// What `blade plan` prints beside a decision a link stands behind: the link, its
/// theorems, and who checked them.
let evidence (id: string) : string =
    match find id with
    | None -> Blade.Failure.unreachable "proof links" $"`{id}` is not in the table"
    | Some l ->
        let names (ts: Theorem list) = ts |> List.map _.RocqName |> String.concat ", "
        let inLean, inRocq = l.Theorems |> List.partition (fun t -> t.Lean <> "")
        let parts =
            [ if not inLean.IsEmpty then yield $"in Lean ({names inLean})"
              if not inRocq.IsEmpty then yield $"in Rocq ({names inRocq})" ]
        $"""proof link {id}: a model of this rule is proved {String.concat " and " parts}"""

let tsvHeader : string =
    "id\tseam_file\tseam_function\trocq_file\trocq_name\tlean_name\tlicenses"

/// `proofs/lean/compiler-links.tsv`: one row per (seam, theorem).
let renderTsv () : string =
    let rows =
        [ for l in all do
            for (file, fn) in l.Seams do
                for t in l.Theorems do
                    yield String.concat "\t" [ l.Id; file; fn; t.RocqFile; t.RocqName; t.Lean; l.Licenses ] ]
    String.concat "\n" (tsvHeader :: rows) + "\n"
