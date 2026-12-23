// MLSpec.fs is ONE source compiled twice: into Blade.exe, where the counting layer reports a
// contradiction through the compiler's failure channel (src/Failure.fs, deep review 2 row K17),
// and into this oracle, which does not carry the compiler's diagnostics. This file is the
// oracle's stand-in for the part of that channel MLSpec.fs and src/StableKey.fs (the key printer
// MLSpec.fs uses in its messages, compiled into the oracle as it is) call: the same names and
// signatures, plain .NET behaviour.
//
// THE RULE: src/StableKey.fs and src/ml/compiler/MLSpec.fs may name `Blade.Failure.internalError`
// and `Blade.Failure.checkStack`, and nothing else of the compiler. When either starts to call
// another function of Blade.Failure, this project stops building: add the function here, with the
// signature src/Failure.fs gives it (and say so in the K-round report).
module Blade.Failure

/// The oracle's form of an internal failure: the program stops with the component and the message.
let internalError (where_: string) (message: string) : 'a =
    failwith $"internal ({where_}): {message}"

/// The oracle's form of the stack guard's check (the compiler's is StackGuard.check, BL7006): the
/// runtime's own question, raising InsufficientExecutionStackException when the margin is gone.
let checkStack (_phase: string) : unit =
    System.Runtime.CompilerServices.RuntimeHelpers.EnsureSufficientExecutionStack()
