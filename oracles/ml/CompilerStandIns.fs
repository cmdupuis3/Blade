// MLSpec.fs is ONE source compiled twice: into Blade.exe, where the counting layer reports a
// contradiction through the compiler's failure channel (src/Failure.fs, deep review 2 row K17),
// and into this oracle, which does not carry the compiler's diagnostics. This file is the
// oracle's stand-in for the part of that channel MLSpec.fs calls: the same name and signature,
// a plain exception. (The key printer MLSpec.fs uses in its messages, src/StableKey.fs, has no
// dependency on the compiler and is compiled into the oracle as it is.)
//
// When MLSpec.fs -- or src/StableKey.fs -- starts to call another function of Blade.Failure,
// this project stops building: add the function here, with the signature src/Failure.fs gives it.
module Blade.Failure

/// The oracle's form of an internal failure: the program stops with the component and the message.
let internalError (where_: string) (message: string) : 'a =
    failwith $"internal ({where_}): {message}"
