/// Passes over the text of the LLVM lane's innermost loops, run once every
/// function body is final (after EmitLlvm.resolveFrames and
/// CodeGenSmallStorage.settleLlvm).
///
/// CHECK REPLAY (rule `check-replay v1`, BLADE_CHECK_REPLAY; the C++ lane has its
/// own form, CodeGenLoopNest.replayedLoop). A cell that converts a float to an integer, or indexes with a
/// value nothing bounds, can stop the program (BL8014, BL8006). The test for
/// that leaves the loop, and a loop with such an exit is not vectorized: one
/// `Int64(floor(x))` made the whole map scalar. Nothing in a Blade kernel can
/// observe WHEN the program stops, because the cells before the bad one are
/// written to storage nobody reads afterwards. So the loop is written twice:
/// first a copy that only notes that a cell failed and goes on, then, if one
/// did, the loop as it always was, which reaches the same cell, prints the
/// same message and exits. The first copy has one exit and vectorizes.
///
/// WHOLE SUMS. LLVM unrolls a loop of a small known length completely BEFORE it
/// looks for loops to vectorize. A sum over a row of 45 cells became 45
/// dependent additions, or was vectorized across the rows with gathers. A note
/// on the loop keeps it a loop, and it vectorizes along the row.
///
/// INDEPENDENT CELLS. What a recurrence's plan proved about a front is said to
/// LLVM the same way.
module Blade.LlvmLoops

open System.Collections.Generic
open System.Text.RegularExpressions

let private guardPhase = "loops of the LLVM lane"

let private condRe = Regex(@"^((?:note\d+\.)?loop\.cond\d+):$", RegexOptions.Compiled)
let private exitRe = Regex(@"^  br i1 %\w+, label %((?:note\d+\.)?loop\.body\d+), label %([\w.]+)$", RegexOptions.Compiled)
let private defRe = Regex(@"^  (%[\w.]+) = (.*)$", RegexOptions.Compiled)
let private regRe = Regex(@"%[\w.]+", RegexOptions.Compiled)
let private labelRe = Regex(@"^([\w.]+):$", RegexOptions.Compiled)
let private targetRe = Regex(@"label %([\w.]+)", RegexOptions.Compiled)
let private gepRe = Regex(@"^getelementptr inbounds [^,]+(?:\])?, ptr ([%@][\w.]+), ", RegexOptions.Compiled)
let private loadRe = Regex(@"^load (\w+), ptr ([%@][\w.]+)$", RegexOptions.Compiled)
let private storeRe = Regex(@"^  store (\w+) (\S+), ptr ([%@][\w.]+)$", RegexOptions.Compiled)
let private callRe = Regex(@"\bcall [^@]*@([\w.$\-]+)\(", RegexOptions.Compiled)
let private allocaRe = Regex(@"^alloca (\w+)$", RegexOptions.Compiled)
let private conversions = Set.ofList [ "blade_f2i64"; "blade_f2i32"; "blade_f2n64"; "blade_f2n32" ]
let private branchRe = Regex(@"^  br i1 (\S+), label %([\w.]+), label %([\w.]+)$", RegexOptions.Compiled)
let private pointerArgRe = Regex(@"ptr (%[\w.]+)", RegexOptions.Compiled)
let private convertRe = Regex(@"@(blade_f2(?:i64|i32|n64|n32))\((double \S+), ptr \S+, i64 -?\d+\)", RegexOptions.Compiled)

/// An innermost counted loop: `lines[Head]` is its label `loop.condN`,
/// `lines[End]` the label it leaves to, and the line above that its back edge.
type private Loop = { Head: int; End: int; Label: string; EndLabel: string }

let private innermostLoops (lines: string[]) : Loop list =
    [ for k in 0 .. lines.Length - 1 do
        let m = condRe.Match lines[k]
        if m.Success then
            let exits =
                seq { k + 1 .. min (k + 4) (lines.Length - 1) }
                |> Seq.map (fun j -> exitRe.Match lines[j])
                |> Seq.tryFind _.Success
            match exits with
            | Some x ->
                let stop = x.Groups[2].Value + ":"
                let mutable j = k + 1
                while j < lines.Length && lines[j] <> stop && not (condRe.IsMatch lines[j]) do j <- j + 1
                if j < lines.Length && lines[j] = stop && lines[j - 1] = $"  br label %%{m.Groups[1].Value}" then
                    yield { Head = k; End = j; Label = m.Groups[1].Value; EndLabel = x.Groups[2].Value }
            | None -> () ]

// ---------------------------------------------------------------------------
// Whole sums
// ---------------------------------------------------------------------------

/// The shortest row that is noted. Measured on one CPU (Emerald Rapids, clang
/// 18), rows of 17 to 61 cells: 0.85 to 1.05 of the time with 512-bit vectors,
/// 0.52 to 0.83 with 256. At 11 the note loses (1.39 with 512).
let private keepFrom = 16L

let private boundRe = Regex(@"^  %\w+ = icmp slt i64 %\w+, (\d+)$", RegexOptions.Compiled)

/// The line the emitter writes just above a loop whose iterations do not depend
/// on each other through memory: a recurrence's front, whose cells read only
/// earlier fronts. LLVM cannot see it (all fronts share one ring of storage),
/// and compared the addresses at the start of every front.
let independentMark = "; the cells of this loop are independent"

let private accessRe = Regex(@"^  (?:store \S+ \S+|%[\w.]+ = load \w+), ptr (%[\w.]+)$", RegexOptions.Compiled)

/// Attach what the compiler knows about each innermost loop as LLVM loop
/// metadata, and return the module's metadata lines (none when no loop has a
/// note): a reorderable float sum over a long row stays a loop (`sums`), and
/// the memory of a marked loop carries nothing from one iteration to another.
let noteLoops (sums: bool) (bodies: string list list) : string list list * string list =
    let notes = ResizeArray<string>()
    let fresh (text: string -> string) =
        let id = $"!{notes.Count}"
        notes.Add $"{id} = {text id}"
        id
    let mutable keep = None
    let bodies =
        bodies
        |> List.map (fun body ->
            let lines = Array.ofList body
            let slots =
                lazy (HashSet<string>(lines |> Seq.choose (fun l ->
                        let d = defRe.Match l
                        if d.Success && allocaRe.IsMatch d.Groups[2].Value then Some d.Groups[1].Value else None)))
            for l in innermostLoops lines do
                let bound = boundRe.Match lines[l.Head + 2]
                let short = bound.Success && int64 bound.Groups[1].Value < keepFrom
                let isSum = sums && not short && Seq.exists (fun j -> lines[j].Contains " = fadd reassoc ") (seq { l.Head .. l.End })
                // (above the label: the counter's start, then the branch in)
                let independent = l.Head >= 3 && lines[l.Head - 3].Trim() = independentMark
                let said =
                    [ if isSum then
                        if keep.IsNone then keep <- Some (fresh (fun _ -> "!{!\"llvm.loop.unroll.disable\"}"))
                        yield keep.Value
                      if independent then
                        let group = fresh (fun _ -> "distinct !{}")
                        for j in l.Head .. l.End - 1 do
                            let a = accessRe.Match lines[j]
                            if a.Success && not (slots.Value.Contains a.Groups[1].Value) then
                                lines[j] <- lines[j] + $", !llvm.access.group {group}"
                        yield fresh (fun _ -> $"!{{!\"llvm.loop.parallel_accesses\", {group}}}") ]
                if not (List.isEmpty said) then
                    let id = fresh (fun id -> $"""distinct !{{{String.concat ", " (id :: said)}}}""")
                    lines[l.End - 1] <- lines[l.End - 1] + $", !llvm.loop {id}"
            List.ofArray lines)
    bodies, List.ofSeq notes

// ---------------------------------------------------------------------------
// Check replay
// ---------------------------------------------------------------------------

/// The conversion that notes a value the integer cannot hold in `%flag` and
/// yields 0, the twin of EmitLlvm's `blade_f2...` body. (The value is chosen
/// before the conversion: converting an out-of-range one is undefined.)
let private noteConversion (name: string) : string =
    let ty, op, pred, lo, hi =
        match name with
        | "blade_f2i64" -> "i64", "fptosi", "oge", "0xC3E0000000000000", "0x43E0000000000000"
        | "blade_f2i32" -> "i32", "fptosi", "oge", "0xC1E0000000000000", "0x41E0000000000000"
        | "blade_f2n64" -> "i64", "fptoui", "ogt", "0xBFF0000000000000", "0x43F0000000000000"
        | _ -> "i32", "fptoui", "ogt", "0xBFF0000000000000", "0x41F0000000000000"
    String.concat "\n"
        [ $"define internal {ty} @{name}_note(double %%x, ptr %%flag) alwaysinline nounwind {{"
          "entry:"
          $"  %%lo = fcmp {pred} double %%x, {lo}"
          $"  %%hi = fcmp olt double %%x, {hi}"
          "  %in = and i1 %lo, %hi"
          "  %held = select i1 %in, double %x, double 0.0"
          $"  %%r = {op} double %%held to {ty}"
          "  %bad = xor i1 %in, true"
          "  %b = zext i1 %bad to i64"
          "  %old = load i64, ptr %flag"
          "  %new = or i64 %old, %b"
          "  store i64 %new, ptr %flag"
          $"  ret {ty} %%r"
          "}" ]

/// What the pass did, for the plan: the function's symbol and the outcome.
type Replayed = { Symbol: string; Applied: bool; Reason: string }

let private symbolOf (header: string) =
    let m = Regex.Match(header, @"@([\w.$\-]+)\(")
    if m.Success then m.Groups[1].Value else ""

/// What a call in a rewritten loop may be.
type private Callee =
    /// Computes a value from its arguments and from memory it only reads.
    /// `readsModule`: some of that memory is found through a module variable.
    | Reads of readsModule: bool
    /// The same, but it holds a check: the copy calls its `_note` twin.
    | Checks of readsModule: bool
    | Unfit

/// Classify the module's own functions, following calls. A function on a call
/// cycle is unfit.
let private classifyFunctions (pureCalls: Set<string>) (bodies: string list list) : Dictionary<string, Callee> =
    let raw = Dictionary<string, string list>()
    for b in bodies do raw[symbolOf b.Head] <- b
    let known = Dictionary<string, Callee>()
    let rec classify (name: string) : Callee =
        match known.TryGetValue name with
        | true, k -> k
        | _ ->
            StackGuard.check guardPhase Blade.Ast.noSpan
            known[name] <- Unfit
            let kind =
                match raw.TryGetValue name with
                | true, body when name <> "main" ->
                    let slots = HashSet<string>()
                    for l in body do
                        let d = defRe.Match l
                        if d.Success && allocaRe.IsMatch d.Groups[2].Value then slots.Add d.Groups[1].Value |> ignore
                    // (a frame is only read by a panic, and its place is found by a getelementptr)
                    let frames = HashSet<string>()
                    for l in body do
                        let d = defRe.Match l
                        if d.Success && d.Groups[2].Value.Contains "ptr @blade_frame_stack," then frames.Add d.Groups[1].Value |> ignore
                    let writesElsewhere (l: string) =
                        l.StartsWith "  store "
                        && (let m = storeRe.Match l
                            not m.Success
                            || not (slots.Contains m.Groups[3].Value || frames.Contains m.Groups[3].Value || m.Groups[3].Value = "@blade_frame_depth"))
                    if body.Head.Contains "define internal ptr " || body |> List.exists writesElsewhere then Unfit
                    else
                        let mutable reads = body |> List.exists (fun l -> l.Contains "load ptr, ptr @")
                        let mutable checks = false
                        let mutable fit = true
                        for l in body.Tail do
                            for m in callRe.Matches l do
                                let n = m.Groups[1].Value
                                if n.StartsWith "llvm." || pureCalls.Contains n then ()
                                elif n = "blade_panic_at" || conversions.Contains n then checks <- true
                                else
                                    match classify n with
                                    | Reads r -> reads <- reads || r
                                    | Checks r -> reads <- reads || r; checks <- true
                                    | Unfit -> fit <- false
                        if not fit then Unfit elif checks then Checks reads else Reads reads
                | _ -> Unfit
            known[name] <- kind
            kind
    for name in List.ofSeq raw.Keys do classify name |> ignore
    known

/// Every checked call of a line, turned into the call that notes in `flag`.
let private noteCalls (kinds: Dictionary<string, Callee>) (needs: HashSet<string>) (twins: HashSet<string>) (flag: string) (line: string) : string =
    let c = convertRe.Match line
    if c.Success then
        needs.Add c.Groups[1].Value |> ignore
        convertRe.Replace(line, fun (m: Match) -> $"@{m.Groups[1].Value}_note({m.Groups[2].Value}, ptr {flag})")
    else
        let m = callRe.Match line
        match (if m.Success then kinds.TryGetValue m.Groups[1].Value else (false, Unfit)) with
        | true, Checks _ ->
            let name = m.Groups[1].Value
            twins.Add name |> ignore
            // (a call's arguments hold no parenthesis: they are registers and constants)
            let at = line.IndexOf $"@{name}("
            let close = line.IndexOf(')', at)
            let sep = if line[close - 1] = '(' then "" else ", "
            (line.Substring(0, close) + sep + $"ptr {flag}" + line.Substring close).Replace($"@{name}(", $"@{name}_note(")
        | _ -> line

/// The twin of a function that holds a check: it notes a failure in `%flag`
/// and returns a zero instead of stopping the program.
let private noteTwin (kinds: Dictionary<string, Callee>) (needs: HashSet<string>) (twins: HashSet<string>) (body: string list) : string list =
    let ret = Regex.Match(body.Head, @"^define internal (?:\w+ )*?(\w+) @").Groups[1].Value
    let zero = match ret with "double" | "float" -> "0.0" | "i1" -> "false" | _ -> "0"
    let name = symbolOf body.Head
    // no panic is reached in the twin, so nothing reads the frames it would push
    let frames =
        body |> List.choose (fun l ->
            let d = defRe.Match l
            if d.Success && d.Groups[2].Value.Contains "ptr @blade_frame_stack," then Some d.Groups[1].Value else None)
        |> Set.ofList
    [ for l in body do
        if l.StartsWith "define " then
            let close = l.LastIndexOf ')'
            let sep = if l[close - 1] = '(' then "" else ", "
            yield (l.Substring(0, close) + sep + "ptr %flag" + l.Substring close).Replace($"@{name}(", $"@{name}_note(")
        elif l.Contains "call void @blade_panic_at(" then
            yield "  store i64 1, ptr %flag"
            yield (if ret = "void" then "  ret void" else $"  ret {ret} {zero}")
        elif l = "  unreachable" then ()
        else
            let frame = storeRe.Match l
            if frame.Success && (frame.Groups[3].Value = "@blade_frame_depth" || frames.Contains frame.Groups[3].Value) then ()
            else yield noteCalls kinds needs twins "%flag" l ]

/// Rewrite one body. `pureCalls`: the symbols a loop may call besides LLVM's
/// intrinsics, the conversions and the module's own functions, each a function
/// of its arguments only.
let private replayBody (pureCalls: Set<string>) (kinds: Dictionary<string, Callee>) (needs: HashSet<string>) (twins: HashSet<string>) (report: Replayed -> unit) (body: string list) : string list =
    let lines = Array.ofList body
    let suspect (l: Loop) =
        seq { l.Head .. l.End - 1 }
        |> Seq.exists (fun j ->
            let m = callRe.Match lines[j]
            m.Success
            && (m.Groups[1].Value = "blade_panic_at" || conversions.Contains m.Groups[1].Value
                || (match kinds.TryGetValue m.Groups[1].Value with | true, Checks _ -> true | _ -> false)))
    let loops = innermostLoops lines |> List.filter suspect
    if List.isEmpty loops then body
    else
        let symbol = symbolOf lines[0]
        // One definition per register (the lane emits no phi), and its line.
        let defs = Dictionary<string, struct (int * string)>()
        lines |> Array.iteri (fun j l ->
            let m = defRe.Match l
            if m.Success then defs[m.Groups[1].Value] <- struct (j, m.Groups[2].Value))
        let slotType (p: string) =
            match defs.TryGetValue p with
            | true, struct (_, d) ->
                let m = allocaRe.Match d
                if m.Success then Some m.Groups[1].Value else None
            | _ -> None
        /// The register or global an address is computed from.
        let rootOf (p: string) =
            let mutable r = p
            let mutable go = true
            while go do
                match defs.TryGetValue r with
                | true, struct (_, d) when (gepRe.Match d).Success -> r <- (gepRe.Match d).Groups[1].Value
                | _ -> go <- false
            r
        let definition (p: string) = match defs.TryGetValue p with | true, struct (_, d) -> d | _ -> ""
        let isFramePlace (p: string) = let r = rootOf p in r = "@blade_frame_depth" || r = "@blade_frame_stack"
        let entry = ResizeArray<string>()
        let replacement = Dictionary<int, string list>()     // by Head: the text for Head .. End - 1
        let mutable count = 0
        for l in loops do
            let region = lines[l.Head .. l.End - 1]
            let inRegion (p: string) = match defs.TryGetValue p with | true, struct (j, _) -> j >= l.Head && j < l.End | _ -> false
            let stores =
                [ for t in region do
                    let m = storeRe.Match t
                    if m.Success then yield (m.Groups[1].Value, m.Groups[3].Value) ]
            let heapStores = stores |> List.map snd |> List.filter (fun p -> (slotType p).IsNone && not (isFramePlace p)) |> List.map rootOf |> List.distinct
            let heapLoads =
                [ for t in region do
                    let d = defRe.Match t
                    if d.Success then
                        let m = loadRe.Match d.Groups[2].Value
                        if m.Success then
                            let p = m.Groups[2].Value
                            if (slotType p).IsNone && not (isFramePlace p) then yield rootOf p
                    // what a call is handed, it may read
                    if callRe.IsMatch t && not (t.Contains "@blade_panic_at(") then
                        for m in pointerArgRe.Matches t do yield rootOf m.Groups[1].Value ]
                |> List.distinct
            let calls = [ for t in region do for m in callRe.Matches t -> m.Groups[1].Value ]
            let readsModule =
                calls |> List.exists (fun n ->
                    match kinds.TryGetValue n with
                    | true, (Reads true | Checks true) -> true
                    | _ -> false)
            let published (p: string) =
                lines |> Array.exists (fun t ->
                    let m = storeRe.Match t
                    m.Success && m.Groups[1].Value = "ptr" && m.Groups[3].Value[0] = '@' && rootOf m.Groups[2].Value = p)
            /// Could the pool a load reads be the fresh pool `p` the loop writes?
            let mayRead (p: string) (q: string) =
                let d = definition q
                q = p
                || (let m = loadRe.Match d
                    m.Success
                    && lines |> Array.exists (fun t ->
                        let s = storeRe.Match t
                        s.Success && s.Groups[1].Value = "ptr" && s.Groups[3].Value = m.Groups[2].Value && rootOf s.Groups[2].Value = p))
                || (d.Contains "call " && Regex.IsMatch(d, Regex.Escape p + @"\b"))
            let refusal =
                let other =
                    calls |> List.tryFind (fun n ->
                        not (n.StartsWith "llvm." || pureCalls.Contains n || n = "blade_panic_at" || conversions.Contains n
                             || (match kinds.TryGetValue n with | true, (Reads _ | Checks _) -> true | _ -> false)))
                let panics = region |> Array.indexed |> Array.filter (fun (_, t) -> t.Contains "call void @blade_panic_at(") |> Array.map fst
                let latch = region.Length - 4
                match other with
                | Some n -> Some $"the loop calls {n}"
                | None ->
                if panics |> Array.exists (fun j -> j + 1 >= region.Length || region[j + 1] <> "  unreachable") then Some "a failing branch of another shape"
                elif panics |> Array.exists (fun j ->
                        // the failing block holds the panic alone, and is entered by a two-way branch
                        not (labelRe.IsMatch region[j - 1])
                        || (let label = (labelRe.Match region[j - 1]).Groups[1].Value
                            region |> Array.exists (fun t -> t = $"  br label %%{label}"))) then Some "a failing branch of another shape"
                elif latch < 1 || not (Regex.IsMatch(region[latch], @"^  %\w+ = load i64, ptr %\w+$") && region[latch + 2].StartsWith "  store i64 ") then Some "a loop step of another shape"
                elif region |> Array.exists (fun t -> t.StartsWith "  store " && not (storeRe.IsMatch t)) then Some "a store of another shape"
                elif region |> Array.exists (fun t -> Regex.IsMatch(t, @"= load ") && not (loadRe.IsMatch (defRe.Match t).Groups[2].Value)) then Some "a load of another shape"
                elif heapStores |> List.exists (fun p -> not ((definition p).Contains "@blade_alloc_cells(") || inRegion p) then Some "the loop writes storage that is not its own"
                elif heapStores |> List.exists (fun p -> (readsModule && published p) || heapLoads |> List.exists (mayRead p)) then Some "the loop reads the storage it writes"
                elif lines |> Array.indexed |> Array.exists (fun (j, t) ->
                        (j < l.Head || j >= l.End) && (regRe.Matches t |> Seq.exists (fun m -> inRegion m.Value))) then Some "a value of the loop is used after it"
                else None
            match refusal with
            | Some why -> report { Symbol = symbol; Applied = false; Reason = why }
            | None ->
                count <- count + 1
                let pre = $"note{count}."
                let flag = $"%%{pre}flag"
                entry.Add $"  {flag} = alloca i64"
                let slots = stores |> List.choose (fun (ty, p) -> slotType p |> Option.map (fun _ -> (ty, p))) |> List.distinct
                let labels = HashSet<string>(region |> Seq.choose (fun t -> let m = labelRe.Match t in if m.Success then Some m.Groups[1].Value else None))
                let rename (t: string) =
                    let m = labelRe.Match t
                    if m.Success then pre + t
                    else
                        let t = targetRe.Replace(t, fun (m: Match) -> if labels.Contains m.Groups[1].Value then $"label %%{pre}{m.Groups[1].Value}" else m.Value)
                        regRe.Replace(t, fun (m: Match) -> if inRegion m.Value then "%" + pre + m.Value.Substring 1 else m.Value)
                // The blocks that stop the program. The copy counts the failure
                // where it is decided, as a plain `or`: a flag set inside the
                // failing block makes LLVM split the loop on it.
                let failing = HashSet<string>()
                region |> Array.iteri (fun j t ->
                    if t.Contains "call void @blade_panic_at(" then
                        let mutable k = j - 1
                        while not (labelRe.IsMatch region[k]) do k <- k - 1
                        failing.Add (labelRe.Match region[k]).Groups[1].Value |> ignore)
                let noted =
                    [ for j in 0 .. region.Length - 1 do
                        let t = region[j]
                        let b = branchRe.Match t
                        if b.Success && (failing.Contains b.Groups[2].Value || failing.Contains b.Groups[3].Value) then
                            let c = rename b.Groups[1].Value
                            let at = $"%%{pre}f{j}"
                            yield (if failing.Contains b.Groups[3].Value then $"  {at}.b = xor i1 {c}, true" else $"  {at}.b = or i1 {c}, false")
                            yield $"  {at}.z = zext i1 {at}.b to i64"
                            yield $"  {at}.o = load i64, ptr {flag}"
                            yield $"  {at}.n = or i64 {at}.o, {at}.z"
                            yield $"  store i64 {at}.n, ptr {flag}"
                        if j = region.Length - 4 then
                            yield $"  br label %%{pre}step"
                            yield $"{pre}step:"
                        if t.Contains "call void @blade_panic_at(" then yield $"  br label %%{pre}step"
                        elif t = "  unreachable" then ()
                        else
                            let s = storeRe.Match t
                            // No panic can be reached here, so no frame is read.
                            if s.Success && isFramePlace s.Groups[3].Value then ()
                            else
                                let t = noteCalls kinds needs twins flag t
                                yield (rename t).Replace($"label %%{l.EndLabel}", $"label %%{pre}done") ]
                replacement[l.Head] <-
                    [ yield $"  store i64 0, ptr {flag}"
                      for (k, (ty, p)) in List.indexed slots do yield $"  %%{pre}keep{k} = load {ty}, ptr {p}"
                      yield $"  br label %%{pre}{l.Label}"
                      yield! noted
                      yield $"{pre}done:"
                      yield $"  %%{pre}seen = load i64, ptr {flag}"
                      yield $"  %%{pre}clean = icmp eq i64 %%{pre}seen, 0"
                      yield $"  br i1 %%{pre}clean, label %%{l.EndLabel}, label %%{pre}replay"
                      // the loop itself, from the state it started in: it stops
                      // the program at the first cell the copy noted
                      yield $"{pre}replay:"
                      for (k, (ty, p)) in List.indexed slots do yield $"  store {ty} %%{pre}keep{k}, ptr {p}"
                      yield $"  br label %%{l.Label}"
                      yield! region ]
                report { Symbol = symbol; Applied = true; Reason = "" }
        if count = 0 then body
        else
            let ends = loops |> List.map (fun l -> l.Head, l.End) |> dict
            [ let mutable j = 0
              while j < lines.Length do
                  match replacement.TryGetValue j with
                  | true, text ->
                      yield! text
                      j <- ends[j]
                  | _ ->
                      // the branch into a rewritten loop is part of its text
                      if not (j + 1 < lines.Length && replacement.ContainsKey (j + 1) && lines[j] = "  br label %" + lines[j + 1].TrimEnd ':') then
                          yield lines[j]
                      if lines[j] = "entry:" then yield! entry
                      j <- j + 1 ]

/// Apply check replay to every body. Returns the bodies (the twins of the
/// functions that hold a check among them), the definitions they now need, and
/// what happened to each loop that held a check.
let replayFaults (pureCalls: Set<string>) (bodies: string list list) : string list list * string list * Replayed list =
    let needs = HashSet<string>()
    let twins = HashSet<string>()
    let log = ResizeArray<Replayed>()
    let kinds = classifyFunctions pureCalls bodies
    let rewritten = bodies |> List.map (replayBody pureCalls kinds needs twins log.Add)
    // a twin may call further twins
    let made = Dictionary<string, string list>()
    let mutable pending = List.ofSeq twins
    while not (List.isEmpty pending) do
        for name in pending do
            made[name] <- noteTwin kinds needs twins (bodies |> List.find (fun b -> symbolOf b.Head = name))
        pending <- twins |> Seq.filter (fun n -> not (made.ContainsKey n)) |> List.ofSeq
    // main stays first, as the caller expects
    rewritten @ [ for name in Seq.sort made.Keys -> made[name] ],
    (needs |> Seq.sort |> Seq.map noteConversion |> List.ofSeq),
    List.ofSeq log
