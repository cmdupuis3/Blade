// The optimizer records proof inputs per occurrence. The compiler constructs a
// fresh, topologically ordered proof batch for each invocation, independently
// of the diagnostic decision collector.
module Blade.ProofObligations

open Blade.Types

type Mode = Off | On | RequireBackend

type Row =
    { Key: IRId
      Refs: IRId list
      Calls: IRId list
      Carries: bool
      Callable: bool
      Direct: bool }

/// Never merge closures across optimizer stages, even for equal-looking IR.
[<ReferenceEquality>]
type Graph =
    { Rows: Row list
      Assigned: IRId list
      Foreign: IRId list
      Aliases: (IRId * IRId) list }

type Stability = { Graph: Graph; Seeds: IRId list }

type Binding = { Scope: string; Source: IRId; Destination: IRId }
type Copy = { Binding: Binding; Chain: TransposeReplay.Witness }
type Splice =
    { Copy: Copy
      Inner: TransposeReplay.Side
      Outer: TransposeReplay.Side
      Storage: Stability }

type Axis = { Key: IRId; Size: int64 }
type Domain = Axis * Axis
type Access = { Root: IRId; Swapped: bool }
type Walk = { BaseId: IRId; Base: Domain; Loops: Domain; Read: Access }
type Point =
    { Output: Domain
      Loops: Domain
      Inputs: (Domain * Access) list
      Reads: Access list }

type Operator = Other | AddI64 | AddF64 | MulF64
type FoldRule = Strict | WrapAdd | LicensedFloat
type Fold =
    { Walk: Walk
      Rule: FoldRule
      Op: Operator
      Stored: bool
      Writes: bool
      ForeignRead: bool
      Repro: bool
      Total: bool
      Mapped: bool
      MapTotal: bool }

type Guarantee = Exact | Licensed

/// A stable read, a materialization, or both when a named splice
/// also binds a fresh result. A plain read has no destination at all.
type StructuralUse =
    { Key: StructuralReplay.Certificate
      Path: StructuralReplay.Path
      Tail: StructuralTransform.TnfOp list
      Storage: Stability option
      Destination: Binding option }

type Obligation =
    | TypedIdentity of StructuralReplay.Proposal * Stability
    | StructuralUse of StructuralUse
    | Pointwise of Point * Stability
    | FoldAbsorption of Fold
    | TransposeNormalization of TransposeReplay.Witness
    | BindingCopy of Copy
    | NamedSplice of Splice
    | ReadOnlyAlias of Binding * Stability

type Evidence =
    | Supported of Obligation
    | Unsupported of reason: string
    | Rejected of reason: string

type Site = { Subject: string; Evidence: Evidence }

let obligations (sites: Site list) =
    sites |> List.choose (fun s ->
        match s.Evidence with
        | Supported o -> Some (s.Subject, o)
        | Unsupported _ | Rejected _ -> None)

let transposes sites =
    obligations sites |> List.choose (function
        | _, TransposeNormalization w -> Some w
        | _, BindingCopy c -> Some c.Chain
        | _, NamedSplice n -> Some n.Copy.Chain
        | _, (ReadOnlyAlias _ | Pointwise _ | FoldAbsorption _ | TypedIdentity _ | StructuralUse _) -> None)

/// Only roots count towards coverage. Stable storage can be proved once
/// for multiple consumers. Dependencies refer to already constructed nodes.
type Claim =
    | StabilityCheck of Stability
    | WalkCheck of Walk
    | KeyCheck of StructuralReplay.Certificate
    | Rewrite of Obligation

type Node =
    { Id: int
      Site: int option
      Subject: string
      Guarantee: Guarantee
      Claim: Claim
      Dependencies: int list }

let build (sites: Site list) =
    let nodes = ResizeArray<Node>()
    let stable = System.Collections.Generic.Dictionary<Stability, int>()
    let copies = System.Collections.Generic.Dictionary<Binding, int>()
    let keys = System.Collections.Generic.Dictionary<StructuralReplay.Certificate, int>()
    let add subject site claim deps =
        let id = nodes.Count
        let guarantee =
            match claim with
            | Rewrite (FoldAbsorption { Rule = LicensedFloat }) -> Licensed
            | _ -> Exact
        nodes.Add { Id = id; Guarantee = guarantee; Subject = subject; Site = site; Claim = claim; Dependencies = deps }
        id
    let storage s =
        match stable.TryGetValue s with
        | true, id -> id
        | _ ->
            let id = add "storage" None (StabilityCheck s) []
            stable.Add(s, id)
            id
    let mutable next = 0
    for subject, o in obligations sites do
        let root deps =
            let n = add subject (Some next) (Rewrite o) deps
            next <- next + 1
            n
        match o with
        | TypedIdentity (p, s) ->
            let node = add subject None (Rewrite o) [ storage s ]
            keys.TryAdd(p.Certificate, node) |> ignore
        | StructuralUse u ->
            let key =
                match keys.TryGetValue u.Key with
                | true, id -> id
                | _ ->
                    let id = add subject None (KeyCheck u.Key) []
                    keys.Add(u.Key, id)
                    id
            let node = root (key :: (u.Storage |> Option.map storage |> Option.toList))
            match u.Destination with
            | Some b when u.Key.Normal.IsEmpty -> copies[b] <- node
            | _ -> ()
        | Pointwise (_, s) -> root [ storage s ] |> ignore
        | FoldAbsorption f -> root [ add subject None (WalkCheck f.Walk) [] ] |> ignore
        | TransposeNormalization _ -> root [] |> ignore
        | BindingCopy c -> copies[c.Binding] <- root []
        | NamedSplice n ->
            let identity = add subject None (Rewrite (BindingCopy n.Copy)) []
            copies[n.Copy.Binding] <- root [ storage n.Storage; identity ]
        | ReadOnlyAlias (b, s) ->
            let prior = match copies.TryGetValue b with true, id -> [ id ] | _ -> []
            root (storage s :: prior) |> ignore
    List.ofSeq nodes

/// A licensed result can never discharge an exact premise, even transitively.
let guaranteesValid (nodes: Node list) =
    let batch = Array.ofList nodes
    batch |> Array.mapi (fun i n ->
        n.Id = i && n.Dependencies |> List.forall (fun d ->
            d >= 0 && d < i && (n.Guarantee = Licensed || batch[d].Guarantee = Exact)))
    |> Array.forall id

/// The canonical construction is also the validator at the serialization
/// boundary. No missing, reordered, cyclic or cross-site proof edges.
let validBatch (nodes: Node list) =
    let roots =
        nodes |> List.choose (fun n ->
            match n.Site, n.Claim with
            | None, Rewrite (TypedIdentity _ as o)
            | Some _, Rewrite o -> Some { Subject = n.Subject; Evidence = Supported o }
            | _ -> None)
    guaranteesValid nodes && build roots = nodes &&
    (nodes |> List.forall (fun n ->
        match n.Claim with
        | KeyCheck c -> StructuralReplay.valid c
        | Rewrite (TypedIdentity (p, s)) ->
            let c = p.Certificate
            let watched id = List.contains id s.Seeds
            StructuralReplay.valid c && watched c.Origin && watched c.Version &&
            Option.forall watched p.Binding && Option.forall watched p.Through &&
            StructuralReplay.validSelection c p.Selected &&
            (match p.Selected with StructuralReplay.Named (id, _) -> watched id | _ -> true)
        | Rewrite (StructuralUse u) ->
            let k = u.Key
            StructuralReplay.valid k && k.Origin = k.Version && k.Normal.Length < k.Steps.Length &&
            not u.Tail.IsEmpty &&
            ((u.Path |> List.collect snd) @ u.Tail = k.Steps) &&
            (u.Destination |> Option.forall (fun b ->
                b.Scope = k.Scope && b.Source = k.Version && b.Source <> b.Destination)) &&
            (match u.Storage with
             | None -> u.Path.IsEmpty && (u.Destination.IsSome || not k.Normal.IsEmpty)
             | Some s ->
                 k.Normal.IsEmpty && List.contains k.Version s.Seeds &&
                 u.Path |> List.forall (fun (id, _) -> List.contains id s.Seeds))
        | Rewrite (BindingCopy c) | Rewrite (NamedSplice { Copy = c }) ->
            c.Binding.Source = c.Chain.Replacement.Root && c.Binding.Destination <> c.Binding.Source
        | _ -> true))

/// A successful batch is the only way to report kernel-checked sites.
type Outcome =
    | Disabled
    | NoObligations
    | Checked
    | Failed of string

type Report = { Sites: Site list; Identities: Site list; Nodes: Node list; Outcome: Outcome }

let assessWithIdentities (check: Node list -> Result<unit, string>) (mode: Mode) identities (sites: Site list) =
    let all = identities @ sites
    let nodes = build all
    let outcome =
        match mode with
        | Off -> Disabled
        | On | RequireBackend ->
            let refusal =
                all |> List.tryPick (fun s ->
                    match s.Evidence with
                    | Rejected why -> Some $"{s.Subject}: {why}"
                    | _ -> None)
            match refusal, nodes with
            | Some why, _ -> Failed $"IR check rejected an obligation at {why}"
            | None, [] -> NoObligations
            | None, batch ->
                match check batch with
                | Ok () -> Checked
                | Error why -> Failed why
    { Sites = sites; Identities = identities; Nodes = nodes; Outcome = outcome }

let assess check mode sites = assessWithIdentities check mode [] sites

/// Credit only finished roots. A checked walk alone says nothing about
/// the folded result, and a failed batch gets no partial credit.
let guaranteeCounts (report: Report) =
    match report.Outcome with
    | Checked ->
        let roots = report.Nodes |> List.filter _.Site.IsSome
        let licensed = roots |> List.filter (fun n -> n.Guarantee = Licensed) |> List.length
        roots.Length - licensed, licensed
    | _ -> 0, 0

let counts (report: Report) =
    let mutable eligible, unsupported, rejected = 0, 0, 0
    for site in report.Sites do
        match site.Evidence with
        | Supported _ -> eligible <- eligible + 1
        | Unsupported _ -> unsupported <- unsupported + 1
        | Rejected _ -> rejected <- rejected + 1
    eligible, unsupported, rejected
