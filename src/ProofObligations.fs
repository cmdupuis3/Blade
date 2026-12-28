// Evidence travels with the optimizer's compilation-local plans, independently
// of the optional decision logger. A site is one application, not one subject.
module Blade.ProofObligations

type Mode = Off | On

type Obligation =
    | TransposeNormalization of TransposeReplay.Witness

type Evidence =
    | Supported of Obligation
    | Unsupported of reason: string
    | Rejected of reason: string

type Site = { Subject: string; Evidence: Evidence }

/// Preserve occurrences, even when the same rewrite appears twice. New
/// obligation kinds must be handled explicitly here and in the checker.
let transposes (sites: Site list) =
    sites |> List.choose (fun site ->
        match site.Evidence with
        | Supported (TransposeNormalization witness) -> Some witness
        | Unsupported _ | Rejected _ -> None)

/// A successful batch is the only way to report kernel-checked sites.
/// NoObligations is distinct from proving a nonempty batch.
type Outcome =
    | Disabled
    | NoObligations
    | Checked
    | Failed of string

type Report = { Sites: Site list; Outcome: Outcome }

let assess (check: TransposeReplay.Witness list -> Result<unit, string>) (mode: Mode) (sites: Site list) =
    let outcome =
        match mode with
        | Off -> Disabled
        | On ->
            let refusal =
                sites |> List.tryPick (fun s ->
                    match s.Evidence with
                    | Rejected why -> Some $"{s.Subject}: {why}"
                    | _ -> None)
            match refusal, transposes sites with
            | Some why, _ -> Failed $"IR check rejected a transpose rewrite at {why}"
            | None, [] -> NoObligations
            | None, ws ->
                match check ws with
                | Ok () -> Checked
                | Error why -> Failed why
    { Sites = sites; Outcome = outcome }

let counts (report: Report) =
    let mutable eligible, unsupported, rejected = 0, 0, 0
    for site in report.Sites do
        match site.Evidence with
        | Supported _ -> eligible <- eligible + 1
        | Unsupported _ -> unsupported <- unsupported + 1
        | Rejected _ -> rejected <- rejected + 1
    eligible, unsupported, rejected
