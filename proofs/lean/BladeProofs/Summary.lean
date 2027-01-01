module

public import BladeProofs.Basic

@[expose] public section

/-!
# BladeSummary.v: exact recurrence reduction, the certificate calculus

A recurrence `F : U → X → X` observed through `h : X → Y` may be replaced by a recurrence
`G : U → Z → Z` on summaries `q : X → Z` observed through `hb` when, on an invariant set,
`q (F u x) = G u (q x)` and `h x = hb (q x)`. Then every finite run, every prefix observation, every
feedback policy and every guard agree (P1); certificates compose and form products (P3); the same
holds over a dependency graph, over terms, and over a bounded lag (P2). In the other direction, two
states with one summary and different futures refute every certificate, and pairwise distinguishable
states force as many summary values.

Encoding: `run` is `List.foldl`; `firstn` is `List.take`; `repeat` is `List.replicate`; `nth i l d`
is `l.getD i d`; `hd d l` is `l.headD d`; `unit` is `Unit`; `certificate` is a structure in `Prop`.
The section variables are arguments (types implicit).
-/

namespace Blade.Summary

/-! ## Part A. Executions of a first-order recurrence over an input word -/

/-- BladeSummary.v `run`. -/
def run {U St : Type} (step : U → St → St) (w : List U) (s : St) : St :=
  w.foldl (fun s' u => step u s') s

/-- BladeSummary.v `run_cons`. -/
theorem run_cons {U St : Type} (step : U → St → St) (u : U) (w : List U) (s : St) :
    run step (u :: w) s = run step w (step u s) := rfl

/-- BladeSummary.v `run_app`. -/
theorem run_app {U St : Type} (step : U → St → St) (w1 w2 : List U) (s : St) :
    run step (w1 ++ w2) s = run step w2 (run step w1 s) := List.foldl_append

/-- BladeSummary.v `run_snoc`. -/
theorem run_snoc {U St : Type} (step : U → St → St) (w : List U) (u : U) (s : St) :
    run step (w ++ [u]) s = step u (run step w s) := by
  rw [run_app]; rfl

/-- BladeSummary.v `trace`: the observation at every prefix of the execution, initial state
included. -/
def trace {U St Y : Type} (step : U → St → St) (obs : St → Y) : List U → St → List Y
  | [], s => [obs s]
  | u :: w', s => obs s :: trace step obs w' (step u s)

/-- BladeSummary.v `trace_length`. -/
theorem trace_length {U St Y : Type} (step : U → St → St) (obs : St → Y) (w : List U) :
    ∀ s : St, (trace step obs w s).length = w.length + 1 := by
  induction w with
  | nil => intro s; rfl
  | cons u w ih => intro s; simp [trace, ih]

/-- BladeSummary.v `trace_nth`. -/
theorem trace_nth {U St Y : Type} (step : U → St → St) (obs : St → Y) (d : Y) (w : List U) :
    ∀ (k : ℕ) (s : St), k ≤ w.length →
      (trace step obs w s).getD k d = obs (run step (w.take k) s) := by
  induction w with
  | nil =>
    intro k s hk
    obtain rfl : k = 0 := by simpa using hk
    rfl
  | cons u w ih =>
    intro k s hk
    cases k with
    | zero => rfl
    | succ k =>
      rw [trace, List.getD_cons_succ, List.take_succ_cons, run_cons]
      exact ih k _ (by simpa using hk)

/-- BladeSummary.v `closed`: a closed loop. The input at each step is chosen by a fixed policy from
the observation history. The result is the state, the history and the inputs chosen, newest first.
-/
def closed {U St Y : Type} (step : U → St → St) (obs : St → Y) (pi : List Y → U) :
    ℕ → St → List Y → List U → St × List Y × List U
  | 0, s, hist, us => (s, hist, us)
  | n' + 1, s, hist, us =>
    closed step obs pi n' (step (pi (obs s :: hist)) s) (obs s :: hist) (pi (obs s :: hist) :: us)

/-- BladeSummary.v `outcome`: how a guarded execution over a budget ends. -/
inductive outcome (St : Type) : Type
  | Converged : ℕ → St → outcome St
  | Exhausted : St → outcome St

/-- BladeSummary.v `omap`. -/
def omap {St T : Type} (f : St → T) : outcome St → outcome T
  | .Converged k s => .Converged k (f s)
  | .Exhausted s => .Exhausted (f s)

/-- BladeSummary.v `ostate`. -/
def ostate {St : Type} : outcome St → St
  | .Converged _ s => s
  | .Exhausted s => s

/-- BladeSummary.v `guarded`: the input word is the budget. -/
def guarded {U St : Type} (step : U → St → St) (b : St → Bool) : List U → ℕ → St → outcome St
  | [], k, s => if b s then .Exhausted s else .Converged k s
  | u :: w', k, s => if b s then guarded step b w' (k + 1) (step u s) else .Converged k s

/-- BladeSummary.v `gstep`: the guard read as a recurrence. Step while it holds, stand still
after. -/
def gstep {U St : Type} (step : U → St → St) (b : St → Bool) (u : U) (s : St) : St :=
  if b s then step u s else s

/-- BladeSummary.v `gstep_frozen`. -/
theorem gstep_frozen {U St : Type} (step : U → St → St) (b : St → Bool) (w : List U) :
    ∀ s : St, b s = false → run (gstep step b) w s = s := by
  induction w with
  | nil => intro s _; rfl
  | cons u w ih =>
    intro s hb
    have h : gstep step b u s = s := by simp [gstep, hb]
    rw [run_cons, h]
    exact ih s hb

/-- BladeSummary.v `guarded_state`. -/
theorem guarded_state {U St : Type} (step : U → St → St) (b : St → Bool) (w : List U) :
    ∀ (k : ℕ) (s : St), ostate (guarded step b w k s) = run (gstep step b) w s := by
  induction w with
  | nil => intro k s; cases hb : b s <;> simp [guarded, hb, ostate, run]
  | cons u w ih =>
    intro k s
    cases hb : b s with
    | true =>
      have h : gstep step b u s = step u s := by simp [gstep, hb]
      rw [run_cons, h, ← ih (k + 1)]
      simp [guarded, hb]
    | false =>
      rw [gstep_frozen step b _ s hb]
      simp [guarded, hb, ostate]

/-! ## Part B. The certificate, and P1 with its corollaries -/

/-- BladeSummary.v `certificate`: the invariant set is part of it; that the initial state is in the
set is the caller's premise. -/
structure certificate {U X Z Y : Type} (F : U → X → X) (q : X → Z) (h : X → Y) (Adm : X → Prop)
    (G : U → Z → Z) (hb : Z → Y) : Prop where
  cert_adm : ∀ u x, Adm x → Adm (F u x)
  cert_step : ∀ u x, Adm x → q (F u x) = G u (q x)
  cert_obs : ∀ x, Adm x → h x = hb (q x)

section Reduction

variable {U X Z Y : Type} {F : U → X → X} {q : X → Z} {h : X → Y} {Adm : X → Prop}
  {G : U → Z → Z} {hb : Z → Y}

/-- BladeSummary.v `run_adm`. -/
theorem run_adm (cert : certificate F q h Adm G hb) (w : List U) :
    ∀ x, Adm x → Adm (run F w x) := by
  induction w with
  | nil => intro x hx; exact hx
  | cons u w ih => intro x hx; exact ih _ (cert.cert_adm u x hx)

/-- BladeSummary.v `summary_step_sound`. -/
theorem summary_step_sound (cert : certificate F q h Adm G hb) (u : U) (x : X) (hx : Adm x) :
    q (F u x) = G u (q x) ∧ h (F u x) = hb (G u (q x)) := by
  refine ⟨cert.cert_step u x hx, ?_⟩
  rw [← cert.cert_step u x hx]
  exact cert.cert_obs _ (cert.cert_adm u x hx)

/-- BladeSummary.v `summary_run_sound`: P1, state form. -/
theorem summary_run_sound (cert : certificate F q h Adm G hb) (w : List U) :
    ∀ x, Adm x → q (run F w x) = run G w (q x) := by
  induction w with
  | nil => intro x _; rfl
  | cons u w ih =>
    intro x hx
    rw [run_cons, run_cons, ih _ (cert.cert_adm u x hx), cert.cert_step u x hx]

/-- BladeSummary.v `summary_obs_sound`: P1, observation form. -/
theorem summary_obs_sound (cert : certificate F q h Adm G hb) (w : List U) (x : X) (hx : Adm x) :
    h (run F w x) = hb (run G w (q x)) := by
  rw [← summary_run_sound cert w x hx]
  exact cert.cert_obs _ (run_adm cert w x hx)

/-- BladeSummary.v `summary_trace_sound`: P1, trace form. Every prefix observation, not just the
last. -/
theorem summary_trace_sound (cert : certificate F q h Adm G hb) (w : List U) :
    ∀ x, Adm x → trace F h w x = trace G hb w (q x) := by
  induction w with
  | nil => intro x hx; rw [trace, trace, cert.cert_obs x hx]
  | cons u w ih =>
    intro x hx
    rw [trace, trace, cert.cert_obs x hx, ← cert.cert_step u x hx, ih _ (cert.cert_adm u x hx)]

/-- BladeSummary.v `summary_feedback_sound`: P1a. Under feedback both systems see the same history
and are given the same inputs. -/
theorem summary_feedback_sound (cert : certificate F q h Adm G hb) (pi : List Y → U) (n : ℕ) :
    ∀ (x : X) (hist : List Y) (us : List U), Adm x →
      closed G hb pi n (q x) hist us =
        (q (closed F h pi n x hist us).1, (closed F h pi n x hist us).2.1,
          (closed F h pi n x hist us).2.2) := by
  induction n with
  | zero => intro x hist us _; rfl
  | succ n ih =>
    intro x hist us hx
    rw [closed, closed, ← cert.cert_obs x hx, ← cert.cert_step _ x hx]
    exact ih _ _ _ (cert.cert_adm _ x hx)

/-- BladeSummary.v `summary_guard_sound`: P1b. Same stopping step, same kind of outcome, exhaustion
included. -/
theorem summary_guard_sound (cert : certificate F q h Adm G hb) (b : X → Bool) (bb : Z → Bool)
    (hbb : ∀ x, Adm x → b x = bb (q x)) (w : List U) :
    ∀ (k : ℕ) (x : X), Adm x → guarded G bb w k (q x) = omap q (guarded F b w k x) := by
  induction w with
  | nil =>
    intro k x hx
    rw [guarded, guarded, ← hbb x hx]
    cases b x <;> rfl
  | cons u w ih =>
    intro k x hx
    rw [guarded, guarded, ← hbb x hx]
    cases b x with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [← cert.cert_step u x hx]
      exact ih _ _ (cert.cert_adm u x hx)

end Reduction

/-! ## Part C. Certificates as values -/

/-- BladeSummary.v `summary_identity_sound`. -/
theorem summary_identity_sound {U X Y : Type} (F : U → X → X) (h : X → Y) (Adm : X → Prop)
    (ha : ∀ u x, Adm x → Adm (F u x)) : certificate F (fun x => x) h Adm F h :=
  ⟨ha, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- BladeSummary.v `summary_guard_certificate`: the frozen-after-stop recurrence is certified by the
frozen summary recurrence. -/
theorem summary_guard_certificate {U X Z Y : Type} {F : U → X → X} {q : X → Z} {h : X → Y}
    {Adm : X → Prop} {G : U → Z → Z} {hb : Z → Y} {b : X → Bool} {bb : Z → Bool}
    (c : certificate F q h Adm G hb) (hbb : ∀ x, Adm x → b x = bb (q x)) :
    certificate (gstep F b) q h Adm (gstep G bb) hb := by
  refine ⟨fun u x hx => ?_, fun u x hx => ?_, c.cert_obs⟩
  · unfold gstep
    split
    · exact c.cert_adm u x hx
    · exact hx
  · unfold gstep
    rw [← hbb x hx]
    split
    · exact c.cert_step u x hx
    · rfl

/-- BladeSummary.v `summary_frozen_trace_sound`. -/
theorem summary_frozen_trace_sound {U X Z Y : Type} {F : U → X → X} {q : X → Z} {h : X → Y}
    {Adm : X → Prop} {G : U → Z → Z} {hb : Z → Y} {b : X → Bool} {bb : Z → Bool}
    (c : certificate F q h Adm G hb) (hbb : ∀ x, Adm x → b x = bb (q x))
    (w : List U) (x : X) (hx : Adm x) :
    trace (gstep F b) h w x = trace (gstep G bb) hb w (q x) :=
  summary_trace_sound (summary_guard_certificate c hbb) w x hx

/-- BladeSummary.v `summary_compose_sound`: P3a. -/
theorem summary_compose_sound {U X Z W Y : Type} {F : U → X → X} {G : U → Z → Z} {H : U → W → W}
    {q : X → Z} {r : Z → W} {h : X → Y} {hb : Z → Y} {hc : W → Y} {AdmX : X → Prop}
    {AdmZ : Z → Prop} (c1 : certificate F q h AdmX G hb) (c2 : certificate G r hb AdmZ H hc)
    (hq : ∀ x, AdmX x → AdmZ (q x)) : certificate F (fun x => r (q x)) h AdmX H hc := by
  refine ⟨c1.cert_adm, fun u x hx => ?_, fun x hx => ?_⟩
  · show r (q (F u x)) = _
    rw [c1.cert_step u x hx]
    exact c2.cert_step u _ (hq x hx)
  · rw [c1.cert_obs x hx]
    exact c2.cert_obs _ (hq x hx)

/-- BladeSummary.v `summary_product_sound`: P3b. The certificate of each component is stated with
the state of the other one as an argument. -/
theorem summary_product_sound {U X1 X2 Z1 Z2 Y : Type} (F1 : U → X1 → X2 → X1)
    (F2 : U → X1 → X2 → X2) (G1 : U → Z1 → Z2 → Z1) (G2 : U → Z1 → Z2 → Z2) (q1 : X1 → Z1)
    (q2 : X2 → Z2) (h : X1 × X2 → Y) (hb : Z1 × Z2 → Y) (Adm : X1 × X2 → Prop)
    (ha : ∀ u x1 x2, Adm (x1, x2) → Adm (F1 u x1 x2, F2 u x1 x2))
    (h1 : ∀ u x1 x2, Adm (x1, x2) → q1 (F1 u x1 x2) = G1 u (q1 x1) (q2 x2))
    (h2 : ∀ u x1 x2, Adm (x1, x2) → q2 (F2 u x1 x2) = G2 u (q1 x1) (q2 x2))
    (ho : ∀ x1 x2, Adm (x1, x2) → h (x1, x2) = hb (q1 x1, q2 x2)) :
    certificate (fun u p => (F1 u p.1 p.2, F2 u p.1 p.2)) (fun p => (q1 p.1, q2 p.2)) h Adm
      (fun u z => (G1 u z.1 z.2, G2 u z.1 z.2)) hb :=
  ⟨fun u x hx => ha u x.1 x.2 hx,
    fun u x hx => Prod.ext (h1 u x.1 x.2 hx) (h2 u x.1 x.2 hx), fun x hx => ho x.1 x.2 hx⟩

/-! ## Part D. The lower-bound half, discrete form -/

/-- BladeSummary.v `future_equiv`: no input word tells the two states apart. -/
def future_equiv {U X Y : Type} (F : U → X → X) (h : X → Y) (x y : X) : Prop :=
  ∀ w : List U, h (run F w x) = h (run F w y)

section Nerode

variable {U X Z Y : Type} {F : U → X → X} {q : X → Z} {h : X → Y} {Adm : X → Prop}

/-- BladeSummary.v `summary_refines_future`. -/
theorem summary_refines_future {G : U → Z → Z} {hb : Z → Y} (c : certificate F q h Adm G hb)
    (x y : X) (hx : Adm x) (hy : Adm y) (hq : q x = q y) : future_equiv F h x y := by
  intro w
  rw [summary_obs_sound c w x hx, summary_obs_sound c w y hy, hq]

/-- BladeSummary.v `future_equiv_obs`. -/
theorem future_equiv_obs (x y : X) (H : future_equiv F h x y) : h x = h y := H []

/-- BladeSummary.v `future_equiv_congruence`. -/
theorem future_equiv_congruence (x y : X) (u : U) (H : future_equiv F h x y) :
    future_equiv F h (F u x) (F u y) := fun w => H (u :: w)

/-- BladeSummary.v `future_equiv_coarsest`: any relation that preserves the observation and is
carried along by every step lies inside `future_equiv`. -/
theorem future_equiv_coarsest (Rel : X → X → Prop) (ho : ∀ x y, Rel x y → h x = h y)
    (hs : ∀ x y u, Rel x y → Rel (F u x) (F u y)) (x y : X) (hr : Rel x y) :
    future_equiv F h x y := by
  intro w
  induction w generalizing x y with
  | nil => exact ho x y hr
  | cons u w ih => exact ih _ _ (hs x y u hr)

/-- BladeSummary.v `collision_refutes_update`: two admissible states, one summary, two next
summaries. Then no update function of any kind exists. -/
theorem collision_refutes_update (u : U) (x y : X) (hx : Adm x) (hy : Adm y) (hq : q x = q y)
    (hne : q (F u x) ≠ q (F u y)) (G : U → Z → Z) :
    ¬ ∀ u' x', Adm x' → q (F u' x') = G u' (q x') := by
  intro hG
  apply hne
  rw [hG u x hx, hG u y hy, hq]

/-- BladeSummary.v `collision_refutes_reduction`. -/
theorem collision_refutes_reduction (w : List U) (x y : X) (hx : Adm x) (hy : Adm y)
    (hq : q x = q y) (hne : h (run F w x) ≠ h (run F w y)) (G : U → Z → Z) (hb : Z → Y) :
    ¬ certificate F q h Adm G hb := fun c =>
  hne (summary_refines_future c x y hx hy hq w)

/-- BladeSummary.v `distinguishable_summaries_distinct`. -/
theorem distinguishable_summaries_distinct {G : U → Z → Z} {hb : Z → Y}
    (c : certificate F q h Adm G hb) (l : List X) (hnd : l.Nodup) (ha : ∀ x, x ∈ l → Adm x)
    (hd : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ¬ future_equiv F h x y) : (l.map q).Nodup := by
  refine List.Nodup.map_on (fun x hx y hy hq => ?_) hnd
  by_contra hne
  exact hd x y hx hy hne (summary_refines_future c x y (ha x hx) (ha y hy) hq)

/-- BladeSummary.v `summary_card_lower_bound`. -/
theorem summary_card_lower_bound {G : U → Z → Z} {hb : Z → Y} (c : certificate F q h Adm G hb)
    (zs : List Z) (hall : ∀ z, z ∈ zs) (l : List X) (hnd : l.Nodup) (ha : ∀ x, x ∈ l → Adm x)
    (hd : ∀ x y, x ∈ l → y ∈ l → x ≠ y → ¬ future_equiv F h x y) : l.length ≤ zs.length := by
  rw [← List.length_map (as := l) q]
  exact (distinguishable_summaries_distinct c l hnd ha hd).length_le_of_subset fun z _ => hall z

end Nerode

/-- BladeSummary.v `identity_observation_forces_injective`: a consumer that reads the whole state
admits no compression. -/
theorem identity_observation_forces_injective {U X Z : Type} {F : U → X → X} {q : X → Z}
    {Adm : X → Prop} {G : U → Z → Z} {hb : Z → X} (c : certificate F q (fun x => x) Adm G hb)
    (x y : X) (hx : Adm x) (hy : Adm y) (hq : q x = q y) : x = y := by
  rw [c.cert_obs x hx, c.cert_obs y hy, hq]

/-- BladeSummary.v `guard_collision_refutes`: a guard that reads discarded state refutes the guard
factorization. -/
theorem guard_collision_refutes {X Z : Type} (q : X → Z) (b : X → Bool) (Adm : X → Prop) (x y : X)
    (hx : Adm x) (hy : Adm y) (hq : q x = q y) (hne : b x ≠ b y) (bb : Z → Bool) :
    ¬ ∀ x', Adm x' → b x' = bb (q x') := by
  intro H
  apply hne
  rw [H x hx, H y hy, hq]

/-- BladeSummary.v `countdown`. -/
def countdown (_ : Unit) (x : ℕ) : ℕ := x.pred

/-- BladeSummary.v `at_zero`. -/
def at_zero (x : ℕ) : Bool := x == 0

/-- BladeSummary.v `countdown_run`. -/
theorem countdown_run (k : ℕ) : ∀ x : ℕ, run countdown (List.replicate k ()) x = x - k := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    rw [List.replicate_succ, run_cons, ih, countdown, Nat.pred_eq_sub_one]
    omega

/-- BladeSummary.v `countdown_distinguishes`. -/
theorem countdown_distinguishes (x y : ℕ) (hne : x ≠ y) :
    ¬ future_equiv countdown at_zero x y := by
  intro H
  rcases Nat.lt_or_ge x y with hlt | hge
  · have h := H (List.replicate x ())
    rw [countdown_run, countdown_run, Nat.sub_self, at_zero, at_zero, eq_comm] at h
    have := beq_iff_eq.mp (h.trans (beq_self_eq_true 0))
    omega
  · have h := H (List.replicate y ())
    rw [countdown_run, countdown_run, Nat.sub_self, at_zero, at_zero] at h
    have := beq_iff_eq.mp (h.trans (beq_self_eq_true 0))
    omega

/-- BladeSummary.v `countdown_needs_n_values`: the cardinality bound is not vacuous. -/
theorem countdown_needs_n_values {Z : Type} (q : ℕ → Z) (G : Unit → Z → Z) (hb : Z → Bool)
    (zs : List Z) (n : ℕ) (c : certificate countdown q at_zero (fun _ => True) G hb)
    (hall : ∀ z, z ∈ zs) : n ≤ zs.length := by
  have h := summary_card_lower_bound c zs hall (List.range' 0 n) List.nodup_range'
    (fun _ _ => trivial) (fun x y _ _ hne => countdown_distinguishes x y hne)
  rwa [List.length_range'] at h

/-- BladeSummary.v `iso_F`. -/
def iso_F (_ : Unit) (p : (ℕ × ℕ) × ℕ) : (ℕ × ℕ) × ℕ := ((p.1.1 + 1, p.1.2), p.2 + p.1.2)

/-- BladeSummary.v `iso_q`. -/
def iso_q (p : (ℕ × ℕ) × ℕ) : ℕ × ℕ := (p.1.1, p.2)

/-- BladeSummary.v `isolated_certificates_do_not_compose`: each subsystem reduces alone, the
coupling reads a discarded coordinate, and no update of the paired summary exists. -/
theorem isolated_certificates_do_not_compose :
    certificate (fun (_ : Unit) (x : ℕ × ℕ) => (x.1 + 1, x.2)) Prod.fst Prod.fst (fun _ => True)
        (fun _ a => a + 1) (fun a => a) ∧
      certificate (fun (_ : Unit) (y : ℕ) => y) (fun y => y) (fun y => y) (fun _ => True)
        (fun _ y => y) (fun y => y) ∧
      ∀ G : Unit → ℕ × ℕ → ℕ × ℕ, ¬ ∀ u p, True → iso_q (iso_F u p) = G u (iso_q p) := by
  refine ⟨⟨fun _ _ _ => trivial, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ => trivial, fun _ _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  exact collision_refutes_update (Adm := fun _ => True) () ((0, 0), 0) ((0, 1), 0) trivial trivial
    rfl (by decide)

/-! ## Part E. P2: beyond a time-shaped chain -/

/-- BladeSummary.v `evalN`: the values of nodes `0, 1, ..., n - 1`, in a topological order; `pred v`
lists the predecessors of `v`, repeats and sharing allowed. -/
def evalN (pred : ℕ → List ℕ) {V : Type} (KK : ℕ → List V → V) (d : V) : ℕ → List V
  | 0 => []
  | n' + 1 => evalN pred KK d n' ++
      [KK n' ((pred n').map fun w => (evalN pred KK d n').getD w d)]

/-- BladeSummary.v `evalN_length`. -/
theorem evalN_length (pred : ℕ → List ℕ) {V : Type} (KK : ℕ → List V → V) (d : V) (n : ℕ) :
    (evalN pred KK d n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [evalN, ih]

/-- BladeSummary.v `summary_dag_sound`: P2, over a finite dependency graph with one summary per
node. -/
theorem summary_dag_sound {X Z : Type} (pred : ℕ → List ℕ) (topo : ∀ v w, w ∈ pred v → w < v)
    (K : ℕ → List X → X) (Kb : ℕ → List Z → Z) (q : ℕ → X → Z) (dX : X) (dZ : Z)
    (D1 : ∀ (v : ℕ) (val : ℕ → X),
      q v (K v ((pred v).map val)) = Kb v ((pred v).map fun w => q w (val w))) (n : ℕ) :
    ∀ v, v < n → (evalN pred Kb dZ n).getD v dZ = q v ((evalN pred K dX n).getD v dX) := by
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv
    rw [evalN, evalN]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
    · rw [List.getD_append _ _ _ _ (by rwa [evalN_length]),
        List.getD_append _ _ _ _ (by rwa [evalN_length])]
      exact ih v hlt
    · rw [List.getD_append_right _ _ _ _ (by rw [evalN_length]),
        List.getD_append_right _ _ _ _ (by rw [evalN_length]), evalN_length, evalN_length,
        Nat.sub_self, List.getD_cons_zero, List.getD_cons_zero, D1]
      congr 1
      exact List.map_congr_left fun w hw => ih w (topo _ w hw)

/-- BladeSummary.v `summary_dag_obs_sound`. -/
theorem summary_dag_obs_sound {X Z : Type} (pred : ℕ → List ℕ)
    (topo : ∀ v w, w ∈ pred v → w < v) (K : ℕ → List X → X) (Kb : ℕ → List Z → Z)
    (q : ℕ → X → Z) (dX : X) (dZ : Z)
    (D1 : ∀ (v : ℕ) (val : ℕ → X),
      q v (K v ((pred v).map val)) = Kb v ((pred v).map fun w => q w (val w)))
    {Y : Type} (hv : ℕ → X → Y) (hbv : ℕ → Z → Y) (hh : ∀ v x, hv v x = hbv v (q v x))
    (n v : ℕ) (hn : v < n) :
    hv v ((evalN pred K dX n).getD v dX) = hbv v ((evalN pred Kb dZ n).getD v dZ) := by
  rw [hh, summary_dag_sound pred topo K Kb q dX dZ D1 n v hn]

/-- BladeSummary.v `stree`. -/
inductive stree (A L1 L2 : Type) : Type
  | SLeaf : A → stree A L1 L2
  | SUn : L1 → stree A L1 L2 → stree A L1 L2
  | SBin : L2 → stree A L1 L2 → stree A L1 L2 → stree A L1 L2

/-- BladeSummary.v `seval`. -/
def seval {A L1 L2 V : Type} (lf : A → V) (k1 : L1 → V → V) (k2 : L2 → V → V → V) :
    stree A L1 L2 → V
  | .SLeaf a => lf a
  | .SUn f t' => k1 f (seval lf k1 k2 t')
  | .SBin g t1 t2 => k2 g (seval lf k1 k2 t1) (seval lf k1 k2 t2)

/-- BladeSummary.v `summary_tree_sound`: a summary that commutes with every constructor commutes
with evaluation. -/
theorem summary_tree_sound {A L1 L2 X Z : Type} (q : X → Z) (lf : A → X) (k1 : L1 → X → X)
    (k2 : L2 → X → X → X) (lfb : A → Z) (kb1 : L1 → Z → Z) (kb2 : L2 → Z → Z → Z)
    (h0 : ∀ a, q (lf a) = lfb a) (h1 : ∀ f x, q (k1 f x) = kb1 f (q x))
    (h2 : ∀ g x y, q (k2 g x y) = kb2 g (q x) (q y)) (t : stree A L1 L2) :
    q (seval lf k1 k2 t) = seval lfb kb1 kb2 t := by
  induction t with
  | SLeaf a => exact h0 a
  | SUn f t ih => rw [seval, seval, h1, ih]
  | SBin g t1 t2 ih1 ih2 => rw [seval, seval, h2, ih1, ih2]

section Lag

variable {X : Type}

/-- BladeSummary.v `pad`: the `k` newest slices, padded with zeros. -/
def pad (zero : X) (k : ℕ) (l : List X) : List X := (l ++ List.replicate k zero).take k

/-- BladeSummary.v `gen`: the full-prefix recurrence, newest first. -/
def gen (f : List X → X) : ℕ → List X
  | 0 => []
  | n' + 1 => f (gen f n') :: gen f n'

/-- BladeSummary.v `lagged`. -/
def lagged (zero : X) (k : ℕ) (g : List X → X) (l : List X) : X := g (pad zero k l)

/-- BladeSummary.v `wstep`. -/
def wstep (k : ℕ) (g : List X → X) (w : List X) : List X := (g w :: w).take k

/-- BladeSummary.v `wrun`: the first-order recurrence on the window of length `k`, from the all-zero
window. -/
def wrun (zero : X) (k : ℕ) (g : List X → X) : ℕ → List X
  | 0 => List.replicate k zero
  | n' + 1 => wstep k g (wrun zero k g n')

/-- BladeSummary.v `firstn_cons_firstn`. -/
theorem firstn_cons_firstn (k : ℕ) (a : X) (l : List X) :
    (a :: l.take k).take k = (a :: l).take k := by
  cases k with
  | zero => rfl
  | succ k => rw [List.take_succ_cons, List.take_succ_cons, List.take_take,
      Nat.min_eq_left (Nat.le_succ k)]

/-- BladeSummary.v `lag_window_sound`. -/
theorem lag_window_sound (zero : X) (k : ℕ) (g : List X → X) (n : ℕ) :
    wrun zero k g n = pad zero k (gen (lagged zero k g) n) := by
  induction n with
  | zero => simp [wrun, gen, pad]
  | succ n ih =>
    rw [wrun, ih, wstep, gen]
    conv_rhs => rw [pad, List.cons_append, ← firstn_cons_firstn]
    rfl

/-- BladeSummary.v `lag_window_is_first_order`: the window run is an ordinary first-order
recurrence, so P1 applies to it. -/
theorem lag_window_is_first_order (zero : X) (k : ℕ) (g : List X → X) (n : ℕ) :
    wrun zero k g n =
      run (fun (_ : Unit) w => wstep k g w) (List.replicate n ()) (List.replicate k zero) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wrun, ih, List.replicate_succ', run_snoc]

/-- BladeSummary.v `lag_slice_from_window`: every slice of the lagged recurrence is the head of a
window. -/
theorem lag_slice_from_window (zero : X) (k : ℕ) (g : List X → X) (n : ℕ) (hk : 1 ≤ k) :
    (wrun zero k g (n + 1)).headD zero = (gen (lagged zero k g) (n + 1)).headD zero := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [lag_window_sound]
  rfl

end Lag

end Blade.Summary
