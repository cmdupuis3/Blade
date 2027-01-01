module

/-! Compile-time replay of the IR never-written test. Storage use and call
edges are different: reading an already materialized value does not rerun
its initializer. The trusted IR projection supplies both edge sets, including
captures and executable type extents, and conservative direct hazards. -/

@[expose] public section
namespace Blade.StorageReplay

structure Row where
  key : Int
  refs : List Int
  calls : List Int
  carries : Bool
  callable : Bool
  direct : Bool

structure Graph where
  rows : List Row
  assigned : List Int
  foreignUses : List Int
  aliases : List (Int × Int)

def intersects (xs ys : List Int) : Bool := xs.any fun x => decide (x ∈ ys)

private theorem hit {xs ys : List Int} {x : Int} (a : x ∈ xs) (b : x ∈ ys) :
    intersects xs ys = true :=
  List.any_eq_true.mpr ⟨x, a, decide_eq_true b⟩

/-- Compute two closures independently of the compiler. Soundness requires
checking the resulting invariant, even if this bounded search runs out of fuel. -/
def close (rows : List Row) (step : Row → List Int → Bool) : Nat → List Int → List Int
  | 0, xs => xs
  | n+1, xs =>
    let more := rows.filterMap fun r =>
      if step r xs && decide (r.key ∉ xs) then some r.key else none
    if more.isEmpty then xs else close rows step n (more ++ xs)

def carriesFrom (r : Row) (m : List Int) := r.carries && intersects r.refs m
def mayWrite (r : Row) (w : List Int) := r.direct || intersects r.calls w
def exposed (r : Row) (m : List Int) :=
  intersects r.refs m || (r.callable && decide (r.key ∈ m))

def valid (g : Graph) (seeds m w : List Int) : Bool :=
  seeds.all (fun a => decide (a ∈ m)) &&
  !intersects g.assigned m && !intersects g.foreignUses m &&
  g.rows.all fun r =>
    (!carriesFrom r m || decide (r.key ∈ m)) &&
    (!mayWrite r w || decide (r.key ∈ w)) &&
    !(exposed r m && decide (r.key ∈ w))

def accepts (g : Graph) (seeds : List Int) : Bool :=
  valid g seeds (close g.rows carriesFrom g.rows.length seeds)
    (close g.rows mayWrite g.rows.length [])

inductive Member (g : Graph) (seeds : List Int) : Int → Prop where
  | seed {a} : a ∈ seeds → Member g seeds a
  | use {r a} : r ∈ g.rows → r.carries = true → a ∈ r.refs →
      Member g seeds a → Member g seeds r.key

inductive Writer (g : Graph) : Int → Prop where
  | direct {r} : r ∈ g.rows → r.direct = true → Writer g r.key
  | via {r a} : r ∈ g.rows → a ∈ r.calls → Writer g a → Writer g r.key

def Risk (g : Graph) (a : Int) : Prop :=
  a ∈ g.assigned ∨ a ∈ g.foreignUses ∨
  ∃ r ∈ g.rows, Writer g r.key ∧ (a ∈ r.refs ∨ (r.callable = true ∧ a = r.key))

def Stable (g : Graph) (seeds : List Int) : Prop :=
  ∀ a, Member g seeds a → ¬ Risk g a

private theorem invariant (g : Graph) (seeds m w : List Int)
    (h : valid g seeds m w = true) : Stable g seeds := by
  simp only [valid, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨base, assigned⟩, foreignUses⟩, rows⟩ := h
  have members (a) (p : Member g seeds a) : a ∈ m := by
    induction p with
    | seed s => exact of_decide_eq_true (base _ s)
    | use row carries ref _ ih =>
      have v := (rows _ row).1.1
      simpa [carriesFrom, carries, hit ref ih] using v
  have writers (a) (p : Writer g a) : a ∈ w := by
    induction p with
    | direct row d =>
      have v := (rows _ row).1.2
      simpa [mayWrite, d] using v
    | via row call _ ih =>
      have v := (rows _ row).1.2
      simpa [mayWrite, hit call ih] using v
  intro a p risk
  have ma := members a p
  rcases risk with d | f | ⟨r, row, wr, used⟩
  · exact Bool.noConfusion (assigned.symm.trans (hit d ma))
  · exact Bool.noConfusion (foreignUses.symm.trans (hit f ma))
  · have ex : exposed r m = true := by
      rcases used with ref | ⟨fn, eq⟩
      · simp [exposed, hit ref ma]
      · subst a
        simp [exposed, fn, ma]
    have v := (rows r row).2
    simp [ex, writers _ wr] at v

theorem accepted_stability (g : Graph) (seeds : List Int)
    (h : accepts g seeds = true) : Stable g seeds :=
  invariant g seeds _ _ h

/-- An update to a projected binding must be covered by a write hazard.
Values may be whole arrays. A write to any cell changes that array value. -/
def put {V : Type} (s : Int → V) (k : Int) (v : V) := fun a => if a = k then v else s a

def run {V : Type} (s : Int → V) (es : List (Int × V)) :=
  es.foldl (fun t e => put t e.1 e.2) s

def Covered {V : Type} (g : Graph) (es : List (Int × V)) :=
  ∀ e ∈ es, Risk g e.1

theorem unchanged {g : Graph} {seeds : List Int} (h : Stable g seeds)
    {a : Int} (mem : a ∈ seeds) {V : Type} (s : Int → V)
    (es : List (Int × V)) (cov : Covered g es) : run s es a = s a := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have ne : a ≠ e.1 := fun eq => h a (.seed mem) (eq.symm ▸ cov e (by simp))
    exact (ih (put s e.1 e.2) (fun t ht => cov t (List.mem_cons_of_mem _ ht))).trans
      (ite_eq_right ne)

def aliasSite (g : Graph) (seeds : List Int) (src dst : Int) : Bool :=
  decide (src ≠ dst ∧ (src, dst) ∈ g.aliases ∧ src ∈ seeds ∧ dst ∈ seeds) &&
  g.rows.any (fun r => decide (r.key = src))

def AliasSafe (g : Graph) (src dst : Int) : Prop :=
  src ≠ dst ∧ (src, dst) ∈ g.aliases ∧
  (∀ (V : Type) (s : Int → V) (es : List (Int × V)), Covered g es → run s es src = s src) ∧
  ∀ (V : Type) (s : Int → V) (es : List (Int × V)), Covered g es →
    run (put s dst (s src)) es dst = run s es src

theorem accepted_alias (g : Graph) (seeds : List Int) (src dst : Int)
    (h : Stable g seeds) (ok : aliasSite g seeds src dst = true) :
    AliasSafe g src dst := by
  obtain ⟨ne, link, a, b⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  refine ⟨ne, link, fun _ s es cov => unchanged h a s es cov, ?_⟩
  intro V s es cov
  rw [unchanged h b _ _ cov, unchanged h a _ _ cov]
  simp [put]

end Blade.StorageReplay
