module

public import BladeProofs.PayloadReplay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! A value identity describes reads in one binding version. Replacing a
snapshot with a later read requires a separate storage proof. Neither fact
authorizes writes through an alias. -/
@[expose] public section
namespace Blade.IdentityReplay

open Blade.StructuralCalls Blade.SharedTransform Blade.StorageReplay Blade.TransposeReplay

inductive Layout where
  | f64 | i64 | c128 | f32 | i32 | c64
deriving DecidableEq

def bits : Layout → Nat
  | .f64 | .i64 | .c128 => 64
  | _ => 32

abbrev Word (e : Layout) := BitVec (bits e)
abbrev Value (e : Layout) := Word e × Word e
def sign {e : Layout} (x : Word e) := x ^^^ ((1 : Word e) <<< (bits e - 1))
def complex (e : Layout) := decide (e = .c128 ∨ e = .c64)
def integer (e : Layout) := decide (e = .i64 ∨ e = .i32)

def neg (e : Layout) (v : Value e) : Value e :=
  if integer e then (-v.1, v.2)
  else (sign v.1, if complex e then sign v.2 else v.2)
def star (e : Layout) (v : Value e) : Value e :=
  (v.1, if complex e then sign v.2 else v.2)

theorem twice {e : Layout} (x : Word e) : sign (sign x) = x := by
  simp [sign, BitVec.xor_assoc]

theorem neg_twice (e : Layout) (v : Value e) : neg e (neg e v) = v := by
  cases i : integer e <;> cases c : complex e <;> simp [neg, i, c, twice]

theorem star_twice (e : Layout) (v : Value e) : star e (star e v) = v := by
  cases c : complex e <;> simp [star, c, twice]

theorem commute (e : Layout) (v : Value e) : neg e (star e v) = star e (neg e v) := by
  cases i : integer e <;> cases c : complex e <;> simp [star, neg, i, c]

structure Certificate where
  scope : Nat
  origin : Int
  version : Int
  layout : Layout
  source : Side
  target : Side
  permutation : List Nat
  negative : Bool
  conjugated : Bool

def legal (e : Layout) (n : Nat) : op → Bool
  | .Swap i j => decide (i < n ∧ j < n ∧ i ≠ j)
  | .Neg => true
  | .Conj => complex e

def acceptsKey (c : Certificate) :=
  let u := c.source
  let v := c.target
  let n := u.axes.length
  let key := (c.permutation, Blade.RelativeAction.Action c.negative c.conjugated)
  decide (c.version = u.root ∧ u.root = v.root ∧ 0 < n ∧
    u.axes = v.axes ∧ u.resultAxes = v.resultAxes ∧ u.resultAxes.length = n ∧
    summarize n u.steps = key ∧ summarize n v.steps = key) &&
    u.steps.all (legal c.layout n) && v.steps.all (legal c.layout n) &&
    axesMatch u && axesMatch v

abbrev Image (e : Layout) := (Nat → Nat) → Option (Value e)

def actOn (e : Layout) (ops : List op) (v : Image e) : Image e :=
  fun out => (v (fun k => out (perm ops k))).map (payload (neg e) (star e) ops)

/-- Logical input cells depend only on coordinates in the domain. -/
def image (e : Layout) (n : Nat) (base : List Nat → Option (Value e)) : Image e :=
  fun out => base ((axes n).map out)

def SameRead (c : Certificate) : Prop :=
  ∀ base, actOn c.layout c.source.steps (image c.layout c.source.axes.length base) =
    actOn c.layout c.target.steps (image c.layout c.source.axes.length base)

def Certified (c : Certificate) : Prop := acceptsKey c = true ∧ SameRead c

theorem accepted_key (c : Certificate) (ok : acceptsKey c = true) : Certified c := by
  refine ⟨ok, ?_⟩
  simp only [acceptsKey, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_, _, _, _, _, _, a, b⟩, _⟩, _⟩, _⟩, _⟩ := ok
  intro base
  funext out
  exact replay_sound _ (neg c.layout) (star c.layout) (neg_twice _) (star_twice _)
    (commute _) _ _ _ base out (a.trans b.symm)

def protectedAt (g : Graph) (seeds : List Int) (id : Int) :=
  decide (id ∈ seeds) && g.rows.any fun r => decide (r.key = id)


/-- The representative chosen during checking. A named view may use a
different word from the operand or the optimizer's normal form. -/
inductive Choice where
  | root
  | mapped
  | named (binder : Int) (word : List op)

def Choice.word (r : Choice) (c : Certificate) :=
  match r with
  | .root => []
  | .mapped => c.target.steps
  | .named _ ops => ops

def selects (c : Certificate) (r : Choice) (ids : List Int) : Bool :=
  let mode := match r with
    | .root => c.target.steps.isEmpty
    | .mapped => !c.target.steps.isEmpty
    | .named i _ => decide (i ∈ ids)
  mode && (r.word c).all (legal c.layout c.source.axes.length) &&
    decide (summarize c.source.axes.length c.source.steps =
            summarize c.source.axes.length (r.word c))

def Selected (c : Certificate) (r : Choice) : Prop :=
  ∀ base, actOn c.layout c.source.steps (image c.layout c.source.axes.length base) =
    actOn c.layout (r.word c) (image c.layout c.source.axes.length base)

def Persistent (c : Certificate) (r : Choice) (g : Graph) (ids : List Int) : Prop :=
  Certified c ∧ Selected c r ∧ ∀ (V : Type) (s : Int → V) (es : List (Int × V)), Covered g es →
    ∀ id ∈ c.origin :: c.version :: ids, run s es id = s id

theorem accepted_identity (c : Certificate) (r : Choice) (g : Graph) (ids seeds : List Int)
    (stable : Stable g seeds) (ok : acceptsKey c = true)
    (choice : selects c r ids = true)
    (watch : (c.origin :: c.version :: ids).all (protectedAt g seeds) = true) :
    Persistent c r g ids := by
  refine ⟨accepted_key c ok, ?_, ?_⟩
  · intro base
    funext out
    exact replay_sound _ (neg c.layout) (star c.layout) (neg_twice _) (star_twice _)
      (commute _) _ _ _ base out (of_decide_eq_true (Bool.and_eq_true_iff.mp choice).2)
  intro V s es cov id mem
  have h := List.all_eq_true.mp watch id mem
  exact unchanged stable (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) s es cov

/-- A path is a series of actual named materializations, followed by the
remaining operations in the consumer. The empty path reads the root. -/
abbrev Path := List (Int × List op)

def flatten (path : Path) (tail : List op) := path.flatMap Prod.snd ++ tail

def snapshots {e : Layout} (s : Int → Image e) (v : Image e) : Path → Prop
  | [] => True
  | (i, ops) :: rest => s i = actOn e ops v ∧ snapshots s (s i) rest

def lastRead {e : Layout} (s : Int → Image e) (i : Int) : Path → Image e
  | [] => s i
  | (j, _) :: rest => lastRead s j rest

private theorem permApp (l r : List op) (k : Nat) :
    perm (l ++ r) k = perm r (perm l k) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact ih (move a k)

private theorem payloadApp (e : Layout) (l r : List op) (v : Value e) :
    payload (neg e) (star e) (l ++ r) v =
    payload (neg e) (star e) r (payload (neg e) (star e) l v) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact ih _

private theorem actApp (e : Layout) (l r : List op) (v : Image e) :
    actOn e (l ++ r) v = actOn e r (actOn e l v) := by
  funext out
  simp only [actOn, permApp, Option.map_map]
  cases v (fun k => out (perm r (perm l k))) <;> simp [payloadApp]

private theorem pathRead {e : Layout} (s t : Int → Image e) (i : Int)
    (path : Path) (tail : List op) (h : snapshots s (s i) path)
    (same : ∀ j ∈ i :: path.map Prod.fst, t j = s j) :
    actOn e tail (lastRead t i path) = actOn e (flatten path tail) (s i) := by
  induction path generalizing i with
  | nil => simp [lastRead, flatten, same i (by simp)]
  | cons entry rest ih =>
    obtain ⟨j, ops⟩ := entry
    simp only [snapshots] at h
    simp only [lastRead, flatten, List.flatMap_cons, List.append_assoc]
    rw [ih j h.2 (fun k hk => same k (List.mem_cons_of_mem _ hk)), h.1, actApp]
    rfl

def Observed (c : Certificate) (g : Graph) (path : Path) (tail : List op) : Prop :=
  Certified c ∧ ∀ (s : Int → Image c.layout) (es : List (Int × Image c.layout)) base,
    Covered g es → s c.version = image c.layout c.source.axes.length base →
    snapshots s (s c.version) path →
    ∀ (R : Type) (consume : Image c.layout → R),
      consume (actOn c.layout tail (lastRead (run s es) c.version path)) =
      consume (actOn c.layout c.target.steps (run s es c.version))

def readSite (c : Certificate) (g : Graph) (path : Path) (tail : List op) (seeds : List Int) :=
  decide (flatten path tail = c.source.steps ∧ c.target.steps = [] ∧ 0 < tail.length) &&
  (c.version :: path.map Prod.fst).all (protectedAt g seeds)

theorem accepted_read (c : Certificate) (g : Graph) (path : Path) (tail : List op)
    (seeds : List Int) (key : Certified c) (stable : Stable g seeds)
    (ok : readSite c g path tail seeds = true) : Observed c g path tail := by
  simp only [readSite, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨chain, _, _⟩, watch⟩ := ok
  refine ⟨key, ?_⟩
  intro s es base cov root snap R consume
  have same : ∀ j ∈ c.version :: path.map Prod.fst, run s es j = s j := by
    intro j mem
    have h := List.all_eq_true.mp watch j mem
    exact unchanged stable (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1) s es cov
  rw [pathRead s _ _ _ _ snap same, chain, same c.version (by simp), root, key.2 base]


/-- Read equality alone never removes a binding's copy. A residual chain
allocates on its last step. A bare replacement needs a distinct destination. -/
def Materialized (c : Certificate) (dst : Option Int) : Prop :=
  Certified c ∧ (∀ d, dst = some d → c.target.root ≠ d) ∧
  ∀ base high, high < outputPool base high c.source.steps ∧
    high < (if dst.isSome then boundPool base high c.target.steps
            else outputPool base high c.target.steps)

def materializes (c : Certificate) (dst : Option Int) :=
  decide (0 < c.source.steps.length ∧ c.target.steps.length < c.source.steps.length ∧
    (dst = none → 0 < c.target.steps.length) ∧ dst ≠ some c.target.root)

theorem accepted_materialization (c : Certificate) (dst : Option Int) (key : Certified c)
    (ok : materializes c dst = true) : Materialized c dst := by
  obtain ⟨pos, _, witness, ne⟩ := of_decide_eq_true ok
  refine ⟨key, fun d h eq => ne (by rw [eq, h]), ?_⟩
  intro base high
  refine ⟨fresh pos _ _, ?_⟩
  cases dst with
  | none => exact fresh (witness rfl) _ _
  | some d =>
    cases e : c.target.steps with
    | nil => exact Nat.lt_succ_self _
    | cons a l => exact fresh (ops := a :: l) (by simp) base high

def AfterMaterialization (c : Certificate) (dst : Int) (g : Graph) : Prop :=
  c.target.steps = [] ∧ Materialized c (some dst) ∧ AliasSafe g c.target.root dst ∧
  ∀ (s : Int → List Nat → Option (Value c.layout)) es, Covered g es →
    actOn c.layout c.source.steps (image c.layout c.source.axes.length (s c.source.root)) =
    actOn c.layout c.target.steps (image c.layout c.source.axes.length (run s es c.target.root))

theorem alias_after_materialization (c : Certificate) (dst : Int) (g : Graph)
    (copy : Materialized c (some dst)) (alias : AliasSafe g c.target.root dst)
    (empty : c.target.steps = []) : AfterMaterialization c dst g := by
  refine ⟨empty, copy, alias, ?_⟩
  intro s es cov
  have ok := copy.1.1
  simp only [acceptsKey, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨_, same, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  rw [alias.2.2.1 _ s es cov, ← same, copy.1.2]

end Blade.IdentityReplay

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.IdentityReplay.accepted_key, ``Blade.IdentityReplay.accepted_identity,
              ``Blade.IdentityReplay.accepted_read, ``Blade.IdentityReplay.accepted_materialization,
              ``Blade.IdentityReplay.alias_after_materialization] do
    for a in ← Lean.collectAxioms thm do
      unless allowed.contains a do throwError "unexpected dependency of {thm}: {a}"
