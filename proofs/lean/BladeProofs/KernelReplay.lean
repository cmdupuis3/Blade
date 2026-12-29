module

public import BladeProofs.BackendReplay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Symbolic validation of dense arithmetic kernels. No array or loop is
    unrolled by the checker. The interpretation of primitive arithmetic is
    arbitrary and shared, so this grants no reassociation or contraction. -/
@[expose] public section
namespace Blade.KernelReplay
open Blade.BackendReplay

deriving instance DecidableEq for Ref

variable {V : Type}

/-- An increasing loop writing one contiguous segment of a pool. -/
def sweep (base : Nat) (f old : Nat → V) : Nat → Nat → V
  | 0 => old
  | n + 1 => fun k => if k = base + n then f n else sweep base f old n k

theorem sweep_spec (b : Nat) (f old : Nat → V) (n k : Nat) :
    sweep b f old n k = if b ≤ k ∧ k < b + n then f (k-b) else old k := by
  induction n with
  | zero => simp [sweep]; omega
  | succ n ih =>
    simp only [sweep, ih]
    by_cases hit : k = b + n
    · subst k
      rw [ite_eq_left rfl, ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right hit]
      have eq : (b ≤ k ∧ k < b+n) ↔ (b ≤ k ∧ k < b+(n+1)) := by omega
      simp only [eq]

/-- A row loop executes a column loop at the current row's base. -/
def nest (w : Nat) (f : Nat → Nat → V) (old : Nat → V) : Nat → Nat → V
  | 0 => old
  | n + 1 => sweep (n*w) (f n) (nest w f old n) w

theorem locate (i j w : Nat) (hj : j < w) :
    (i*w+j)/w = i ∧ (i*w+j)%w = j := by
  rw [Nat.mul_comm i w, Nat.mul_add_div (by omega : 0 < w), Nat.div_eq_of_lt hj,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp

theorem nest_spec (w : Nat) (f : Nat → Nat → V) (old : Nat → V) (n k : Nat) :
    nest w f old n k = if k < n*w then f (k/w) (k%w) else old k := by
  induction n with
  | zero => simp [nest]
  | succ n ih =>
    rw [nest, sweep_spec, ih, Nat.succ_mul]
    by_cases hr : n*w ≤ k ∧ k < n*w+w
    · rw [ite_eq_left hr, ite_eq_left hr.2]
      have h := locate n (k-n*w) w (by omega)
      rw [Nat.add_sub_of_le hr.1] at h
      rw [h.1, h.2]
    · rw [ite_eq_right hr]
      have eq : k < n*w ↔ k < n*w+w := by omega
      simp only [eq]


/-- The ordinary transpose uses a single nest. The direct-row variant
    walks source rows in blocks, clipping the last block at the extent.
    A write is described by its block, source coordinates and flat address.
    Unique ownership makes the visitation order immaterial. -/
abbrev visits (direct : Bool) (r c block i j : Nat) : Prop :=
  j < c ∧ if direct then
    let lo := block*256
    lo < r ∧ lo ≤ i ∧ i < (if r-lo < 256 then r else lo+256)
  else block = 0 ∧ i < r

theorem visit_iff (d : Bool) (r c b i j : Nat) :
    visits d r c b i j ↔ i < r ∧ j < c ∧ b = (if d then i/256 else 0) := by
  cases d <;> simp only [visits, Bool.false_eq_true, ite_false, ite_true]
  · omega
  · split <;> omega

theorem transpose_write (d : Bool) (r c b i j k : Nat) :
    visits d r c b i j ∧ j*r+i = k ↔
      k < c*r ∧ i = k%r ∧ j = k/r ∧ b = (if d then (k%r)/256 else 0) := by
  rw [visit_iff]
  constructor
  · rintro ⟨⟨hi,hj,hb⟩,rfl⟩
    have h := locate j i r hi
    rw [h.1, h.2]
    have aux := Nat.mul_le_mul_right r hj
    rw [Nat.succ_mul] at aux
    exact ⟨by omega, rfl, rfl, hb⟩
  · rintro ⟨hk,rfl,rfl,hb⟩
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro h; simp [h] at hk)
    exact ⟨⟨Nat.mod_lt _ hr, (Nat.div_lt_iff_lt_mul hr).mpr hk, hb⟩,
      by rw [Nat.mul_comm, Nat.div_add_mod]⟩

def scatter (d : Bool) (r c : Nat) (src old : Nat → V) (k : Nat) : V :=
  let i := k%r
  let j := k/r
  let block := if d then i/256 else 0
  if visits d r c block i j then src (i*c+j) else old k

theorem scatter_spec (d : Bool) (r c : Nat) (src old : Nat → V) (k : Nat) :
    scatter d r c src old k = if k < c*r then src ((k%r)*c + k/r) else old k := by
  have one := transpose_write d r c (if d then (k%r)/256 else 0) (k%r) (k/r) k
  have eq : k/r*r+k%r = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  simp only [eq, and_true, eq_self] at one
  simp only [scatter, one]

inductive Op where | add | sub | mul | div
deriving DecidableEq

structure Arithmetic (V : Type) where
  literal : Kind → Atom → V
  index : Nat → V
  cast : Kind → Kind → V → V
  neg : Kind → V → V
  binary : Kind → Op → V → V → V

inductive Expr where
  | atom (a : Atom)
  | scalar (x : Ref)
  | fixed (x : Ref) (i j : Nat)
  | point (x : Ref)
  | indexed (x : Ref) (swap : Bool)
  | coord (row : Bool)
  | cast (src : Kind) (e : Expr)
  | neg (e : Expr)
  | bin (op : Op) (l r : Expr)

abbrev Grid (V : Type) := Ref → Nat → Nat → V
abbrev Pools (V : Type) := Ref → Nat → V

abbrev InBounds (s : Shape) (i j : Nat) := i < s.rows ∧ j < s.cols

def Matches (a : Grid V) (b : Pools V) : Prop :=
  ∀ x i j, InBounds x.shape i j → a x i j = b x (i*x.shape.cols+j)

def view (b : Pools V) : Grid V := fun x i j => b x (i*x.shape.cols+j)

-- Only a pool point uses the running flat counter directly. Scalar and
-- constant-coordinate loads use the declared source layout.
def Expr.eval (ops : Arithmetic V) (read : Grid V) (cell : Ref → V)
    (i j : Nat) (t : Kind) : Expr → V
  | .atom a => ops.literal t a
  | .scalar x => read x 0 0
  | .fixed x r c => read x r c
  | .point x => cell x
  | .indexed x swap => if swap then read x j i else read x i j
  | .coord row => ops.index (if row then i else j)
  | .cast src e => ops.cast src t (e.eval ops read cell i j src)
  | .neg e => ops.neg t (e.eval ops read cell i j t)
  | .bin op l r => ops.binary t op (l.eval ops read cell i j t) (r.eval ops read cell i j t)

def Expr.safe (s : Shape) : Expr → Bool
  | .atom _ | .coord _ => true
  | .scalar x => decide (x.shape = .scalar)
  | .fixed x i j => decide (i < x.shape.rows ∧ j < x.shape.cols)
  | .point x => decide (x.shape = s)
  | .indexed x swap => decide (x.shape = if swap then .matrix s.cols s.rows else s)
  | .cast _ e | .neg e => e.safe s
  | .bin _ l r => l.safe s && r.safe s

theorem expression (ops : Arithmetic V) {a : Grid V} {b : Pools V} (h : Matches a b)
    (s : Shape) (i j : Nat) (ij : InBounds s i j) (t : Kind) (e : Expr) (ok : e.safe s = true) :
    e.eval ops a (fun x => a x i j) i j t =
    e.eval ops (view b) (fun x => b x (i*s.cols+j)) i j t := by
  induction e generalizing t with
  | atom | coord => rfl
  | scalar x =>
    have eq : x.shape = .scalar := of_decide_eq_true ok
    exact h x 0 0 (by simp [InBounds, eq, Shape.rows, Shape.cols])
  | fixed x r c => exact h x r c (of_decide_eq_true ok)
  | indexed x swap =>
    have eq : x.shape = (if swap then .matrix s.cols s.rows else s) := of_decide_eq_true ok
    cases swap
    · exact h x i j (by rw [eq]; exact ij)
    · exact h x j i (by rw [eq]; exact ⟨ij.2, ij.1⟩)
  | point x =>
    have eq : x.shape = s := of_decide_eq_true ok
    simpa only [Expr.eval, eq] using h x i j (by rw [eq]; exact ij)
  | cast src e ih => simp only [Expr.eval, ih src ok]
  | neg e ih => simp only [Expr.eval, ih t ok]
  | bin op l r hl hr =>
    have both := Bool.and_eq_true_iff.mp ok
    simp only [Expr.eval, hl t both.1, hr t both.2]

inductive Kernel where
  | literal (vs : List Atom)
  | transpose (y : Ref) (direct : Bool)
  | scalar (e : Expr)
  | grid (row col : String) (e : Expr)
  | flat (inputs : List Ref) (e : Expr)

structure Job where
  dst : Ref
  kernel : Kernel

def Job.safe (q : Job) : Bool :=
  match q.kernel with
  | .literal _ => true
  | .transpose y _ => decide (y.shape = .matrix q.dst.shape.cols q.dst.shape.rows)
  | .grid _ _ e | .flat _ e | .scalar e => e.safe q.dst.shape

def initial (ops : Arithmetic V) (x : Ref) (vs : List Atom) (k : Nat) :=
  ops.literal x.kind (vs[k]?.getD ⟨0,""⟩)

def source (ops : Arithmetic V) (a : Grid V) (q : Job) (i j : Nat) : V :=
  match q.kernel with
  | .transpose y _ => a y j i
  | .literal vs => initial ops q.dst vs (i*q.dst.shape.cols+j)
  | .grid _ _ e | .flat _ e | .scalar e =>
    e.eval ops a (fun x => a x i j) i j q.dst.kind

def target (ops : Arithmetic V) (b : Pools V) (q : Job) : Nat → V :=
  let s := q.dst.shape
  let atIndex := fun (e : Expr) i j k =>
    e.eval ops (view b) (fun x => b x k) i j q.dst.kind
  match q.kernel with
  | .transpose y d => scatter d s.cols s.rows (b y) (b q.dst)
  | .literal vs => sweep 0 (initial ops q.dst vs) (b q.dst) s.count
  | .grid _ _ e => nest s.cols (fun i j => atIndex e i j (i*s.cols+j)) (b q.dst) s.rows
  | .flat _ e | .scalar e =>
    sweep 0 (fun k => atIndex e (k/s.cols) (k%s.cols) k) (b q.dst) s.count

theorem kernel (ops : Arithmetic V) {a : Grid V} {b : Pools V} (h : Matches a b)
    (q : Job) (ok : q.safe = true) (i j : Nat) (ij : InBounds q.dst.shape i j) :
    source ops a q i j = target ops b q (i*q.dst.shape.cols+j) := by
  rcases q with ⟨x,k⟩
  change InBounds x.shape i j at ij
  have pos := locate i j _ ij.2
  have lt : i*x.shape.cols+j < x.shape.rows*x.shape.cols := by
    have aux := Nat.mul_le_mul_right x.shape.cols ij.1
    rw [Nat.succ_mul] at aux
    have := ij.2
    omega
  cases k <;> simp only [source, target, Job.safe, Shape.count, sweep_spec, nest_spec, scatter_spec,
    Nat.zero_le, true_and, Nat.zero_add, lt, ite_true, Nat.sub_zero, pos.1, pos.2] at ok ⊢
  case transpose y d =>
    have eq : y.shape = .matrix x.shape.cols x.shape.rows := of_decide_eq_true ok
    simpa [eq, Shape.cols] using h y j i (by rw [eq]; exact ⟨ij.2, ij.1⟩)
  all_goals exact expression ops h x.shape i j ij x.kind _ ok

theorem frame (ops : Arithmetic V) (b : Pools V) (q : Job) (k : Nat) (hk : q.dst.shape.count ≤ k) :
    target ops b q k = b q.dst k := by
  rcases q with ⟨x, t⟩
  have outside : ¬ k < x.shape.rows*x.shape.cols := Nat.not_lt.mpr hk
  cases t <;> simp [target, Shape.count, sweep_spec, nest_spec, scatter_spec, outside]

/-- A flat sweep may fill several independent outputs. Allocations may
    precede their common sweep, even across intervening scalar bindings. -/
structure Step where
  reserve : List Ref
  jobs : List Job
  wide : Bool

def install {W : Type} (value : Job → W) (old : Ref → W) : List Job → Ref → W
  | [] => old
  | q :: qs => fun x => if x = q.dst then value q else install value old qs x

theorem batch (ops : Arithmetic V) {a : Grid V} {b : Pools V} (h : Matches a b)
    (qs : List Job) (ok : qs.all Job.safe = true) :
    Matches (install (source ops a) a qs) (install (target ops b) b qs) := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    intro x i j ij
    by_cases eq : x = q.dst
    · subst x
      simpa [install] using kernel ops h q ok.1 i j ij
    · simpa [install, eq] using ih ok.2 x i j ij

def Simulates (ops : Arithmetic V) (a : Grid V) (b : Pools V) : List Step → Prop
  | [] => Matches a b
  | s :: rest =>
    Matches a b ∧ Simulates ops (install (source ops a) a s.jobs)
      (install (target ops b) b s.jobs) rest

theorem simulation (ops : Arithmetic V) (a : Grid V) (b : Pools V) (p : List Step)
    (h : Matches a b) (safe : p.all (fun s => s.jobs.all Job.safe) = true) :
    Simulates ops a b p := by
  induction p generalizing a b with
  | nil => exact h
  | cons s rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact ⟨h, ih _ _ (batch ops h s.jobs safe.1) safe.2⟩

def floating (t : Kind) := decide (t = .f32 ∨ t = .f64)

def Expr.typed (bound inputs : List Ref) (grid : Bool) (s : Shape) (t : Kind) : Expr → Bool
  | .atom _ => true
  | .scalar x => bound.contains x && decide (x.kind = t)
  | .fixed x _ _ => bound.contains x && decide (x.kind = t ∧ x.shape ≠ .scalar)
  | .indexed x _ => grid && bound.contains x && decide (x.kind = t ∧ x.shape ≠ .scalar)
  | .point x => inputs.contains x && decide (x.kind = t)
  | .coord row => grid && decide (t = .i64) && (!row || rankOfTwo s)
  | .cast src e => e.typed bound inputs grid s src
  | .neg e => e.typed bound inputs grid s t
  | .bin op l r => (decide (op ≠ .div) || floating t) &&
    l.typed bound inputs grid s t && r.typed bound inputs grid s t
where
  rankOfTwo : Shape → Bool
    | .matrix .. => true
    | _ => false

def Job.flat (q : Job) := match q.kernel with
  | .flat .. => true
  | _ => false

def Job.inputs (q : Job) := match q.kernel with
  | .flat xs _ => xs
  | _ => []

def validShape (x : Ref) :=
  decide (0 < x.shape.count ∧ x.shape.count ≤ 2147483647 ∧ x.shape ≠ .scalar)

def Job.ready (bound pending : List Ref) (q : Job) : Bool :=
  let x := q.dst
  let test := fun xs grid => Expr.typed bound xs grid x.shape x.kind
  let fresh := !(bound ++ pending).contains x
  match q.kernel with
  | .transpose y _ => fresh && validShape x && bound.contains y &&
    decide (x.kind = y.kind ∧ x.shape = .matrix y.shape.cols y.shape.rows)
  | .literal vs => fresh && validShape x && vs.length == x.shape.count
  | .scalar e => fresh && decide (x.shape = .scalar) && test [] false e
  | .grid r c e => fresh && validShape x && test [] true e &&
    (bound ++ pending).all (fun y => y.name != r && y.name != c) &&
    c != "" && r != c && (rank x == "1" || r != "")
  | .flat xs e => pending.contains x && !xs.isEmpty &&
    xs.all (fun y => bound.contains y && decide (y.shape = x.shape)) && test xs false e

-- A sweep reads only completed values. Pending allocations are unavailable
-- until the entire batch commits. All its writes have the same domain.
def scheduled (bound pending : List Ref) : List Step → Bool
  | [] => pending.isEmpty
  | s :: rest =>
    let allocated := s.reserve ++ pending
    let out := s.jobs.map Job.dst
    let together := match s.jobs with
      | [] => !s.reserve.isEmpty
      | [_] => true
      | q :: qs => q.flat && qs.all (fun p => p.flat && decide (p.dst.shape = q.dst.shape))
    s.reserve.all validShape && together &&
      decide (((allocated ++ bound).map Ref.key).Nodup ∧ (out.map Ref.key).Nodup) &&
      s.jobs.all (Job.ready bound allocated) &&
      scheduled (out ++ bound) (allocated.filter fun x => !out.contains x) rest

def valid (p : List Step) := p.all (fun s => s.jobs.all Job.safe) && scheduled [] [] p

def typeName (t : Kind) : String := ty ⟨0, "", t, .scalar⟩

def symbol : Op → String
  | .add => " + "
  | .sub => " - "
  | .mul => " * "
  | .div => " / "

def castTo (t : Kind) (v : String) := "static_cast<" ++ typeName t ++ ">(" ++ v ++ ")"

def Expr.cpp (row col : String) (t : Kind) : Expr → String
  | .atom a => a.token
  | .scalar x => x.name
  | .fixed x i j => atCell x i j
  | .indexed x swap =>
    let pair := if swap then (col, row) else (row, col)
    x.name ++ (if rank x = "2" then "[" ++ pair.1 ++ "]" else "") ++ "[" ++ pair.2 ++ "]"
  | .point x => "__fp_" ++ x.name ++ "[__fk]"
  | .coord r => if r then row else col
  | .cast src e =>
    let v := e.cpp row col src
    -- All admitted coordinates fit in signed 32 bits.
    let narrow := match e with | .coord _ => floating t | _ => false
    castTo t (if narrow then castTo .i32 v else v)
  | .neg e => "-(" ++ e.cpp row col t ++ ")"
  | .bin op l r => "(" ++ l.cpp row col t ++ symbol op ++ r.cpp row col t ++ ")"

def pragma (wide : Bool) (x : Ref) :=
  if wide then
    if x.kind = .f64 ∨ x.kind = .i64 then "BLADE_IVDEP_WIDE(8)" else "BLADE_IVDEP_WIDE(16)"
  else "BLADE_IVDEP"

def renderGrid (x : Ref) (r c : String) (e : Expr) (wide : Bool) :=
  let matrix := rank x == "2"
  let outer := if matrix then
      [loopHead "__i0" x.shape.rows, "int64_t " ++ r ++ " = __i0;"]
    else ["{"]
  let j := if matrix then "__i1" else "__i0"
  let ptr := if matrix then "[__i0]" else ".data"
  render (.alloc x false) ++ outer ++
    [ty x ++ "* BLADE_RESTRICT __orow_" ++ x.name ++ " = " ++ x.name ++ ptr ++ ";",
     pragma wide x, loopHead j x.shape.cols, "int64_t " ++ c ++ " = " ++ j ++ ";",
     "__orow_" ++ x.name ++ "[" ++ j ++ "] = " ++ e.cpp r c x.kind ++ ";", "}", "}"]

def pointer (x : Ref) :=
  ty x ++ "* BLADE_RESTRICT __fp_" ++ x.name ++
    " = nested_array_utilities::pool_base(" ++ x.name ++ ".data);"

def store (q : Job) := match q.kernel with
  | .flat _ e => "__fp_" ++ q.dst.name ++ "[__fk] = " ++ e.cpp "" "" q.dst.kind ++ ";"
  | _ => ""

def renderFlat (q : Job) (qs : List Job) (wide : Bool) :=
  let all := q :: qs
  ["{"] ++ all.map (fun job => pointer job.dst) ++
    (all.flatMap Job.inputs).eraseDups.map (fun x => "const " ++ pointer x) ++
    ["const size_t __fp_cells = " ++ toString q.dst.shape.count ++ "UL;", pragma wide q.dst,
     "for (size_t __fk = 0; __fk < __fp_cells; __fk++)" ++ if qs.isEmpty then "" else " {"] ++
    all.map store ++ (if qs.isEmpty then ["}"] else ["}", "}"])

def renderStep (s : Step) : List String :=
  s.reserve.flatMap (fun x => render (.alloc x false)) ++
    match s.jobs with
    | [] => []
    | [⟨x, .transpose y d⟩] => body [.transpose x y d]
    | [⟨x, .literal vs⟩] => body [.literal x vs]
    | [⟨x, .scalar e⟩] => [ty x ++ " " ++ x.name ++ " = " ++ e.cpp "" "" x.kind ++ ";"]
    | [⟨x, .grid r c e⟩] => renderGrid x r c e s.wide
    | q :: qs => renderFlat q qs s.wide

def Correct (p : List Step) (lines : List String) :=
  p.flatMap renderStep = lines ∧ valid p = true ∧
  ∀ (V : Type) (ops : Arithmetic V) (a : Grid V) (b : Pools V),
    Matches a b → Simulates ops a b p

theorem checked_body (p : List Step) (lines : List String)
    (text : p.flatMap renderStep = lines) (ok : valid p = true) : Correct p lines :=
  ⟨text, ok, fun _ ops a b h => simulation ops a b p h (Bool.and_eq_true_iff.mp ok).1⟩

end Blade.KernelReplay

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.KernelReplay.checked_body, ``Blade.KernelReplay.frame] do
    for a in ← Lean.collectAxioms thm do
      unless allowed.contains a do throwError "unsupported dependency {a} in {thm}"
