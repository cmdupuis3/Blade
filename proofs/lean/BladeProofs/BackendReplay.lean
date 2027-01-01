module

public import Std
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-! Translation validation for the complete straight-line computation inside
    main. The IR has rectangular values. The target has handles into a heap
    of flat pools. Each literal occurrence has a fresh symbolic value so two
    equal examples cannot hide an incorrect index or an intervening store. -/
@[expose] public section
namespace Blade.BackendReplay

inductive Kind where | f64 | i64 | f32 | i32
deriving DecidableEq

inductive Shape where
  | vector (n : Nat)
  | matrix (rows cols : Nat)
  | scalar
deriving DecidableEq

def Shape.rows : Shape → Nat
  | .matrix r _ => r
  | _ => 1

def Shape.cols : Shape → Nat
  | .matrix _ c | .vector c => c
  | .scalar => 1

def Shape.count (s : Shape) := s.rows * s.cols

structure Ref where
  key : Nat
  name : String
  kind : Kind
  shape : Shape

structure Atom where
  slot : Nat
  token : String

inductive Stmt where
  | literal (dst : Ref) (cells : List Atom)
  | copy (dst src : Ref) (share : Bool)
  | transpose (dst src : Ref) (direct : Bool)
  | store (dst : Ref) (i j : Nat) (v : Atom)
  | load (dst src : Ref) (i j : Nat)

abbrev Table (α : Type) := List (Nat × α)
abbrev Rows := List (List Nat)
abbrev Values := Table (Shape × Rows)
abbrev Obs := Table (Shape × List Nat)

def lookup {α : Type} (t : Table α) (id : Nat) : Option α :=
  (t.lookup id)

def replace {α : Type} (t : Table α) (id : Nat) (v : α) : Table α :=
  t.map fun p => if p.1 = id then (id, v) else p

def getRows (s : Values) (x : Ref) : Option Rows := do
  let (shape, rows) ← lookup s x.key
  guard (shape = x.shape)
  return rows

def bindRows (s : Values) (x : Ref) (rs : Rows) : Option Values := do
  guard ((lookup s x.key).isNone && rs.length == x.shape.rows &&
    rs.all (fun row => row.length == x.shape.cols))
  return (x.key, x.shape, rs) :: s

def irStep (s : Values) : Stmt → Option Values
  | .literal x vs => do
    guard (vs.length = x.shape.count)
    let cells := vs.map Atom.slot
    bindRows s x ((List.range x.shape.rows).map fun i =>
      (cells.drop (i * x.shape.cols)).take x.shape.cols)
  | .copy x y _ => do
    guard (x.kind = y.kind ∧ x.shape = y.shape)
    bindRows s x (← getRows s y)
  | .transpose x y _ => do
    guard (x.kind = y.kind ∧ x.shape = .matrix y.shape.cols y.shape.rows)
    let a ← getRows s y
    let b ← (List.range y.shape.cols).mapM fun j => a.mapM fun row => row[j]?
    bindRows s x b
  | .store x i j v => do
    let a ← getRows s x
    let row ← a[i]?
    guard (j < row.length)
    return replace s x.key (x.shape, a.set i (row.set j v.slot))
  | .load x y i j => do
    guard (x.kind = y.kind ∧ x.shape = .scalar)
    let row ← (← getRows s y)[i]?
    let v ← row[j]?
    bindRows s x [[v]]

/-- A command can allocate, transfer data, or copy a wrapper. The same
    commands drive both the target semantics and its C++ rendering. -/
inductive Cmd where
  | alloc (dst : Ref) (literal : Bool)
  | fill (dst : Ref) (cells : List Atom)
  | blit (dst src : Ref)
  | alias (dst src : Ref)
  | scatter (dst src : Ref) (direct : Bool)
  | cell (dst : Ref) (i j : Nat) (v : Atom)
  | scalar (dst : Ref) (v : Atom)
  | store (dst : Ref) (i j : Nat) (v : Atom)
  | load (dst src : Ref) (i j : Nat)

def lower : Stmt → List Cmd
  | .literal x vs =>
    match x.shape, vs with
    | .scalar, [v] => [.scalar x v]
    | _, _ =>
      let init := if x.kind = .i32 ∨ x.shape.count = 1 then
          vs.zipIdx.map fun (v, k) => Cmd.cell x (k / x.shape.cols) (k % x.shape.cols) v
        else [.fill x vs]
      .alloc x true :: init
  | .copy x y true => [.alias x y]
  | .copy x y false => [.alloc x false, .blit x y]
  | .transpose x y direct => [.alloc x false, .scatter x y direct]
  | .store x i j v => [.store x i j v]
  | .load x y i j => [.load x y i j]

structure Machine where
  handles : Table (Shape × Nat) := []
  pools : Table (List Nat) := []

def poolId (m : Machine) (x : Ref) : Option Nat := do
  let (shape, id) ← lookup m.handles x.key
  guard (shape = x.shape)
  return id

def pool (m : Machine) (x : Ref) : Option (List Nat) := do
  let data ← lookup m.pools (← poolId m x)
  guard (data.length = x.shape.count)
  return data

def put (m : Machine) (x : Ref) (data : List Nat) : Option Machine := do
  let id ← poolId m x
  guard ((lookup m.pools id).isSome && data.length == x.shape.count)
  return { m with pools := replace m.pools id data }

def allocate (m : Machine) (x : Ref) (data : List Nat) : Option Machine := do
  guard ((lookup m.handles x.key).isNone && (lookup m.pools x.key).isNone &&
    data.length == x.shape.count)
  return ⟨(x.key, x.shape, x.key) :: m.handles, (x.key, data) :: m.pools⟩

def offset (x : Ref) (i j : Nat) : Option Nat := do
  guard (i < x.shape.rows ∧ j < x.shape.cols)
  return i * x.shape.cols + j

def copyOrder (r c : Nat) (direct : Bool) : List (Nat × Nat) :=
  if direct then
    (List.range ((r + 255) / 256)).flatMap fun block =>
      let lo := 256 * block
      let hi := if r - lo < 256 then r else lo + 256
      (List.range c).flatMap fun j =>
        (List.range (hi - lo)).map fun k => (lo + k, j)
  else (List.range r).flatMap fun i => (List.range c).map fun j => (i, j)

def execute (m : Machine) : Cmd → Option Machine
  | .alloc x _ => allocate m x (List.replicate x.shape.count 0)
  | .fill x vs => put m x (vs.map Atom.slot)
  | .blit x y => do
    guard ((← poolId m x) ≠ (← poolId m y))
    let src ← pool m y
    guard (x.shape.count ≤ src.length)
    put m x (src.take x.shape.count)
  | .alias x y => do
    let id ← poolId m y
    guard ((lookup m.handles x.key).isNone && x.shape == y.shape)
    return { m with handles := (x.key, x.shape, id) :: m.handles }
  | .scatter x y direct => do
    guard ((← poolId m x) ≠ (← poolId m y))
    let src ← pool m y
    let dst ← pool m x
    let out ← (copyOrder y.shape.rows y.shape.cols direct).foldlM (fun a (i,j) => do
      let v ← src[← offset y i j]?
      let k ← offset x j i
      guard (a[k]? = some 0)
      return a.set k v) dst
    put m x out
  | .scalar x v => allocate m x [v.slot]
  | .cell x i j v | .store x i j v => do
    let dst ← pool m x
    put m x (dst.set (← offset x i j) v.slot)
  | .load x y i j => do
    let src ← pool m y
    let v ← src[← offset y i j]?
    allocate m x [v]

def observe (m : Machine) : Option Obs :=
  m.handles.mapM fun (id, shape, address) => do
    let data ← lookup m.pools address
    guard (data.length == shape.count && data.all (· != 0))
    return (id, shape, data)

def flatten (s : Values) : Obs := s.map fun (id, shape, rows) => (id, shape, rows.flatten)

def agrees : Values → Machine → List Stmt → Bool
  | _, _, [] => true
  | s, m, op :: rest =>
    match irStep s op, (lower op).foldlM execute m with
    | some t, some u => decide (observe u = some (flatten t)) && agrees t u rest
    | _, _ => false

def interpret {α : Type} (v : Nat → α) (o : Obs) :=
  o.map fun (id, shape, cells) => (id, shape, cells.map v)

/-- After every IR statement the target can take all its steps, all
    handles are readable, and every binding agrees for any choice of
    values for the symbolic inputs. Failure on both sides is never a pass. -/
def Simulates : Values → Machine → List Stmt → Prop
  | _, _, [] => True
  | s, m, op :: rest =>
    ∃ t u o, irStep s op = some t ∧ (lower op).foldlM execute m = some u ∧
      observe u = some o ∧ (∀ (α : Type) (v : Nat → α),
      interpret v o = interpret v (flatten t)) ∧ Simulates t u rest

theorem simulation (s : Values) (m : Machine) (p : List Stmt) (ok : agrees s m p = true) :
    Simulates s m p := by
  induction p generalizing s m with
  | nil => trivial
  | cons h t ih =>
    simp only [agrees] at ok
    split at ok
    · rename_i a b ha hb
      have h := Bool.and_eq_true_iff.mp ok
      exact ⟨a, b, flatten a, ha, hb, of_decide_eq_true h.1, fun _ _ => rfl, ih _ _ h.2⟩
    · contradiction

def ty (x : Ref) := match x.kind with
  | .f64 => "double"
  | .i64 => "int64_t"
  | .i32 => "int32_t"
  | .f32 => "float"

def rank (x : Ref) := match x.shape with
  | .matrix .. => "2"
  | _ => "1"

def dims (x : Ref) := match x.shape with
  | .matrix r c => toString r ++ ", " ++ toString c
  | s => toString s.cols

def promote (x : Ref) :=
  "<typename promote<" ++ ty x ++ ", " ++ rank x ++ ">::type, nullptr>(" ++ x.name ++ "_extents)"

def decl (x : Ref) :=
  "Array<" ++ ty x ++ ", " ++ rank x ++ "> " ++ x.name ++ " = "

def atCell (x : Ref) (i j : Nat) :=
  x.name ++ (if rank x = "2" then "[" ++ toString i ++ "LL]" else "") ++
    "[" ++ toString j ++ "LL]"

def loopHead (v : String) (n : Nat) :=
  "for (size_t " ++ v ++ " = 0; " ++ v ++ " < " ++ toString n ++ "; " ++ v ++ "++) {"

def render : Cmd → List String
  | .alloc x initial =>
    let pad := if initial then "" else " "
    ["static constexpr const size_t " ++ x.name ++ "_extents[" ++ rank x ++ "] = {" ++
       pad ++ dims x ++ pad ++ "};",
     decl x ++ "{ allocate" ++ promote x ++ ", " ++ x.name ++ "_extents };"]
  | .fill x vs =>
    let n := toString vs.length
    ["static const " ++ ty x ++ " " ++ x.name ++ "__init[" ++ n ++ "] = { " ++
       String.intercalate ", " (vs.map Atom.token) ++ " };",
     "std::copy_n(" ++ x.name ++ "__init, " ++ n ++ ", nested_array_utilities::pool_base(" ++
       x.name ++ ".data));"]
  | .blit x y =>
    ["size_t " ++ x.name ++ "_n = count_leaves" ++ promote x ++ ";",
     "std::copy_n(pool_base(" ++ y.name ++ ".data), " ++ x.name ++ "_n, pool_base(" ++
       x.name ++ ".data));"]
  | .alias x y => [decl x ++ y.name ++ ";"]
  | .scalar x v => [ty x ++ " " ++ x.name ++ " = " ++ v.token ++ ";"]
  | .cell x i j v =>
    [x.name ++ (if rank x = "2" then "[" ++ toString i ++ "]" else "") ++
      "[" ++ toString j ++ "] = " ++ v.token ++ ";"]
  | .scatter x y true =>
    let i := "__t" ++ x.name ++ "_0"
    let j := "__t" ++ x.name ++ "_1"
    let r := toString y.shape.rows
    let c := toString y.shape.cols
    ["if (" ++ r ++ " > 0 && " ++ c ++ " > 0) {",
     ty x ++ "* BLADE_RESTRICT __tdst = nested_array_utilities::pool_base(" ++ x.name ++ ".data);",
     "const " ++ ty y ++ "* __tsrc = nested_array_utilities::pool_base(" ++ y.name ++ ".data);",
     "for (size_t __tlo = 0; __tlo < " ++ r ++ "; __tlo += 256) {",
     "const size_t __thi = " ++ r ++ " - __tlo < 256 ? " ++ r ++ " : __tlo + 256;",
     loopHead j y.shape.cols, "BLADE_IVDEP",
     "for (size_t " ++ i ++ " = __tlo; " ++ i ++ " < __thi; " ++ i ++ "++) __tdst[" ++ j ++ " * " ++
       r ++ " + " ++ i ++ "] = __tsrc[" ++ i ++ " * " ++ c ++ " + " ++ j ++ "];", "}", "}", "}"]
  | .scatter x y false =>
    let i := "__t" ++ x.name ++ "_0"
    let j := "__t" ++ x.name ++ "_1"
    [loopHead i y.shape.rows, loopHead j y.shape.cols,
     x.name ++ "[" ++ j ++ "][" ++ i ++ "] = " ++ y.name ++ "[" ++ i ++ "][" ++ j ++ "];", "}", "}"]
  | .store x i j v => [atCell x i j ++ " = " ++ v.token ++ ";"]
  | .load x y i j => [ty x ++ " " ++ x.name ++ " = " ++ atCell y i j ++ ";"]

def body (p : List Stmt) := (p.flatMap lower).flatMap render

def Correct (p : List Stmt) (lines : List String) :=
  body p = lines ∧ Simulates [] {} p

theorem checked_body (p : List Stmt) (lines : List String)
    (text : body p = lines) (steps : agrees [] {} p = true) : Correct p lines :=
  ⟨text, simulation _ _ _ steps⟩

end Blade.BackendReplay

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in [``Blade.BackendReplay.simulation, ``Blade.BackendReplay.checked_body] do
    let axioms ← Lean.collectAxioms thm
    for a in axioms do
      unless allowed.contains a do throwError "unsupported dependency {a} in {thm}"
