module

public import Mathlib.Tactic.IntervalCases
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.Trinity
public import BladeProofs.TrinityAsym
public import BladeProofs.Binomial
public import BladeProofs.Compute
public import BladeProofs.Monad
public import BladeProofs.MixedRadix
public import BladeProofs.Lowering
public import BladeProofs.Completeness
public import BladeProofs.Optimal
public import BladeProofs.OrbitWork
public import BladeProofs.DeduceExact
public import BladeProofs.Object

@[expose] public section

/-!
# BladeSurface.v: the surface calculus

The structure-first core of Blade over a global binding environment: arrays, names, loop objects,
application, `compute`, and the elementwise pipe. Progress, preservation, normalization, a
denotation into the one object that every step preserves, and the quotient as a theorem about
typing derivations.

Encoding: `Forall P l` is `∀ p, p ∈ l → P p`; `concat` is `List.flatten`; `repeat x n` is
`List.replicate n x`; the two eliminations of the decision `Nat.eq_dec` and `Nat.eqb` in an `if`
are the decidable equality. The Rocq definitions `IxRec_eq_dec` and `shape_eq_dec` are the derived
`DecidableEq` instances. The list helpers `map_repeat'`, `concat_repeat_single` and `lsum_app` are
Lean core theorems and are not restated.
-/

namespace Blade.Surface

open Blade.DMWF Blade.Shape Blade.TrinityAsym Blade.Binomial Blade.Compute Blade.Monad
  Blade.MixedRadix Blade.Lowering Blade.Completeness Blade.Optimal Blade.Object
open Blade.OrbitWork (tm qry eval Kc)
open Blade.OrbitWork.tm
open Blade.DeduceExact (ren sw teq eval_ren teq_sound)

/-! ## Part A. Kernels, syntax, types -/

/-- BladeSurface.v `kernel`: an arity, a body over position-indexed values, the `comm` claim. -/
structure kernel : Type where
  /-- the arity -/
  k_arity : ℕ
  /-- the body -/
  k_body : (ℕ → ℕ) → ℕ
  /-- the `comm` claim -/
  k_comm : Bool

/-- BladeSurface.v `klocal`: the kernel reads only positions below its arity. -/
def klocal (f : kernel) : Prop :=
  ∀ v v' : ℕ → ℕ, (∀ p, p < f.k_arity → v p = v' p) → f.k_body v = f.k_body v'

/-- BladeSurface.v `kwf`: Fun-Intro's metadata premise; `comm` is a claim the body must honour. -/
def kwf (f : kernel) : Prop :=
  klocal f ∧
    (f.k_comm = true → ∀ s s', perm_pair f.k_arity s s' → invariant_under f.k_body s)

/-- BladeSurface.v `kwf_Ksym`. -/
theorem kwf_Ksym (f : kernel) (h : kwf f) (e : f.k_comm = true) : Ksym f.k_arity f.k_body :=
  ⟨h.1, h.2 e⟩

/-- BladeSurface.v `expr`. -/
inductive expr : Type
  /-- an array value -/
  | EArr : Blade.DMWF.Shape → (List ℕ → ℕ) → expr
  /-- a top-level name -/
  | EVar : ℕ → expr
  /-- `method_for(x1, ..., xn)` -/
  | EMethod : List ℕ → expr
  /-- `method_for(zip(x1, ..., xn))` -/
  | EZip : List ℕ → expr
  /-- `object_for(f)` -/
  | EObject : kernel → expr
  /-- `L <@> f` -/
  | EAppM : expr → kernel → expr
  /-- `O <@> (x1, ..., xn)` -/
  | EAppO : expr → List ℕ → expr
  /-- `c |> compute` -/
  | ECompute : expr → expr
  /-- `c >>@ g`, elementwise -/
  | EPipe : expr → (ℕ → ℕ) → expr

/-- BladeSurface.v `ty`. -/
inductive ty : Type
  | TArr : Blade.DMWF.Shape → ty
  /-- the binding: names and shapes -/
  | TLoop : List (ℕ × Blade.DMWF.Shape) → ty
  /-- the common shape and the arity -/
  | TZipLoop : Blade.DMWF.Shape → ℕ → ty
  | TObj : kernel → ty
  | TComp : Blade.DMWF.Shape → ty

open expr ty

/-- BladeSurface.v `tenv`. -/
abbrev tenv := List (ℕ × Blade.DMWF.Shape)

/-- BladeSurface.v `venv`. -/
abbrev venv := List (ℕ × Arr ℕ)

/-- BladeSurface.v `lookup`. -/
def lookup {A : Type} (x : ℕ) : List (ℕ × A) → Option A
  | [] => none
  | (y, a) :: e => if x = y then some a else lookup x e

/-- BladeSurface.v `env_ok`. -/
def env_ok (G : tenv) (rho : venv) : Prop :=
  ∀ x s, lookup x G = some s → ∃ k, lookup x rho = some (s, k)

/-- BladeSurface.v `bind_names`: the binding of a name list, each name with its shape. -/
def bind_names (G : tenv) : List ℕ → Option (List (ℕ × Blade.DMWF.Shape))
  | [] => some []
  | x :: xs =>
    match lookup x G, bind_names G xs with
    | some s, some b => some ((x, s) :: b)
    | _, _ => none

/-- BladeSurface.v `bind_arrs`. -/
def bind_arrs (rho : venv) : List ℕ → Option (List (ℕ × Arr ℕ))
  | [] => some []
  | x :: xs =>
    match lookup x rho, bind_arrs rho xs with
    | some A, some l => some ((x, A) :: l)
    | _, _ => none

/-- BladeSurface.v `dflt`. -/
def dflt : Arr ℕ := ([], fun _ => 0)

/-- BladeSurface.v `rd`: the total read of a name. -/
def rd (rho : venv) (x : ℕ) : Arr ℕ :=
  match lookup x rho with
  | some A => A
  | none => dflt

/-- BladeSurface.v `as_of`: a binding, resolved through `ro`. -/
def as_of (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape)) : List (ℕ × Arr ℕ) :=
  b.map fun p => (p.1, ro p.1)

/-- BladeSurface.v `tab_nth_r`. -/
theorem tab_nth_r (l : List ℕ) (d r : ℕ) (h : l.length = r) :
    ((List.range' 0 r).map fun p => l.getD p d) = l := by
  subst h
  exact tab_nth l d

/-- BladeSurface.v `as_of_cons`. -/
theorem as_of_cons (ro : ℕ → Arr ℕ) (x : ℕ) (s : Blade.DMWF.Shape)
    (b : List (ℕ × Blade.DMWF.Shape)) : as_of ro ((x, s) :: b) = (x, ro x) :: as_of ro b := rfl

/-- BladeSurface.v `rd_some`. -/
theorem rd_some (rho : venv) (x : ℕ) (A : Arr ℕ) (h : lookup x rho = some A) : rd rho x = A := by
  rw [rd, h]

/-- Inversion of `bind_names` at a cons. -/
theorem bind_names_cons {G : tenv} {x : ℕ} {xs : List ℕ} {b : List (ℕ × Blade.DMWF.Shape)}
    (h : bind_names G (x :: xs) = some b) :
    ∃ s b', lookup x G = some s ∧ bind_names G xs = some b' ∧ b = (x, s) :: b' := by
  rw [bind_names] at h
  split at h
  · rename_i s b' h1 h2
    exact ⟨s, b', h1, h2, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

/-- BladeSurface.v `bind_names_lookup`. -/
theorem bind_names_lookup (G : tenv) (xs : List ℕ) (b : List (ℕ × Blade.DMWF.Shape)) (x : ℕ)
    (s : Blade.DMWF.Shape) (hb : bind_names G xs = some b) (hin : (x, s) ∈ b) :
    lookup x G = some s := by
  induction xs generalizing b with
  | nil =>
    rw [bind_names, Option.some.injEq] at hb
    subst hb
    simp at hin
  | cons y xs ih =>
    obtain ⟨s', b', h1, h2, rfl⟩ := bind_names_cons hb
    rcases List.mem_cons.mp hin with e | hin
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact h1
    · exact ih b' h2 hin

/-- BladeSurface.v `bind_arrs_as_of`. -/
theorem bind_arrs_as_of (G : tenv) (rho : venv) (xs : List ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho) (hb : bind_names G xs = some b) :
    bind_arrs rho xs = some (as_of (rd rho) b) := by
  induction xs generalizing b with
  | nil =>
    rw [bind_names, Option.some.injEq] at hb
    subst hb
    rfl
  | cons y xs ih =>
    obtain ⟨s, b', h1, h2, rfl⟩ := bind_names_cons hb
    obtain ⟨k, hk⟩ := hok y s h1
    rw [bind_arrs, hk, ih b' h2, as_of_cons, rd_some rho y (s, k) hk]

/-- BladeSurface.v `binding_shapes`: the shapes a binding records are the shapes of the arrays it
reads. -/
theorem binding_shapes (G : tenv) (rho : venv) (xs : List ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho) (hb : bind_names G xs = some b)
    (x : ℕ) (s : Blade.DMWF.Shape) (hin : (x, s) ∈ b) : (rd rho x).1 = s := by
  obtain ⟨k, hk⟩ := hok x s (bind_names_lookup G xs b x s hb hin)
  rw [rd_some rho x (s, k) hk]

/-- BladeSurface.v `bind_names_length`. -/
theorem bind_names_length (G : tenv) (xs : List ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (hb : bind_names G xs = some b) : b.length = xs.length := by
  induction xs generalizing b with
  | nil =>
    rw [bind_names, Option.some.injEq] at hb
    subst hb
    rfl
  | cons y xs ih =>
    obtain ⟨s, b', _, h2, rfl⟩ := bind_names_cons hb
    rw [List.length_cons, List.length_cons, ih b' h2]

/-! ## Part B. Identity groups and the output shape -/

/-- BladeSurface.v `grp`: an identity group, a name with its shape and multiplicity. -/
structure grp : Type where
  /-- the name -/
  g_name : ℕ
  /-- the shape of each operand -/
  g_shape : Blade.DMWF.Shape
  /-- the multiplicity -/
  g_mult : ℕ
deriving DecidableEq, Repr

/-- BladeSurface.v `rle`: run-length encoding of the binding by name, the identity groups. -/
def rle : List (ℕ × Blade.DMWF.Shape) → List grp
  | [] => []
  | (x, s) :: b =>
    match rle b with
    | g :: gs =>
      if x = g.g_name then
        if s = g.g_shape then ⟨x, s, g.g_mult + 1⟩ :: gs else ⟨x, s, 1⟩ :: g :: gs
      else ⟨x, s, 1⟩ :: g :: gs
    | [] => [⟨x, s, 1⟩]

/-- BladeSurface.v `expand`. -/
def expand (g : grp) : List (ℕ × Blade.DMWF.Shape) :=
  List.replicate g.g_mult (g.g_name, g.g_shape)

/-- BladeSurface.v `rle_expand`. -/
theorem rle_expand (b : List (ℕ × Blade.DMWF.Shape)) : ((rle b).map expand).flatten = b := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    obtain ⟨x, s⟩ := p
    rw [rle]
    split
    · rename_i g gs e
      rw [e] at ih
      split_ifs with h1 h2
      · subst h1 h2
        rw [← ih]
        simp [expand, List.replicate_succ]
      · rw [← ih]
        simp [expand]
      · rw [← ih]
        simp [expand]
    · rename_i e
      rw [e] at ih
      rw [← ih]
      rfl

/-- Every group of `rle` has a member. -/
theorem rle_mult_pos (b : List (ℕ × Blade.DMWF.Shape)) (g : grp) (hg : g ∈ rle b) :
    g.g_mult ≠ 0 := by
  induction b with
  | nil => simp [rle] at hg
  | cons p b ih =>
    obtain ⟨x, s⟩ := p
    rw [rle] at hg
    split at hg
    · rename_i g' gs e
      rw [e] at ih
      split_ifs at hg <;> rcases List.mem_cons.mp hg with rfl | hg
      · simp
      · exact ih (by simp [hg])
      · simp
      · exact ih hg
      · simp
      · exact ih hg
    · rw [List.mem_singleton.mp hg]
      simp

/-- BladeSurface.v `dshape`: the dense (ungrouped) shape of a group. -/
def dshape (g : grp) : Blade.DMWF.Shape := (List.replicate g.g_mult g.g_shape).flatten

/-- BladeSurface.v `dense_shape`: the dense shape of a binding. -/
def dense_shape (b : List (ℕ × Blade.DMWF.Shape)) : Blade.DMWF.Shape :=
  (b.map Prod.snd).flatten

/-- BladeSurface.v `dense_shape_expand`. -/
theorem dense_shape_expand (gs : List grp) :
    (((gs.map expand).flatten).map Prod.snd).flatten = (gs.map dshape).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, List.flatten_append, ih, expand,
      List.map_replicate]
    rfl

/-- BladeSurface.v `dense_shape_groups`. -/
theorem dense_shape_groups (b : List (ℕ × Blade.DMWF.Shape)) :
    dense_shape b = ((rle b).map dshape).flatten := by
  conv_lhs => rw [dense_shape, ← rle_expand b]
  exact dense_shape_expand _

/-- BladeSurface.v `grouped`: a group is quotiented when `comm` is declared and its operands are
rank 1. -/
def grouped (comm : Bool) (g : grp) : Bool :=
  comm &&
    match g.g_shape with
    | [c] => c.ix_r == 1
    | _ => false

/-- BladeSurface.v `group_shape`. -/
def group_shape (comm : Bool) (g : grp) : Blade.DMWF.Shape :=
  if grouped comm g then
    match g.g_shape with
    | [c] => [⟨g.g_mult, c.ix_l, c.ix_u⟩]
    | _ => []
  else dshape g

/-- BladeSurface.v `out_shape`: OutputSymmetry as a function of the binding and the claim. -/
def out_shape (comm : Bool) (b : List (ℕ × Blade.DMWF.Shape)) : Blade.DMWF.Shape :=
  ((rle b).map (group_shape comm)).flatten

/-- BladeSurface.v `grouped_true`. -/
theorem grouped_true (comm : Bool) (g : grp) (h : grouped comm g = true) :
    comm = true ∧ ∃ c, g.g_shape = [c] ∧ c.ix_r = 1 := by
  rw [grouped, Bool.and_eq_true] at h
  obtain ⟨hc, hs⟩ := h
  refine ⟨hc, ?_⟩
  split at hs
  · rename_i c e
    exact ⟨c, e, beq_iff_eq.mp hs⟩
  · exact Bool.noConfusion hs

/-- BladeSurface.v `group_shape_grouped`. -/
theorem group_shape_grouped (comm : Bool) (g : grp) (c : IxRec) (hg : grouped comm g = true)
    (hs : g.g_shape = [c]) : group_shape comm g = [⟨g.g_mult, c.ix_l, c.ix_u⟩] := by
  simp only [group_shape, hg, hs]
  rfl

/-- BladeSurface.v `group_shape_ungrouped`. -/
theorem group_shape_ungrouped (comm : Bool) (g : grp) (hg : grouped comm g = false) :
    group_shape comm g = dshape g := by
  rw [group_shape, hg]
  rfl

/-- BladeSurface.v `comm_license_needed`: nothing is quotiented without a declaration. -/
theorem comm_license_needed (b : List (ℕ × Blade.DMWF.Shape)) :
    out_shape false b = dense_shape b :=
  (dense_shape_groups b).symm

/-- BladeSurface.v `swidth_app`. -/
theorem swidth_app (s1 s2 : Blade.DMWF.Shape) : swidth (s1 ++ s2) = swidth s1 + swidth s2 := by
  induction s1 with
  | nil => exact (Nat.zero_add _).symm
  | cons c s1 ih =>
    change c.ix_r + swidth (s1 ++ s2) = c.ix_r + swidth s1 + swidth s2
    rw [ih, Nat.add_assoc]

/-- BladeSurface.v `swidth_concat_repeat`. -/
theorem swidth_concat_repeat (s : Blade.DMWF.Shape) (m : ℕ) :
    swidth (List.replicate m s).flatten = m * swidth s := by
  induction m with
  | zero => exact (Nat.zero_mul _).symm
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, swidth_app, ih, Nat.succ_mul, Nat.add_comm]

/-- BladeSurface.v `swidth_group_shape`. -/
theorem swidth_group_shape (comm : Bool) (g : grp) :
    swidth (group_shape comm g) = swidth (dshape g) := by
  cases e : grouped comm g with
  | true =>
    obtain ⟨_, c, hs, hr⟩ := grouped_true comm g e
    rw [group_shape_grouped comm g c e hs, dshape, hs, swidth_concat_repeat]
    simp [swidth, hr]
  | false => rw [group_shape_ungrouped comm g e]

/-- BladeSurface.v `swidth_concat_map`. -/
theorem swidth_concat_map {A : Type} (f : A → Blade.DMWF.Shape) (l : List A) :
    swidth (l.map f).flatten = lsum (l.map fun a => swidth (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, swidth_app, ih, List.map_cons, lsum, lsum,
      List.sum_cons]

/-- BladeSurface.v `swidth_out_shape`: grouping never changes the output rank, only which tuples
are stored. -/
theorem swidth_out_shape (comm : Bool) (b : List (ℕ × Blade.DMWF.Shape)) :
    swidth (out_shape comm b) = swidth (dense_shape b) := by
  rw [out_shape, dense_shape_groups, swidth_concat_map, swidth_concat_map]
  simp only [swidth_group_shape]

/-! ## Part C. Semantics: applying a kernel on the output tuple -/

/-- BladeSurface.v `vals`: position `p` reads operand `p` at `p`'s segment of the tuple. -/
def vals : List (ℕ × Arr ℕ) → List ℕ → List ℕ
  | [], _ => []
  | (_, A) :: l, c => A.2 (c.take (swidth A.1)) :: vals l (c.drop (swidth A.1))

/-- BladeSurface.v `apply_kernel`. -/
def apply_kernel (f : kernel) (l : List (ℕ × Arr ℕ)) (c : List ℕ) : ℕ :=
  f.k_body fun p => (vals l c).getD p 0

/-- BladeSurface.v `zvals`: co-iteration, every operand reads the same tuple. -/
def zvals (l : List (ℕ × Arr ℕ)) (c : List ℕ) : List ℕ := l.map fun p => p.2.2 c

/-- BladeSurface.v `apply_zip`. -/
def apply_zip (f : kernel) (l : List (ℕ × Arr ℕ)) (c : List ℕ) : ℕ :=
  f.k_body fun p => (zvals l c).getD p 0

/-- BladeSurface.v `zshape`. -/
def zshape : List (ℕ × Arr ℕ) → Blade.DMWF.Shape
  | [] => []
  | p :: _ => p.2.1

/-- BladeSurface.v `shapes_of`. -/
def shapes_of (l : List (ℕ × Arr ℕ)) : List (ℕ × Blade.DMWF.Shape) :=
  l.map fun p => (p.1, p.2.1)

/-- BladeSurface.v `shapes_of_as_of`. -/
theorem shapes_of_as_of (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (h : ∀ x s, (x, s) ∈ b → (ro x).1 = s) : shapes_of (as_of ro b) = b := by
  rw [shapes_of, as_of, List.map_map]
  conv_rhs => rw [← List.map_id b]
  refine List.map_congr_left fun p hp => ?_
  exact Prod.ext rfl (h p.1 p.2 hp)

/-- BladeSurface.v `vals_length`. -/
theorem vals_length (l : List (ℕ × Arr ℕ)) (c : List ℕ) : (vals l c).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, A⟩ := p
    rw [vals, List.length_cons, ih, List.length_cons]

/-- BladeSurface.v `widths`. -/
def widths (l : List (ℕ × Arr ℕ)) : ℕ := lsum (l.map fun p => swidth p.2.1)

/-- BladeSurface.v `vals_app`. -/
theorem vals_app (l1 l2 : List (ℕ × Arr ℕ)) (t1 t2 : List ℕ) (hw : widths l1 = t1.length) :
    vals (l1 ++ l2) (t1 ++ t2) = vals l1 t1 ++ vals l2 t2 := by
  induction l1 generalizing t1 with
  | nil =>
    have : t1 = [] := List.length_eq_zero_iff.mp hw.symm
    subst this
    rfl
  | cons p l1 ih =>
    obtain ⟨x, A⟩ := p
    have hw' : swidth A.1 + widths l1 = t1.length := by simpa [widths, lsum] using hw
    rw [List.cons_append, vals, vals, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ (by rw [List.length_drop]; omega)]
    rfl

/-! ## Part D. Typing, values, reduction -/

/-- BladeSurface.v `all_shape`. -/
def all_shape (s : Blade.DMWF.Shape) (b : List (ℕ × Blade.DMWF.Shape)) : Prop :=
  ∀ p, p ∈ b → p.2 = s

/-- BladeSurface.v `has_ty`. -/
inductive has_ty (G : tenv) : expr → ty → Prop
  | T_Arr : ∀ s k, has_ty G (EArr s k) (TArr s)
  | T_Var : ∀ x s, lookup x G = some s → has_ty G (EVar x) (TArr s)
  | T_Method : ∀ xs b, bind_names G xs = some b → has_ty G (EMethod xs) (TLoop b)
  | T_Zip : ∀ xs b s, bind_names G xs = some b → b ≠ [] → all_shape s b →
      has_ty G (EZip xs) (TZipLoop s b.length)
  | T_Object : ∀ f, kwf f → has_ty G (EObject f) (TObj f)
  | T_AppM : ∀ L b f, has_ty G L (TLoop b) → kwf f → f.k_arity = b.length →
      has_ty G (EAppM L f) (TComp (out_shape f.k_comm b))
  | T_AppZ : ∀ L s n f, has_ty G L (TZipLoop s n) → kwf f → f.k_arity = n →
      has_ty G (EAppM L f) (TComp s)
  | T_AppO : ∀ O f xs b, has_ty G O (TObj f) → bind_names G xs = some b →
      f.k_arity = b.length → has_ty G (EAppO O xs) (TComp (out_shape f.k_comm b))
  | T_Compute : ∀ c s, has_ty G c (TComp s) → has_ty G (ECompute c) (TArr s)
  | T_PipeC : ∀ c g s, has_ty G c (TComp s) → has_ty G (EPipe c g) (TComp s)
  | T_PipeA : ∀ e g s, has_ty G e (TArr s) → has_ty G (EPipe e g) (TArr s)

/-- BladeSurface.v `cvalue`: deferred computations are values; nothing runs before `compute`. -/
inductive cvalue : expr → Prop
  | CV_AppM : ∀ xs f, cvalue (EAppM (EMethod xs) f)
  | CV_AppZ : ∀ xs f, cvalue (EAppM (EZip xs) f)
  | CV_AppO : ∀ f xs, cvalue (EAppO (EObject f) xs)
  | CV_Pipe : ∀ c g, cvalue c → cvalue (EPipe c g)

/-- BladeSurface.v `value`. -/
inductive value : expr → Prop
  | V_Arr : ∀ s k, value (EArr s k)
  | V_Method : ∀ xs, value (EMethod xs)
  | V_Zip : ∀ xs, value (EZip xs)
  | V_Object : ∀ f, value (EObject f)
  | V_Comp : ∀ c, cvalue c → value c

/-- BladeSurface.v `step`. -/
inductive step (rho : venv) : expr → expr → Prop
  | S_Var : ∀ x A, lookup x rho = some A → step rho (EVar x) (EArr A.1 A.2)
  | S_AppM : ∀ xs f l, bind_arrs rho xs = some l →
      step rho (ECompute (EAppM (EMethod xs) f))
        (EArr (out_shape f.k_comm (shapes_of l)) (apply_kernel f l))
  | S_AppZ : ∀ xs f l, bind_arrs rho xs = some l →
      step rho (ECompute (EAppM (EZip xs) f)) (EArr (zshape l) (apply_zip f l))
  | S_AppO : ∀ f xs l, bind_arrs rho xs = some l →
      step rho (ECompute (EAppO (EObject f) xs))
        (EArr (out_shape f.k_comm (shapes_of l)) (apply_kernel f l))
  | S_ComputePipe : ∀ c g, step rho (ECompute (EPipe c g)) (EPipe (ECompute c) g)
  | S_Compute : ∀ c c', step rho c c' → step rho (ECompute c) (ECompute c')
  | S_PipeA : ∀ s k g, step rho (EPipe (EArr s k) g) (EArr s fun t => g (k t))
  | S_Pipe : ∀ e e' g, step rho e e' → step rho (EPipe e g) (EPipe e' g)

/-- BladeSurface.v `canon_loop`. -/
theorem canon_loop (G : tenv) (L : expr) (b : List (ℕ × Blade.DMWF.Shape))
    (h : has_ty G L (TLoop b)) : ∃ xs, L = EMethod xs := by
  cases h
  exact ⟨_, rfl⟩

/-- BladeSurface.v `canon_zip`. -/
theorem canon_zip (G : tenv) (L : expr) (s : Blade.DMWF.Shape) (n : ℕ)
    (h : has_ty G L (TZipLoop s n)) : ∃ xs, L = EZip xs := by
  cases h
  exact ⟨_, rfl⟩

/-- BladeSurface.v `canon_obj`. -/
theorem canon_obj (G : tenv) (O : expr) (f : kernel) (h : has_ty G O (TObj f)) :
    O = EObject f := by
  cases h
  rfl

/-- BladeSurface.v `ty_appM_method`. -/
theorem ty_appM_method (G : tenv) (xs : List ℕ) (f : kernel) (s : Blade.DMWF.Shape)
    (h : has_ty G (EAppM (EMethod xs) f) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ kwf f ∧ f.k_arity = b.length ∧
      s = out_shape f.k_comm b := by
  cases h with
  | T_AppM _ b _ h1 h2 h3 =>
    cases h1 with
    | T_Method _ _ hb => exact ⟨b, hb, h2, h3, rfl⟩
  | T_AppZ _ _ _ _ h1 => cases h1

/-- BladeSurface.v `ty_appM_zip`. -/
theorem ty_appM_zip (G : tenv) (xs : List ℕ) (f : kernel) (s : Blade.DMWF.Shape)
    (h : has_ty G (EAppM (EZip xs) f) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ b ≠ [] ∧ all_shape s b ∧ kwf f ∧ f.k_arity = b.length := by
  cases h with
  | T_AppM _ _ _ h1 => cases h1
  | T_AppZ _ _ n _ h1 h2 h3 =>
    cases h1 with
    | T_Zip _ b _ hb hne hall => exact ⟨b, hb, hne, hall, h2, h3⟩

/-- BladeSurface.v `ty_appO`. -/
theorem ty_appO (G : tenv) (f : kernel) (xs : List ℕ) (s : Blade.DMWF.Shape)
    (h : has_ty G (EAppO (EObject f) xs) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ kwf f ∧ f.k_arity = b.length ∧
      s = out_shape f.k_comm b := by
  cases h with
  | T_AppO _ _ _ b h1 h2 h3 =>
    cases h1 with
    | T_Object _ hf => exact ⟨b, h2, hf, h3, rfl⟩

/-- BladeSurface.v `cvalue_ty`. -/
theorem cvalue_ty (G : tenv) (c : expr) (t : ty) (hc : cvalue c) (ht : has_ty G c t) :
    ∃ s, t = TComp s := by
  induction hc generalizing t with
  | CV_AppM xs f => cases ht <;> exact ⟨_, rfl⟩
  | CV_AppZ xs f => cases ht <;> exact ⟨_, rfl⟩
  | CV_AppO f xs => cases ht; exact ⟨_, rfl⟩
  | CV_Pipe c g _ ih =>
    cases ht with
    | T_PipeC _ _ s _ => exact ⟨s, rfl⟩
    | T_PipeA _ _ s h =>
      obtain ⟨s', e⟩ := ih _ h
      cases e

/-- BladeSurface.v `value_arr`. -/
theorem value_arr (G : tenv) (e : expr) (s : Blade.DMWF.Shape) (hv : value e)
    (ht : has_ty G e (TArr s)) : ∃ k, e = EArr s k := by
  cases hv with
  | V_Arr s' k => cases ht; exact ⟨k, rfl⟩
  | V_Method xs => cases ht
  | V_Zip xs => cases ht
  | V_Object f => cases ht
  | V_Comp _ hc =>
    obtain ⟨s', e⟩ := cvalue_ty G e _ hc ht
    cases e

/-- BladeSurface.v `value_comp`. -/
theorem value_comp (G : tenv) (e : expr) (s : Blade.DMWF.Shape) (hv : value e)
    (ht : has_ty G e (TComp s)) : cvalue e := by
  cases hv with
  | V_Arr s' k => cases ht
  | V_Method xs => cases ht
  | V_Zip xs => cases ht
  | V_Object f => cases ht
  | V_Comp _ hc => exact hc

/-- BladeSurface.v `bind_arrs_some`. -/
theorem bind_arrs_some (G : tenv) (rho : venv) (xs : List ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (hok : env_ok G rho) (hb : bind_names G xs = some b) : ∃ l, bind_arrs rho xs = some l :=
  ⟨_, bind_arrs_as_of G rho xs b hok hb⟩

/-- BladeSurface.v `progress`. -/
theorem progress (G : tenv) (rho : venv) (e : expr) (t : ty) (hok : env_ok G rho)
    (ht : has_ty G e t) : value e ∨ ∃ e', step rho e e' := by
  induction ht with
  | T_Arr s k => exact .inl (.V_Arr s k)
  | T_Var x s h =>
    obtain ⟨k, hk⟩ := hok x s h
    exact .inr ⟨_, .S_Var x (s, k) hk⟩
  | T_Method xs b _ => exact .inl (.V_Method xs)
  | T_Zip xs b s _ _ _ => exact .inl (.V_Zip xs)
  | T_Object f _ => exact .inl (.V_Object f)
  | T_AppM L b f h _ _ _ =>
    obtain ⟨xs, rfl⟩ := canon_loop G L b h
    exact .inl (.V_Comp _ (.CV_AppM xs f))
  | T_AppZ L s n f h _ _ _ =>
    obtain ⟨xs, rfl⟩ := canon_zip G L s n h
    exact .inl (.V_Comp _ (.CV_AppZ xs f))
  | T_AppO O f xs b h _ _ _ =>
    rw [canon_obj G O f h]
    exact .inl (.V_Comp _ (.CV_AppO f xs))
  | T_Compute c s h ih =>
    right
    rcases ih with hv | ⟨c', hs⟩
    · cases value_comp G c s hv h with
      | CV_AppM xs f =>
        obtain ⟨b, hb, _⟩ := ty_appM_method _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppM xs f l hl⟩
      | CV_AppZ xs f =>
        obtain ⟨b, hb, _⟩ := ty_appM_zip _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppZ xs f l hl⟩
      | CV_AppO f xs =>
        obtain ⟨b, hb, _⟩ := ty_appO _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppO f xs l hl⟩
      | CV_Pipe c g _ => exact ⟨_, .S_ComputePipe c g⟩
    · exact ⟨_, .S_Compute c c' hs⟩
  | T_PipeC c g s h ih =>
    rcases ih with hv | ⟨c', hs⟩
    · exact .inl (.V_Comp _ (.CV_Pipe c g (value_comp G c s hv h)))
    · exact .inr ⟨_, .S_Pipe c c' g hs⟩
  | T_PipeA e g s h ih =>
    right
    rcases ih with hv | ⟨e', hs⟩
    · obtain ⟨k, rfl⟩ := value_arr G e s hv h
      exact ⟨_, .S_PipeA s k g⟩
    · exact ⟨_, .S_Pipe e e' g hs⟩

/-- BladeSurface.v `bind_arrs_shapes`. -/
theorem bind_arrs_shapes (G : tenv) (rho : venv) (xs : List ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (l : List (ℕ × Arr ℕ)) (hok : env_ok G rho)
    (hb : bind_names G xs = some b) (hl : bind_arrs rho xs = some l) : shapes_of l = b := by
  rw [bind_arrs_as_of G rho xs b hok hb, Option.some.injEq] at hl
  subst hl
  exact shapes_of_as_of _ _ (binding_shapes G rho xs b hok hb)

/-- BladeSurface.v `zshape_of`. -/
theorem zshape_of (l : List (ℕ × Arr ℕ)) (s : Blade.DMWF.Shape) (hne : shapes_of l ≠ [])
    (hall : all_shape s (shapes_of l)) : zshape l = s := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p l => exact hall (p.1, p.2.1) (by simp [shapes_of])

/-- BladeSurface.v `preservation`. -/
theorem preservation (G : tenv) (rho : venv) (e e' : expr) (t : ty) (hok : env_ok G rho)
    (ht : has_ty G e t) (hs : step rho e e') : has_ty G e' t := by
  induction hs generalizing t with
  | S_Var x A h =>
    cases ht with
    | T_Var _ s hl =>
      obtain ⟨k, hk⟩ := hok x s hl
      rw [h, Option.some.injEq] at hk
      subst hk
      exact .T_Arr s k
  | S_AppM xs f l h =>
    cases ht with
    | T_Compute _ s h' =>
      obtain ⟨b, hb, _, _, rfl⟩ := ty_appM_method _ _ _ _ h'
      rw [bind_arrs_shapes G rho xs b l hok hb h]
      exact .T_Arr _ _
  | S_AppZ xs f l h =>
    cases ht with
    | T_Compute _ s h' =>
      obtain ⟨b, hb, hne, hall, _, _⟩ := ty_appM_zip _ _ _ _ h'
      have e := bind_arrs_shapes G rho xs b l hok hb h
      rw [zshape_of l s (by rwa [e]) (by rwa [e])]
      exact .T_Arr _ _
  | S_AppO f xs l h =>
    cases ht with
    | T_Compute _ s h' =>
      obtain ⟨b, hb, _, _, rfl⟩ := ty_appO _ _ _ _ h'
      rw [bind_arrs_shapes G rho xs b l hok hb h]
      exact .T_Arr _ _
  | S_ComputePipe c g =>
    cases ht with
    | T_Compute _ s h' =>
      cases h' with
      | T_PipeC _ _ _ h' => exact .T_PipeA _ g s (.T_Compute c s h')
  | S_Compute c c' _ ih =>
    cases ht with
    | T_Compute _ s h' => exact .T_Compute c' s (ih _ h')
  | S_PipeA s k g =>
    cases ht with
    | T_PipeC _ _ _ h' => cases h'
    | T_PipeA _ _ _ h' =>
      cases h'
      exact .T_Arr s _
  | S_Pipe e e' g _ ih =>
    cases ht with
    | T_PipeC _ _ s h' => exact .T_PipeC e' g s (ih _ h')
    | T_PipeA _ _ s h' => exact .T_PipeA e' g s (ih _ h')

/-- BladeSurface.v `size`. -/
def size : expr → ℕ
  | EArr _ _ => 0
  | EVar _ => 1
  | EMethod _ => 0
  | EZip _ => 0
  | EObject _ => 0
  | EAppM L _ => size L + 1
  | EAppO Ob _ => size Ob + 1
  | ECompute c => 2 * size c + 1
  | EPipe e _ => size e + 1

/-- BladeSurface.v `step_size`. -/
theorem step_size (rho : venv) (e e' : expr) (h : step rho e e') : size e' < size e := by
  induction h <;> simp only [size] <;> omega

/-- BladeSurface.v `star`. -/
inductive star (rho : venv) : expr → expr → Prop
  | star_refl : ∀ e, star rho e e
  | star_step : ∀ e e' e'', step rho e e' → star rho e' e'' → star rho e e''

/-- BladeSurface.v `star_preservation`. -/
theorem star_preservation (G : tenv) (rho : venv) (e e' : expr) (t : ty) (hok : env_ok G rho)
    (ht : has_ty G e t) (hs : star rho e e') : has_ty G e' t := by
  induction hs with
  | star_refl e => exact ht
  | star_step e e' _ h _ ih => exact ih (preservation G rho e e' t hok ht h)

/-- BladeSurface.v `normalizes`. -/
theorem normalizes (G : tenv) (rho : venv) (e : expr) (t : ty) (hok : env_ok G rho)
    (ht : has_ty G e t) : ∃ v, star rho e v ∧ value v := by
  induction hn : size e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rcases progress G rho e t hok ht with hv | ⟨e', hs⟩
    · exact ⟨e, .star_refl e, hv⟩
    · obtain ⟨v, h1, h2⟩ := ih (size e') (hn ▸ step_size rho e e' hs) e'
        (preservation G rho e e' t hok ht hs) rfl
      exact ⟨v, .star_step e e' v hs h1, h2⟩

/-! ## Part E. Denotation into the one object -/

/-- BladeSurface.v `den`. -/
def den (rho : venv) : expr → Arr ℕ
  | EArr s k => (s, k)
  | EVar x => rd rho x
  | EAppM (EMethod xs) f =>
    match bind_arrs rho xs with
    | some l => (out_shape f.k_comm (shapes_of l), apply_kernel f l)
    | none => dflt
  | EAppM (EZip xs) f =>
    match bind_arrs rho xs with
    | some l => (zshape l, apply_zip f l)
    | none => dflt
  | EAppO (EObject f) xs =>
    match bind_arrs rho xs with
    | some l => (out_shape f.k_comm (shapes_of l), apply_kernel f l)
    | none => dflt
  | ECompute c => den rho c
  | EPipe e g => pipe (den rho e) g
  | _ => dflt

/-- BladeSurface.v `step_den`: every step preserves the denotation on the nose. -/
theorem step_den (rho : venv) (e e' : expr) (h : step rho e e') : den rho e = den rho e' := by
  induction h with
  | S_Var x A h => exact rd_some rho x A h
  | S_AppM xs f l h => simp only [den, h]
  | S_AppZ xs f l h => simp only [den, h]
  | S_AppO f xs l h => simp only [den, h]
  | S_ComputePipe c g => simp only [den]
  | S_Compute c c' _ ih => simp only [den, ih]
  | S_PipeA s k g => simp only [den, pipe]
  | S_Pipe e e' g _ ih => simp only [den, ih]

/-- BladeSurface.v `star_den`. -/
theorem star_den (rho : venv) (e e' : expr) (h : star rho e e') : den rho e = den rho e' := by
  induction h with
  | star_refl e => rfl
  | star_step e e' _ h _ ih => rw [step_den rho e e' h, ih]

/-- BladeSurface.v `eval_sound`: every well-typed array term evaluates to an `EArr` carrying its
denotation. -/
theorem eval_sound (G : tenv) (rho : venv) (e : expr) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty G e (TArr s)) :
    ∃ k, star rho e (EArr s k) ∧ den rho e = (s, k) := by
  obtain ⟨v, hst, hv⟩ := normalizes G rho e _ hok ht
  obtain ⟨k, rfl⟩ := value_arr G v s hv (star_preservation G rho e v _ hok ht hst)
  exact ⟨k, hst, by rw [star_den rho e _ hst, den]⟩

/-- BladeSurface.v `eval_veval`. -/
theorem eval_veval (G : tenv) (rho : venv) (e : expr) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty G e (TArr s)) :
    ∃ k, star rho e (EArr s k) ∧ veval (den rho e) = (enumShape s).map k := by
  obtain ⟨k, hst, hd⟩ := eval_sound G rho e s hok ht
  exact ⟨k, hst, by rw [hd, veval]⟩

/-! ## Part F. The quotient, as a theorem about typing derivations -/

/-- BladeSurface.v `enumShape_repeat1`: the enumeration of `m` copies of a rank-1 record is the
dense box. -/
theorem enumShape_repeat1 (c : IxRec) (m : ℕ) (t : List ℕ) (hr : c.ix_r = 1) :
    t ∈ enumShape (List.replicate m c) ↔ dense_tuple m c.ix_l c.ix_u t := by
  have h : ∀ m, enumShape (List.replicate m c) = box m c.ix_l c.ix_u := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ, enumShape, ih, enumIx, hr, enum1_singletons, box,
        List.flatMap_map]
      rfl
  rw [h, box_spec]

/-- BladeSurface.v `vals_repeat1`. -/
theorem vals_repeat1 (x : ℕ) (A : Arr ℕ) (m : ℕ) (t : List ℕ) (hw : swidth A.1 = 1)
    (hl : t.length = m) : vals (List.replicate m (x, A)) t = t.map fun i => A.2 [i] := by
  induction m generalizing t with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl]
    rfl
  | succ m ih =>
    cases t with
    | nil => simp at hl
    | cons i t =>
      rw [List.replicate_succ, vals, hw]
      exact congrArg (A.2 [i] :: ·) (ih t (by simpa using hl))

/-- BladeSurface.v `widths_as_of`. -/
theorem widths_as_of (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (h : ∀ x s, (x, s) ∈ b → (ro x).1 = s) : widths (as_of ro b) = swidth (dense_shape b) := by
  rw [dense_shape, swidth_concat_map, widths, as_of, List.map_map]
  congr 1
  exact List.map_congr_left fun p hp => congrArg swidth (h p.1 p.2 hp)

/-- BladeSurface.v `as_of_expand`. -/
theorem as_of_expand (ro : ℕ → Arr ℕ) (g : grp) :
    as_of ro (expand g) = List.replicate g.g_mult (g.g_name, ro g.g_name) := by
  rw [as_of, expand, List.map_replicate]

/-- BladeSurface.v `group_quotient`. -/
theorem group_quotient (comm : Bool) (ro : ℕ → Arr ℕ) (g : grp) (t1 : List ℕ)
    (hro : (ro g.g_name).1 = g.g_shape) (ht1 : t1 ∈ enumShape (dshape g)) :
    shape_dense (group_shape comm g) t1 ∧
      (vals (as_of ro (expand g)) t1).Perm
        (vals (as_of ro (expand g)) (scanon (group_shape comm g) t1)) := by
  cases e : grouped comm g with
  | true =>
    obtain ⟨_, c, hs, hr⟩ := grouped_true comm g e
    rw [group_shape_grouped comm g c e hs]
    rw [dshape, hs, List.flatten_replicate_singleton, enumShape_repeat1 c _ _ hr] at ht1
    have hl := ht1.1
    constructor
    · rw [shape_dense, List.take_of_length_le hl.le, List.drop_eq_nil_iff.mpr hl.le]
      exact ⟨ht1, rfl⟩
    · have hw : swidth (ro g.g_name).1 = 1 := by
        rw [hro, hs]
        simp [swidth, hr]
      rw [scanon, List.take_of_length_le hl.le, scanon, List.append_nil, as_of_expand,
        vals_repeat1 _ _ _ _ hw hl, vals_repeat1 _ _ _ _ hw (by rw [isort_length, hl])]
      exact (isort_perm t1).map _
  | false =>
    rw [group_shape_ungrouped comm g e, scanon_fixes _ _ ht1]
    exact ⟨enumShape_shape_dense _ _ ht1, List.Perm.refl _⟩

/-- BladeSurface.v `scanon_app`. -/
theorem scanon_app (s1 s2 : Blade.DMWF.Shape) (t1 t2 : List ℕ) (hw : swidth s1 = t1.length) :
    scanon (s1 ++ s2) (t1 ++ t2) = scanon s1 t1 ++ scanon s2 t2 := by
  induction s1 generalizing t1 with
  | nil =>
    have : t1 = [] := List.length_eq_zero_iff.mp hw.symm
    subst this
    rfl
  | cons c s1 ih =>
    have hw' : c.ix_r + swidth s1 = t1.length := hw
    rw [List.cons_append, scanon, scanon, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), ih _ (by rw [List.length_drop]; omega),
      List.append_assoc]

/-- BladeSurface.v `shape_dense_app`. -/
theorem shape_dense_app (s1 s2 : Blade.DMWF.Shape) (t1 t2 : List ℕ)
    (hw : swidth s1 = t1.length) (h1 : shape_dense s1 t1) (h2 : shape_dense s2 t2) :
    shape_dense (s1 ++ s2) (t1 ++ t2) := by
  induction s1 generalizing t1 with
  | nil =>
    have : t1 = [] := h1
    subst this
    exact h2
  | cons c s1 ih =>
    have hw' : c.ix_r + swidth s1 = t1.length := hw
    rw [List.cons_append, shape_dense, List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega)]
    exact ⟨h1.1, ih _ (by rw [List.length_drop]; omega) h1.2⟩

/-- BladeSurface.v `scanon_length`. -/
theorem scanon_length (s : Blade.DMWF.Shape) (t : List ℕ) (hd : shape_dense s t) :
    (scanon s t).length = swidth s :=
  enumShape_tuple_length _ _ (scanon_in_shape s t hd)

/-- BladeSurface.v `shape_dense_length`. -/
theorem shape_dense_length (s : Blade.DMWF.Shape) (t : List ℕ) (h : shape_dense s t) :
    t.length = swidth s := by
  induction s generalizing t with
  | nil =>
    have : t = [] := h
    rw [this]
    rfl
  | cons c s ih =>
    change t.length = c.ix_r + swidth s
    rw [← ih _ h.2, ← h.1.1, ← List.length_append, h.1.1, List.take_append_drop]

/-- BladeSurface.v `widths_app`. -/
theorem widths_app (l1 l2 : List (ℕ × Arr ℕ)) : widths (l1 ++ l2) = widths l1 + widths l2 := by
  rw [widths, List.map_append, lsum, List.sum_append]
  rfl

/-- BladeSurface.v `groups_quotient`. -/
theorem groups_quotient (comm : Bool) (ro : ℕ → Arr ℕ) (gs : List grp) (t : List ℕ)
    (hro : ∀ g, g ∈ gs → (ro g.g_name).1 = g.g_shape)
    (ht : t ∈ enumShape (gs.map dshape).flatten) :
    shape_dense (gs.map (group_shape comm)).flatten t ∧
      (vals (as_of ro (gs.map expand).flatten) t).Perm
        (vals (as_of ro (gs.map expand).flatten)
          (scanon (gs.map (group_shape comm)).flatten t)) := by
  induction gs generalizing t with
  | nil => exact ⟨List.mem_singleton.mp ht, List.Perm.refl _⟩
  | cons g gs ih =>
    rw [List.map_cons, List.flatten_cons] at ht
    obtain ⟨t1, t2, h1, h2, rfl⟩ := (in_enumShape_app _ _ _).mp ht
    have hg := hro g (by simp)
    obtain ⟨hd1, hp1⟩ := group_quotient comm ro g t1 hg h1
    obtain ⟨hd2, hp2⟩ := ih t2 (fun g' hg' => hro g' (by simp [hg'])) h2
    have l1 := enumShape_tuple_length _ _ h1
    have w1 : swidth (group_shape comm g) = t1.length := by rw [swidth_group_shape, l1]
    have wv : widths (as_of ro (expand g)) = t1.length := by
      rw [widths_as_of, l1, dense_shape, expand, List.map_replicate]
      · rfl
      · intro x s hin
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.eq_of_mem_replicate hin)
        exact hg
    simp only [List.map_cons, List.flatten_cons]
    refine ⟨shape_dense_app _ _ _ _ w1 hd1 hd2, ?_⟩
    have ha : ∀ b b' : List (ℕ × Blade.DMWF.Shape),
        as_of ro (b ++ b') = as_of ro b ++ as_of ro b' := fun b b' => List.map_append
    rw [scanon_app _ _ _ _ w1, ha, vals_app _ _ _ _ wv,
      vals_app _ _ _ _ (by rw [wv, scanon_length _ _ hd1, w1])]
    exact hp1.append hp2

/-- BladeSurface.v `apply_kernel_canon`: the licence discharges the kernel. -/
theorem apply_kernel_canon (f : kernel) (ro : ℕ → Arr ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (t : List ℕ) (hwf : kwf f) (har : f.k_arity = b.length)
    (hro : ∀ x s, (x, s) ∈ b → (ro x).1 = s) (ht : t ∈ enumShape (dense_shape b)) :
    shape_dense (out_shape f.k_comm b) t ∧
      apply_kernel f (as_of ro b) (scanon (out_shape f.k_comm b) t) =
        apply_kernel f (as_of ro b) t := by
  cases ec : f.k_comm with
  | false =>
    rw [comm_license_needed, scanon_fixes _ _ ht]
    exact ⟨enumShape_shape_dense _ _ ht, rfl⟩
  | true =>
    have ht' := ht
    rw [dense_shape_groups] at ht'
    have hro' : ∀ g, g ∈ rle b → (ro g.g_name).1 = g.g_shape := by
      intro g hg
      refine hro _ _ ?_
      rw [← rle_expand b]
      exact List.mem_flatten.mpr ⟨expand g, List.mem_map_of_mem hg,
        List.mem_replicate.mpr ⟨rle_mult_pos b g hg, rfl⟩⟩
    obtain ⟨hd, hp⟩ := groups_quotient true ro (rle b) t hro' ht'
    rw [rle_expand] at hp
    refine ⟨hd, ?_⟩
    have hlen : ∀ c, (vals (as_of ro b) c).length = f.k_arity := by
      intro c
      rw [vals_length, as_of, List.length_map, har]
    refine Ksym_Kcls f.k_arity f.k_body (kwf_Ksym f hwf ec) _ _ ?_
    unfold scls tab
    rw [tab_nth_r _ _ _ (hlen _), tab_nth_r _ _ _ (hlen _)]
    exact isort_respects _ _ hp.symm

/-- BladeSurface.v `typed_app_is_quotient`: for a well-typed application the typed output is the
quotient. Its shape is `out_shape`; reading it canonically at any cell of the dense output gives
the dense kernel value; and it holds one cell per orbit, which is what the object's program asks. -/
theorem typed_app_is_quotient (G : tenv) (rho : venv) (xs : List ℕ) (f : kernel)
    (s' : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty G (EAppM (EMethod xs) f) (TComp s')) :
    ∃ b, bind_names G xs = some b ∧ s' = out_shape f.k_comm b ∧
      (den rho (EAppM (EMethod xs) f)).1 = s' ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense s' t ∧
          qread (den rho (EAppM (EMethod xs) f)) t = (den rho (EAppM (EMethod xs) f)).2 t) ∧
      (∀ k : List ℕ → ℕ, (trace (object_prog s') k).length = shapeCard s') := by
  obtain ⟨b, hb, hwf, har, rfl⟩ := ty_appM_method _ _ _ _ ht
  have hsh := binding_shapes G rho xs b hok hb
  have hden : den rho (EAppM (EMethod xs) f) =
      (out_shape f.k_comm b, apply_kernel f (as_of (rd rho) b)) := by
    simp only [den, bind_arrs_as_of G rho xs b hok hb, shapes_of_as_of _ _ hsh]
  rw [hden]
  exact ⟨b, hb, rfl, rfl, fun t ht' => apply_kernel_canon f (rd rho) b t hwf har hsh ht',
    fun k => object_work _ k⟩

/-- BladeSurface.v `covariance_shape`: `method_for(A, A) <@> f` with `f` comm and `A` over
`Idx<n>` is typed at `SymIdx<2, n>`. -/
theorem covariance_shape (x n : ℕ) :
    out_shape true [(x, [⟨1, 0, n⟩]), (x, [⟨1, 0, n⟩])] = [⟨2, 0, n⟩] ∧
      shapeCard [⟨2, 0, n⟩] = C (n + 1) 2 := by
  constructor
  · simp [out_shape, rle, group_shape, grouped]
  · rw [shapeCard_binom]
    simp

/-- BladeSurface.v `covariance_cells_5`. -/
theorem covariance_cells_5 : shapeCard [⟨2, 0, 5⟩] = 15 := by decide

/-- BladeSurface.v `aba_unlicensed`: `(A, B, A)` licenses nothing. -/
theorem aba_unlicensed (n : ℕ) :
    out_shape true [(0, [⟨1, 0, n⟩]), (1, [⟨1, 0, n⟩]), (0, [⟨1, 0, n⟩])] =
      [⟨1, 0, n⟩, ⟨1, 0, n⟩, ⟨1, 0, n⟩] := rfl

/-- BladeSurface.v `dense_shape_all`. -/
theorem dense_shape_all (b : List (ℕ × Blade.DMWF.Shape)) (s : Blade.DMWF.Shape)
    (hall : all_shape s b) : swidth (dense_shape b) = b.length * swidth s := by
  rw [dense_shape, show b.map Prod.snd = List.replicate b.length s from
    List.eq_replicate_iff.mpr ⟨List.length_map _, fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hall p hp⟩, swidth_concat_repeat]

/-- BladeSurface.v `method_vs_zip_rank`: the outer product and co-iteration of the same operands
have different output ranks. -/
theorem method_vs_zip_rank (comm : Bool) (b : List (ℕ × Blade.DMWF.Shape))
    (s : Blade.DMWF.Shape) (hn : 2 ≤ b.length) (hw : 1 ≤ swidth s) (hall : all_shape s b) :
    swidth (out_shape comm b) ≠ swidth s := by
  rw [swidth_out_shape, dense_shape_all b s hall]
  have := Nat.mul_le_mul_right (swidth s) hn
  omega

/-! ## Part G. The free-model bridge: deduction is a licence source -/

/-- BladeSurface.v `leaf_in`. -/
def leaf_in (i : ℕ) : tm → Prop
  | Leaf j => i = j
  | App1 _ t1 => leaf_in i t1
  | App2 _ t1 t2 => leaf_in i t1 ∨ leaf_in i t2

/-- BladeSurface.v `eval_local`. -/
theorem eval_local (leaf leaf' : ℕ → ℕ) (k : qry → ℕ) (t : tm)
    (h : ∀ i, leaf_in i t → leaf i = leaf' i) : eval leaf k t = eval leaf' k t := by
  induction t with
  | Leaf j => exact h j rfl
  | App1 s t1 ih1 => rw [eval, eval, ih1 h]
  | App2 s t1 t2 ih1 ih2 =>
    rw [eval, eval, ih1 fun i hi => h i (.inl hi), ih2 fun i hi => h i (.inr hi)]

/-- BladeSurface.v `perm_pair_2`: a permutation of two positions is the identity or the swap. -/
theorem perm_pair_2 (s s' : ℕ → ℕ) (h : perm_pair 2 s s') :
    (s 0 = 0 ∧ s 1 = 1) ∨ (s 0 = 1 ∧ s 1 = 0) := by
  obtain ⟨hs, _, hi, _⟩ := h
  have h0 := hs 0 (by omega)
  have h1 := hs 1 (by omega)
  have i0 := hi 0 (by omega)
  have i1 := hi 1 (by omega)
  have hne : s 0 ≠ s 1 := by
    intro e
    rw [e, i1] at i0
    omega
  omega

/-- BladeSurface.v `term_kernel`. -/
def term_kernel (k : qry → ℕ) (t : tm) : kernel := ⟨2, fun v => eval v k t, true⟩

/-- BladeSurface.v `deduced_comm_is_licence`: a binary kernel whose body equals its own swap
modulo the declared laws is a well-formed `comm` kernel. -/
theorem deduced_comm_is_licence (comm : ℕ → Bool) (k : qry → ℕ) (t : tm) (hk : Kc comm k)
    (hleaf : ∀ i, leaf_in i t → i < 2) (hteq : teq comm (ren (sw 0 1) t) t) :
    kwf (term_kernel k t) := by
  constructor
  · intro v v' h
    exact eval_local v v' k t fun i hi => h i (hleaf i hi)
  · intro _ s s' hp v
    change eval (fun p => v (s p)) k t = eval v k t
    rcases perm_pair_2 s s' hp with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · refine eval_local _ _ k t fun i hi => ?_
      have := hleaf i hi
      interval_cases i
      · rw [e0]
      · rw [e1]
    · rw [← teq_sound comm _ _ hteq v k hk, eval_ren]
      refine eval_local _ _ k t fun i hi => ?_
      have := hleaf i hi
      interval_cases i
      · rw [e0]
        rfl
      · rw [e1]
        rfl

end Blade.Surface
