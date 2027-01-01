module

public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Ring
public import BladeProofs.NumericContract
public import BladeProofs.DMWF
public import BladeProofs.Shape
public import BladeProofs.Compute
public import BladeProofs.Monad
public import BladeProofs.MixedRadix
public import BladeProofs.Lowering
public import BladeProofs.Completeness
public import BladeProofs.Optimal
public import BladeProofs.Object
public import BladeProofs.Surface

@[expose] public section

/-!
# BladeLicence.v: the licence is a declared value equivalence

The law class, the well-formedness premise, the typing relation and the quotient theorem of
`BladeSurface.v`, relative to a relation `R` on values. `R` equal to equality gives back the exact
theorems; a coarser `R` licenses reordering and re-bracketing a reduce.

Encoding: `fold_left op l a` is `l.foldl op a`; `concat` is `List.flatten`; `hd d l` is
`l.headD d`; `x mod 2` is `x % 2`; `Z.to_nat` is `Int.toNat` and `2 ^ p` for the integer
precision `p` is `2 ^ p.toNat`, as in `BladeProofs.NumericContract`. The variables of a Rocq
section are explicit arguments, and its hypotheses are arguments of the theorems that use them.
-/

namespace Blade.Licence

open Blade.DMWF Blade.Shape Blade.Compute Blade.Monad Blade.MixedRadix Blade.Lowering
  Blade.Completeness Blade.Optimal Blade.Object Blade.Surface
open Blade.NumericContract (rne fadd rne_exact rne_pow2 rne_tie rne_binade_even pow2_split pow2_gt)
open expr ty

/-! ## Part A. The parameterized licence -/

/-- BladeLicence.v `invariant_under_R`: `Blade.Lowering.invariant_under` with `R` for equality. -/
def invariant_under_R (R : ℕ → ℕ → Prop) (f : (ℕ → ℕ) → ℕ) (s : ℕ → ℕ) : Prop :=
  ∀ v : ℕ → ℕ, R (f fun p => v (s p)) (f v)

/-- BladeLicence.v `Ksym_R`. -/
def Ksym_R (R : ℕ → ℕ → Prop) (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  (∀ v v' : ℕ → ℕ, (∀ p, p < r → v p = v' p) → R (f v) (f v')) ∧
    (∀ s s', perm_pair r s s' → invariant_under_R R f s)

/-- BladeLicence.v `Kcls_R`: constant up to `R` on classes. -/
def Kcls_R (R : ℕ → ℕ → Prop) (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Prop :=
  ∀ v v', scls r v = scls r v' → R (f v) (f v')

/-- BladeLicence.v `Kcls_R_Ksym_R`. -/
theorem Kcls_R_Ksym_R (R : ℕ → ℕ → Prop) (r : ℕ) (f : (ℕ → ℕ) → ℕ) (h : Kcls_R R r f) :
    Ksym_R R r f :=
  ⟨fun v v' hv => h v v' (scls_local r v v' hv), fun s s' hp v => h _ _ (scls_perm r s s' hp v)⟩

/-- BladeLicence.v `Ksym_R_Kcls_R`: the two `R`-steps chain by transitivity. -/
theorem Ksym_R_Kcls_R (R : ℕ → ℕ → Prop) (R_trans : ∀ x y z, R x y → R y z → R x z) (r : ℕ)
    (f : (ℕ → ℕ) → ℕ) (h : Ksym_R R r f) : Kcls_R R r f := by
  obtain ⟨hloc, hinv⟩ := h
  intro v v' e
  obtain ⟨g, g', hg, hgv⟩ := perm_pair_of_perm r v v' (perm_of_isort_eq _ _ e)
  exact R_trans _ _ _ (hloc v (fun p => v' (g p)) hgv) (hinv g g' hg v')

/-- BladeLicence.v `Ksym_R_iff_Kcls_R`. -/
theorem Ksym_R_iff_Kcls_R (R : ℕ → ℕ → Prop) (R_trans : ∀ x y z, R x y → R y z → R x z) (r : ℕ)
    (f : (ℕ → ℕ) → ℕ) : Ksym_R R r f ↔ Kcls_R R r f :=
  ⟨Ksym_R_Kcls_R R R_trans r f, Kcls_R_Ksym_R R r f⟩

/-- BladeLicence.v `Ksym_eq_iff`: at equality, `BladeOptimal.v`'s law class exactly. -/
theorem Ksym_eq_iff (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Ksym_R Eq r f ↔ Ksym r f := Iff.rfl

/-- BladeLicence.v `Kcls_eq_iff`. -/
theorem Kcls_eq_iff (r : ℕ) (f : (ℕ → ℕ) → ℕ) : Kcls_R Eq r f ↔ Kcls r f := Iff.rfl

/-! ## Part B. The surface calculus up to `R` -/

/-- BladeLicence.v `klocal_R`. -/
def klocal_R (R : ℕ → ℕ → Prop) (f : kernel) : Prop :=
  ∀ v v' : ℕ → ℕ, (∀ p, p < f.k_arity → v p = v' p) → R (f.k_body v) (f.k_body v')

/-- BladeLicence.v `kwf_R`: `comm` is a claim up to `R`. -/
def kwf_R (R : ℕ → ℕ → Prop) (f : kernel) : Prop :=
  klocal_R R f ∧
    (f.k_comm = true → ∀ s s', perm_pair f.k_arity s s' → invariant_under_R R f.k_body s)

/-- BladeLicence.v `kwf_R_Ksym_R`. -/
theorem kwf_R_Ksym_R (R : ℕ → ℕ → Prop) (f : kernel) (h : kwf_R R f) (e : f.k_comm = true) :
    Ksym_R R f.k_arity f.k_body := ⟨h.1, h.2 e⟩

/-- BladeLicence.v `kwf_kwf_R`: an exact licence is a licence up to any reflexive `R`. -/
theorem kwf_kwf_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (f : kernel) (h : kwf f) :
    kwf_R R f := by
  refine ⟨fun v v' hv => ?_, fun e s s' hp v => ?_⟩
  · rw [h.1 v v' hv]
    exact R_refl _
  · rw [h.2 e s s' hp v]
    exact R_refl _

/-- BladeLicence.v `apply_kernel_canon_R`: `Blade.Surface.apply_kernel_canon`, up to `R`. -/
theorem apply_kernel_canon_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (f : kernel) (ro : ℕ → Arr ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (t : List ℕ) (hwf : kwf_R R f)
    (har : f.k_arity = b.length) (hro : ∀ x s, (x, s) ∈ b → (ro x).1 = s)
    (ht : t ∈ enumShape (dense_shape b)) :
    shape_dense (out_shape f.k_comm b) t ∧
      R (apply_kernel f (as_of ro b) (scanon (out_shape f.k_comm b) t))
        (apply_kernel f (as_of ro b) t) := by
  cases ec : f.k_comm with
  | false =>
    rw [comm_license_needed, scanon_fixes _ _ ht]
    exact ⟨enumShape_shape_dense _ _ ht, R_refl _⟩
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
    refine Ksym_R_Kcls_R R R_trans f.k_arity f.k_body (kwf_R_Ksym_R R f hwf ec) _ _ ?_
    unfold scls tab
    rw [tab_nth_r _ _ _ (hlen _), tab_nth_r _ _ _ (hlen _)]
    exact isort_respects _ _ hp.symm

/-- BladeLicence.v `binding_app_is_quotient_R`: the quotient for a binding directly. -/
theorem binding_app_is_quotient_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (xs : List ℕ)
    (f : kernel) (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho)
    (hb : bind_names G xs = some b) (hwf : kwf_R R f) (har : f.k_arity = b.length) :
    (den rho (EAppM (EMethod xs) f)).1 = out_shape f.k_comm b ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense (out_shape f.k_comm b) t ∧
          R (qread (den rho (EAppM (EMethod xs) f)) t) ((den rho (EAppM (EMethod xs) f)).2 t)) ∧
      (∀ k : List ℕ → ℕ, (trace (object_prog (out_shape f.k_comm b)) k).length =
        shapeCard (out_shape f.k_comm b)) := by
  have hsh := binding_shapes G rho xs b hok hb
  have hden : den rho (EAppM (EMethod xs) f) =
      (out_shape f.k_comm b, apply_kernel f (as_of (rd rho) b)) := by
    simp only [den, bind_arrs_as_of G rho xs b hok hb, shapes_of_as_of _ _ hsh]
  rw [hden]
  exact ⟨rfl, fun t ht => apply_kernel_canon_R R R_refl R_trans f (rd rho) b t hwf har hsh ht,
    fun k => object_work _ k⟩

/-- `object_for(f) <@> (x1, ..., xn)` and `method_for(x1, ..., xn) <@> f` denote the same
array. -/
theorem den_appO (rho : venv) (xs : List ℕ) (f : kernel) :
    den rho (EAppO (EObject f) xs) = den rho (EAppM (EMethod xs) f) := by
  simp only [den]

/-- BladeLicence.v `binding_appO_is_quotient_R`. -/
theorem binding_appO_is_quotient_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (xs : List ℕ)
    (f : kernel) (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho)
    (hb : bind_names G xs = some b) (hwf : kwf_R R f) (har : f.k_arity = b.length) :
    (den rho (EAppO (EObject f) xs)).1 = out_shape f.k_comm b ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense (out_shape f.k_comm b) t ∧
          R (qread (den rho (EAppO (EObject f) xs)) t)
            ((den rho (EAppO (EObject f) xs)).2 t)) := by
  rw [den_appO]
  have h := binding_app_is_quotient_R R R_refl R_trans G rho xs f b hok hb hwf har
  exact ⟨h.1, h.2.1⟩

/-- BladeLicence.v `kwf_eq_iff`. -/
theorem kwf_eq_iff (f : kernel) : kwf_R Eq f ↔ kwf f := Iff.rfl

/-! ## Part B'. Typing up to `R` -/

/-- BladeLicence.v `has_ty_R`: `Blade.Surface.has_ty` with `kwf_R R` in the three kernel rules. -/
inductive has_ty_R (R : ℕ → ℕ → Prop) (G : tenv) : expr → ty → Prop
  | TR_Arr : ∀ s k, has_ty_R R G (EArr s k) (TArr s)
  | TR_Var : ∀ x s, lookup x G = some s → has_ty_R R G (EVar x) (TArr s)
  | TR_Method : ∀ xs b, bind_names G xs = some b → has_ty_R R G (EMethod xs) (TLoop b)
  | TR_Zip : ∀ xs b s, bind_names G xs = some b → b ≠ [] → all_shape s b →
      has_ty_R R G (EZip xs) (TZipLoop s b.length)
  | TR_Object : ∀ f, kwf_R R f → has_ty_R R G (EObject f) (TObj f)
  | TR_AppM : ∀ L b f, has_ty_R R G L (TLoop b) → kwf_R R f → f.k_arity = b.length →
      has_ty_R R G (EAppM L f) (TComp (out_shape f.k_comm b))
  | TR_AppZ : ∀ L s n f, has_ty_R R G L (TZipLoop s n) → kwf_R R f → f.k_arity = n →
      has_ty_R R G (EAppM L f) (TComp s)
  | TR_AppO : ∀ O f xs b, has_ty_R R G O (TObj f) → bind_names G xs = some b →
      f.k_arity = b.length → has_ty_R R G (EAppO O xs) (TComp (out_shape f.k_comm b))
  | TR_Compute : ∀ c s, has_ty_R R G c (TComp s) → has_ty_R R G (ECompute c) (TArr s)
  | TR_PipeC : ∀ c g s, has_ty_R R G c (TComp s) → has_ty_R R G (EPipe c g) (TComp s)
  | TR_PipeA : ∀ e g s, has_ty_R R G e (TArr s) → has_ty_R R G (EPipe e g) (TArr s)

/-- BladeLicence.v `has_ty_has_ty_R`: an exact derivation is a derivation up to every reflexive
`R`. -/
theorem has_ty_has_ty_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (G : tenv) (e : expr) (t : ty)
    (h : has_ty G e t) : has_ty_R R G e t := by
  induction h with
  | T_Arr s k => exact .TR_Arr s k
  | T_Var x s h => exact .TR_Var x s h
  | T_Method xs b h => exact .TR_Method xs b h
  | T_Zip xs b s h1 h2 h3 => exact .TR_Zip xs b s h1 h2 h3
  | T_Object f h => exact .TR_Object f (kwf_kwf_R R R_refl f h)
  | T_AppM L b f _ h2 h3 ih => exact .TR_AppM L b f ih (kwf_kwf_R R R_refl f h2) h3
  | T_AppZ L s n f _ h2 h3 ih => exact .TR_AppZ L s n f ih (kwf_kwf_R R R_refl f h2) h3
  | T_AppO O f xs b _ h2 h3 ih => exact .TR_AppO O f xs b ih h2 h3
  | T_Compute c s _ ih => exact .TR_Compute c s ih
  | T_PipeC c g s _ ih => exact .TR_PipeC c g s ih
  | T_PipeA e g s _ ih => exact .TR_PipeA e g s ih

/-- BladeLicence.v `has_ty_R_eq_iff`. -/
theorem has_ty_R_eq_iff (G : tenv) (e : expr) (t : ty) : has_ty_R Eq G e t ↔ has_ty G e t := by
  refine ⟨fun h => ?_, has_ty_has_ty_R Eq (fun _ => rfl) G e t⟩
  induction h with
  | TR_Arr s k => exact .T_Arr s k
  | TR_Var x s h => exact .T_Var x s h
  | TR_Method xs b h => exact .T_Method xs b h
  | TR_Zip xs b s h1 h2 h3 => exact .T_Zip xs b s h1 h2 h3
  | TR_Object f h => exact .T_Object f h
  | TR_AppM L b f _ h2 h3 ih => exact .T_AppM L b f ih h2 h3
  | TR_AppZ L s n f _ h2 h3 ih => exact .T_AppZ L s n f ih h2 h3
  | TR_AppO O f xs b _ h2 h3 ih => exact .T_AppO O f xs b ih h2 h3
  | TR_Compute c s _ ih => exact .T_Compute c s ih
  | TR_PipeC c g s _ ih => exact .T_PipeC c g s ih
  | TR_PipeA e g s _ ih => exact .T_PipeA e g s ih

/-- BladeLicence.v `canon_loop_R`. -/
theorem canon_loop_R (R : ℕ → ℕ → Prop) (G : tenv) (L : expr) (b : List (ℕ × Blade.DMWF.Shape))
    (h : has_ty_R R G L (TLoop b)) : ∃ xs, L = EMethod xs := by
  cases h
  exact ⟨_, rfl⟩

/-- BladeLicence.v `canon_zip_R`. -/
theorem canon_zip_R (R : ℕ → ℕ → Prop) (G : tenv) (L : expr) (s : Blade.DMWF.Shape) (n : ℕ)
    (h : has_ty_R R G L (TZipLoop s n)) : ∃ xs, L = EZip xs := by
  cases h
  exact ⟨_, rfl⟩

/-- BladeLicence.v `canon_obj_R`. -/
theorem canon_obj_R (R : ℕ → ℕ → Prop) (G : tenv) (O : expr) (f : kernel) (h : has_ty_R R G O
    (TObj f)) :
    O = EObject f := by
  cases h
  rfl

/-- BladeLicence.v `ty_appM_method_R`. -/
theorem ty_appM_method_R (R : ℕ → ℕ → Prop) (G : tenv) (xs : List ℕ) (f : kernel)
    (s : Blade.DMWF.Shape)
    (h : has_ty_R R G (EAppM (EMethod xs) f) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ kwf_R R f ∧ f.k_arity = b.length ∧
      s = out_shape f.k_comm b := by
  cases h with
  | TR_AppM _ b _ h1 h2 h3 =>
    cases h1 with
    | TR_Method _ _ hb => exact ⟨b, hb, h2, h3, rfl⟩
  | TR_AppZ _ _ _ _ h1 => cases h1

/-- BladeLicence.v `ty_appM_zip_R`. -/
theorem ty_appM_zip_R (R : ℕ → ℕ → Prop) (G : tenv) (xs : List ℕ) (f : kernel)
    (s : Blade.DMWF.Shape)
    (h : has_ty_R R G (EAppM (EZip xs) f) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ b ≠ [] ∧ all_shape s b ∧ kwf_R R f ∧ f.k_arity = b.length := by
  cases h with
  | TR_AppM _ _ _ h1 => cases h1
  | TR_AppZ _ _ n _ h1 h2 h3 =>
    cases h1 with
    | TR_Zip _ b _ hb hne hall => exact ⟨b, hb, hne, hall, h2, h3⟩

/-- BladeLicence.v `ty_appO_R`. -/
theorem ty_appO_R (R : ℕ → ℕ → Prop) (G : tenv) (f : kernel) (xs : List ℕ) (s : Blade.DMWF.Shape)
    (h : has_ty_R R G (EAppO (EObject f) xs) (TComp s)) :
    ∃ b, bind_names G xs = some b ∧ kwf_R R f ∧ f.k_arity = b.length ∧
      s = out_shape f.k_comm b := by
  cases h with
  | TR_AppO _ _ _ b h1 h2 h3 =>
    cases h1 with
    | TR_Object _ hf => exact ⟨b, h2, hf, h3, rfl⟩

/-- BladeLicence.v `cvalue_ty_R`. -/
theorem cvalue_ty_R (R : ℕ → ℕ → Prop) (G : tenv) (c : expr) (t : ty) (hc : cvalue c)
    (ht : has_ty_R R G c t) :
    ∃ s, t = TComp s := by
  induction hc generalizing t with
  | CV_AppM xs f => cases ht <;> exact ⟨_, rfl⟩
  | CV_AppZ xs f => cases ht <;> exact ⟨_, rfl⟩
  | CV_AppO f xs => cases ht; exact ⟨_, rfl⟩
  | CV_Pipe c g _ ih =>
    cases ht with
    | TR_PipeC _ _ s _ => exact ⟨s, rfl⟩
    | TR_PipeA _ _ s h =>
      obtain ⟨s', e⟩ := ih _ h
      cases e

/-- BladeLicence.v `value_arr_R`. -/
theorem value_arr_R (R : ℕ → ℕ → Prop) (G : tenv) (e : expr) (s : Blade.DMWF.Shape) (hv : value e)
    (ht : has_ty_R R G e (TArr s)) : ∃ k, e = EArr s k := by
  cases hv with
  | V_Arr s' k => cases ht; exact ⟨k, rfl⟩
  | V_Method xs => cases ht
  | V_Zip xs => cases ht
  | V_Object f => cases ht
  | V_Comp _ hc =>
    obtain ⟨s', e⟩ := cvalue_ty_R R G e _ hc ht
    cases e

/-- BladeLicence.v `value_comp_R`. -/
theorem value_comp_R (R : ℕ → ℕ → Prop) (G : tenv) (e : expr) (s : Blade.DMWF.Shape) (hv : value e)
    (ht : has_ty_R R G e (TComp s)) : cvalue e := by
  cases hv with
  | V_Arr s' k => cases ht
  | V_Method xs => cases ht
  | V_Zip xs => cases ht
  | V_Object f => cases ht
  | V_Comp _ hc => exact hc

/-- BladeLicence.v `progress_R`. -/
theorem progress_R (R : ℕ → ℕ → Prop) (G : tenv) (rho : venv) (e : expr) (t : ty)
    (hok : env_ok G rho)
    (ht : has_ty_R R G e t) : value e ∨ ∃ e', step rho e e' := by
  induction ht with
  | TR_Arr s k => exact .inl (.V_Arr s k)
  | TR_Var x s h =>
    obtain ⟨k, hk⟩ := hok x s h
    exact .inr ⟨_, .S_Var x (s, k) hk⟩
  | TR_Method xs b _ => exact .inl (.V_Method xs)
  | TR_Zip xs b s _ _ _ => exact .inl (.V_Zip xs)
  | TR_Object f _ => exact .inl (.V_Object f)
  | TR_AppM L b f h _ _ _ =>
    obtain ⟨xs, rfl⟩ := canon_loop_R R G L b h
    exact .inl (.V_Comp _ (.CV_AppM xs f))
  | TR_AppZ L s n f h _ _ _ =>
    obtain ⟨xs, rfl⟩ := canon_zip_R R G L s n h
    exact .inl (.V_Comp _ (.CV_AppZ xs f))
  | TR_AppO O f xs b h _ _ _ =>
    rw [canon_obj_R R G O f h]
    exact .inl (.V_Comp _ (.CV_AppO f xs))
  | TR_Compute c s h ih =>
    right
    rcases ih with hv | ⟨c', hs⟩
    · cases value_comp_R R G c s hv h with
      | CV_AppM xs f =>
        obtain ⟨b, hb, _⟩ := ty_appM_method_R R _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppM xs f l hl⟩
      | CV_AppZ xs f =>
        obtain ⟨b, hb, _⟩ := ty_appM_zip_R R _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppZ xs f l hl⟩
      | CV_AppO f xs =>
        obtain ⟨b, hb, _⟩ := ty_appO_R R _ _ _ _ h
        obtain ⟨l, hl⟩ := bind_arrs_some G rho xs b hok hb
        exact ⟨_, .S_AppO f xs l hl⟩
      | CV_Pipe c g _ => exact ⟨_, .S_ComputePipe c g⟩
    · exact ⟨_, .S_Compute c c' hs⟩
  | TR_PipeC c g s h ih =>
    rcases ih with hv | ⟨c', hs⟩
    · exact .inl (.V_Comp _ (.CV_Pipe c g (value_comp_R R G c s hv h)))
    · exact .inr ⟨_, .S_Pipe c c' g hs⟩
  | TR_PipeA e g s h ih =>
    right
    rcases ih with hv | ⟨e', hs⟩
    · obtain ⟨k, rfl⟩ := value_arr_R R G e s hv h
      exact ⟨_, .S_PipeA s k g⟩
    · exact ⟨_, .S_Pipe e e' g hs⟩

/-- BladeLicence.v `preservation_R`. -/
theorem preservation_R (R : ℕ → ℕ → Prop) (G : tenv) (rho : venv) (e e' : expr) (t : ty)
    (hok : env_ok G rho)
    (ht : has_ty_R R G e t) (hs : step rho e e') : has_ty_R R G e' t := by
  induction hs generalizing t with
  | S_Var x A h =>
    cases ht with
    | TR_Var _ s hl =>
      obtain ⟨k, hk⟩ := hok x s hl
      rw [h, Option.some.injEq] at hk
      subst hk
      exact .TR_Arr s k
  | S_AppM xs f l h =>
    cases ht with
    | TR_Compute _ s h' =>
      obtain ⟨b, hb, _, _, rfl⟩ := ty_appM_method_R R _ _ _ _ h'
      rw [bind_arrs_shapes G rho xs b l hok hb h]
      exact .TR_Arr _ _
  | S_AppZ xs f l h =>
    cases ht with
    | TR_Compute _ s h' =>
      obtain ⟨b, hb, hne, hall, _, _⟩ := ty_appM_zip_R R _ _ _ _ h'
      have e := bind_arrs_shapes G rho xs b l hok hb h
      rw [zshape_of l s (by rwa [e]) (by rwa [e])]
      exact .TR_Arr _ _
  | S_AppO f xs l h =>
    cases ht with
    | TR_Compute _ s h' =>
      obtain ⟨b, hb, _, _, rfl⟩ := ty_appO_R R _ _ _ _ h'
      rw [bind_arrs_shapes G rho xs b l hok hb h]
      exact .TR_Arr _ _
  | S_ComputePipe c g =>
    cases ht with
    | TR_Compute _ s h' =>
      cases h' with
      | TR_PipeC _ _ _ h' => exact .TR_PipeA _ g s (.TR_Compute c s h')
  | S_Compute c c' _ ih =>
    cases ht with
    | TR_Compute _ s h' => exact .TR_Compute c' s (ih _ h')
  | S_PipeA s k g =>
    cases ht with
    | TR_PipeC _ _ _ h' => cases h'
    | TR_PipeA _ _ _ h' =>
      cases h'
      exact .TR_Arr s _
  | S_Pipe e e' g _ ih =>
    cases ht with
    | TR_PipeC _ _ s h' => exact .TR_PipeC e' g s (ih _ h')
    | TR_PipeA _ _ s h' => exact .TR_PipeA e' g s (ih _ h')

/-- BladeLicence.v `star_preservation_R`. -/
theorem star_preservation_R (R : ℕ → ℕ → Prop) (G : tenv) (rho : venv) (e e' : expr) (t : ty)
    (hok : env_ok G rho)
    (ht : has_ty_R R G e t) (hs : star rho e e') : has_ty_R R G e' t := by
  induction hs with
  | star_refl e => exact ht
  | star_step e e' _ h _ ih => exact ih (preservation_R R G rho e e' t hok ht h)

/-- BladeLicence.v `normalizes_R`. -/
theorem normalizes_R (R : ℕ → ℕ → Prop) (G : tenv) (rho : venv) (e : expr) (t : ty)
    (hok : env_ok G rho)
    (ht : has_ty_R R G e t) : ∃ v, star rho e v ∧ value v := by
  induction hn : size e using Nat.strong_induction_on generalizing e with
  | _ n ih =>
    rcases progress_R R G rho e t hok ht with hv | ⟨e', hs⟩
    · exact ⟨e, .star_refl e, hv⟩
    · obtain ⟨v, h1, h2⟩ := ih (size e') (hn ▸ step_size rho e e' hs) e'
        (preservation_R R G rho e e' t hok ht hs) rfl
      exact ⟨v, .star_step e e' v hs h1, h2⟩

/-- BladeLicence.v `eval_sound_R`: every well-typed array term evaluates to an `EArr` carrying its
denotation. -/
theorem eval_sound_R (R : ℕ → ℕ → Prop) (G : tenv) (rho : venv) (e : expr) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty_R R G e (TArr s)) :
    ∃ k, star rho e (EArr s k) ∧ den rho e = (s, k) := by
  obtain ⟨v, hst, hv⟩ := normalizes_R R G rho e _ hok ht
  obtain ⟨k, rfl⟩ := value_arr_R R G v s hv (star_preservation_R R G rho e v _ hok ht hst)
  exact ⟨k, hst, by rw [star_den rho e _ hst, den]⟩

/-- BladeLicence.v `not_kwf_untypable`. -/
theorem not_kwf_untypable (f : kernel) (hn : ¬kwf f) (G : tenv) (L : expr) (t : ty) :
    ¬has_ty G (EAppM L f) t := by
  intro h
  cases h with
  | T_AppM _ _ _ _ h _ => exact hn h
  | T_AppZ _ _ _ _ _ h _ => exact hn h

/-- BladeLicence.v `typed_app_is_quotient_R`: `Blade.Surface.typed_app_is_quotient` with
`has_ty_R R` for `has_ty` and `R` for equality in the read. -/
theorem typed_app_is_quotient_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (xs : List ℕ)
    (f : kernel) (s' : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty_R R G (EAppM (EMethod xs) f) (TComp s')) :
    ∃ b, bind_names G xs = some b ∧ s' = out_shape f.k_comm b ∧
      (den rho (EAppM (EMethod xs) f)).1 = s' ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense s' t ∧
          R (qread (den rho (EAppM (EMethod xs) f)) t) ((den rho (EAppM (EMethod xs) f)).2 t)) ∧
      (∀ k : List ℕ → ℕ, (trace (object_prog s') k).length = shapeCard s') := by
  obtain ⟨b, hb, hwf, har, rfl⟩ := ty_appM_method_R R _ _ _ _ ht
  exact ⟨b, hb, rfl, binding_app_is_quotient_R R R_refl R_trans G rho xs f b hok hb hwf har⟩

/-- BladeLicence.v `typed_appO_is_quotient_R`. -/
theorem typed_appO_is_quotient_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (xs : List ℕ)
    (f : kernel) (s' : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty_R R G (EAppO (EObject f) xs) (TComp s')) :
    ∃ b, bind_names G xs = some b ∧ s' = out_shape f.k_comm b ∧
      (den rho (EAppO (EObject f) xs)).1 = s' ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense s' t ∧
          R (qread (den rho (EAppO (EObject f) xs)) t)
            ((den rho (EAppO (EObject f) xs)).2 t)) := by
  obtain ⟨b, hb, hwf, har, rfl⟩ := ty_appO_R R _ _ _ _ ht
  exact ⟨b, hb, rfl, binding_appO_is_quotient_R R R_refl R_trans G rho xs f b hok hb hwf har⟩

/-- BladeLicence.v `typed_app_is_quotient_any_R`: an exact derivation is a quotient up to every
declared preorder. -/
theorem typed_app_is_quotient_any_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (xs : List ℕ)
    (f : kernel) (s' : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty G (EAppM (EMethod xs) f) (TComp s')) :
    ∃ b, bind_names G xs = some b ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense s' t ∧
          R (qread (den rho (EAppM (EMethod xs) f)) t)
            ((den rho (EAppM (EMethod xs) f)).2 t)) := by
  obtain ⟨b, hb, _, _, h, _⟩ := typed_app_is_quotient_R R R_refl R_trans G rho xs f s' hok
    (has_ty_has_ty_R R R_refl G _ _ ht)
  exact ⟨b, hb, h⟩

/-- BladeLicence.v `typed_app_is_quotient_eq`: at equality, `BladeSurface.v`'s theorem. -/
theorem typed_app_is_quotient_eq (G : tenv) (rho : venv) (xs : List ℕ) (f : kernel)
    (s' : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty G (EAppM (EMethod xs) f) (TComp s')) :
    ∃ b, bind_names G xs = some b ∧
      (∀ t, t ∈ enumShape (dense_shape b) →
        shape_dense s' t ∧
          qread (den rho (EAppM (EMethod xs) f)) t = (den rho (EAppM (EMethod xs) f)).2 t) :=
  typed_app_is_quotient_any_R Eq (fun _ => rfl) (fun _ _ _ => Eq.trans) G rho xs f s' hok ht

/-! ## Part B''. Pipelines up to `R` need an `R`-congruence -/

/-- BladeLicence.v `has_ty_RC`: `has_ty_R` with an `R`-congruence premise on the two pipe
rules. -/
inductive has_ty_RC (R : ℕ → ℕ → Prop) (G : tenv) : expr → ty → Prop
  | TC_Arr : ∀ s k, has_ty_RC R G (EArr s k) (TArr s)
  | TC_Var : ∀ x s, lookup x G = some s → has_ty_RC R G (EVar x) (TArr s)
  | TC_Method : ∀ xs b, bind_names G xs = some b → has_ty_RC R G (EMethod xs) (TLoop b)
  | TC_Zip : ∀ xs b s, bind_names G xs = some b → b ≠ [] → all_shape s b →
      has_ty_RC R G (EZip xs) (TZipLoop s b.length)
  | TC_Object : ∀ f, kwf_R R f → has_ty_RC R G (EObject f) (TObj f)
  | TC_AppM : ∀ L b f, has_ty_RC R G L (TLoop b) → kwf_R R f → f.k_arity = b.length →
      has_ty_RC R G (EAppM L f) (TComp (out_shape f.k_comm b))
  | TC_AppZ : ∀ L s n f, has_ty_RC R G L (TZipLoop s n) → kwf_R R f → f.k_arity = n →
      has_ty_RC R G (EAppM L f) (TComp s)
  | TC_AppO : ∀ O f xs b, has_ty_RC R G O (TObj f) → bind_names G xs = some b →
      f.k_arity = b.length → has_ty_RC R G (EAppO O xs) (TComp (out_shape f.k_comm b))
  | TC_Compute : ∀ c s, has_ty_RC R G c (TComp s) → has_ty_RC R G (ECompute c) (TArr s)
  | TC_PipeC : ∀ c g s, has_ty_RC R G c (TComp s) →
      (∀ x y, R x y → R (g x) (g y)) → has_ty_RC R G (EPipe c g) (TComp s)
  | TC_PipeA : ∀ e g s, has_ty_RC R G e (TArr s) →
      (∀ x y, R x y → R (g x) (g y)) → has_ty_RC R G (EPipe e g) (TArr s)

/-- BladeLicence.v `has_ty_RC_has_ty_R`. -/
theorem has_ty_RC_has_ty_R (R : ℕ → ℕ → Prop) (G : tenv) (e : expr) (t : ty)
    (h : has_ty_RC R G e t) : has_ty_R R G e t := by
  induction h with
  | TC_Arr s k => exact .TR_Arr s k
  | TC_Var x s h => exact .TR_Var x s h
  | TC_Method xs b h => exact .TR_Method xs b h
  | TC_Zip xs b s h1 h2 h3 => exact .TR_Zip xs b s h1 h2 h3
  | TC_Object f h => exact .TR_Object f h
  | TC_AppM L b f _ h2 h3 ih => exact .TR_AppM L b f ih h2 h3
  | TC_AppZ L s n f _ h2 h3 ih => exact .TR_AppZ L s n f ih h2 h3
  | TC_AppO O f xs b _ h2 h3 ih => exact .TR_AppO O f xs b ih h2 h3
  | TC_Compute c s _ ih => exact .TR_Compute c s ih
  | TC_PipeC c g s _ _ ih => exact .TR_PipeC c g s ih
  | TC_PipeA e g s _ _ ih => exact .TR_PipeA e g s ih

/-- BladeLicence.v `has_ty_RC_eq_iff`: every function preserves equality. -/
theorem has_ty_RC_eq_iff (G : tenv) (e : expr) (t : ty) :
    has_ty_RC Eq G e t ↔ has_ty G e t := by
  refine ⟨fun h => (has_ty_R_eq_iff G e t).mp (has_ty_RC_has_ty_R Eq G e t h), fun h => ?_⟩
  induction h with
  | T_Arr s k => exact .TC_Arr s k
  | T_Var x s h => exact .TC_Var x s h
  | T_Method xs b h => exact .TC_Method xs b h
  | T_Zip xs b s h1 h2 h3 => exact .TC_Zip xs b s h1 h2 h3
  | T_Object f h => exact .TC_Object f h
  | T_AppM L b f _ h2 h3 ih => exact .TC_AppM L b f ih h2 h3
  | T_AppZ L s n f _ h2 h3 ih => exact .TC_AppZ L s n f ih h2 h3
  | T_AppO O f xs b _ h2 h3 ih => exact .TC_AppO O f xs b ih h2 h3
  | T_Compute c s _ ih => exact .TC_Compute c s ih
  | T_PipeC c g s _ ih => exact .TC_PipeC c g s ih fun _ _ => congrArg g
  | T_PipeA e g s _ ih => exact .TC_PipeA e g s ih fun _ _ => congrArg g

/-- BladeLicence.v `qdom`: the quotient domain of an expression, the dense output cells of the
application it is built from, carried through `compute` and pipes. -/
def qdom (G : tenv) : expr → List (List ℕ)
  | EAppM (EMethod xs) _ =>
    match bind_names G xs with
    | some b => enumShape (dense_shape b)
    | none => []
  | EAppO (EObject _) xs =>
    match bind_names G xs with
    | some b => enumShape (dense_shape b)
    | none => []
  | ECompute c => qdom G c
  | EPipe c _ => qdom G c
  | _ => []

/-- BladeLicence.v `qread_pipe`. -/
theorem qread_pipe (A : Arr ℕ) (g : ℕ → ℕ) (t : List ℕ) :
    qread (pipe A g) t = g (qread A t) ∧ (pipe A g).2 t = g (A.2 t) := ⟨rfl, rfl⟩

/-- BladeLicence.v `typed_is_quotient_RC`: the quotient over the full typed grammar, up to `R`. -/
theorem typed_is_quotient_RC (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (G : tenv) (rho : venv) (e : expr) (T : ty)
    (hok : env_ok G rho) (h : has_ty_RC R G e T) (t : List ℕ) (ht : t ∈ qdom G e) :
    R (qread (den rho e) t) ((den rho e).2 t) := by
  induction h with
  | TC_Arr s k => simp [qdom] at ht
  | TC_Var x s _ => simp [qdom] at ht
  | TC_Method xs b _ => simp [qdom] at ht
  | TC_Zip xs b s _ _ _ => simp [qdom] at ht
  | TC_Object f _ => simp [qdom] at ht
  | TC_AppM L b f h1 h2 h3 _ =>
    cases h1 with
    | TC_Method xs _ hb =>
      simp only [qdom, hb] at ht
      exact ((binding_app_is_quotient_R R R_refl R_trans G rho xs f b hok hb h2 h3).2.1 t ht).2
  | TC_AppZ L s n f h1 _ _ _ =>
    cases h1 with
    | TC_Zip xs b _ _ _ _ => simp [qdom] at ht
  | TC_AppO O f xs b h1 h2 h3 _ =>
    cases h1 with
    | TC_Object _ hf =>
      simp only [qdom, h2] at ht
      exact ((binding_appO_is_quotient_R R R_refl R_trans G rho xs f b hok h2 hf h3).2 t ht).2
  | TC_Compute c s _ ih =>
    simp only [qdom] at ht
    simp only [den]
    exact ih ht
  | TC_PipeC c g s _ hg ih =>
    simp only [qdom] at ht
    simp only [den]
    exact hg _ _ (ih ht)
  | TC_PipeA e g s _ hg ih =>
    simp only [qdom] at ht
    simp only [den]
    exact hg _ _ (ih ht)

/-! ## Part C. Instances: the parameter is real -/

/-- BladeLicence.v `Rmod2`: equal parity. -/
def Rmod2 (x y : ℕ) : Prop := x % 2 = y % 2

/-- BladeLicence.v `Rmod2_refl`. -/
theorem Rmod2_refl (x : ℕ) : Rmod2 x x := rfl

/-- BladeLicence.v `Rmod2_sym`. -/
theorem Rmod2_sym (x y : ℕ) (h : Rmod2 x y) : Rmod2 y x := h.symm

/-- BladeLicence.v `Rmod2_trans`. -/
theorem Rmod2_trans (x y z : ℕ) (h1 : Rmod2 x y) (h2 : Rmod2 y z) : Rmod2 x z := h1.trans h2

/-- BladeLicence.v `f3`. -/
def f3 (v : ℕ → ℕ) : ℕ := v 0 + 3 * v 1

/-- BladeLicence.v `swap01`. -/
def swap01 : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | p => p

/-- BladeLicence.v `swap01_perm`. -/
theorem swap01_perm : perm_pair 2 swap01 swap01 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro p hp <;> interval_cases p <;> decide

/-- BladeLicence.v `mod2_3`. -/
theorem mod2_3 (a b : ℕ) : (a + 3 * b) % 2 = (a + b) % 2 := by omega

/-- BladeLicence.v `f3_swap_R`. -/
theorem f3_swap_R : invariant_under_R Rmod2 f3 swap01 := by
  intro v
  simp only [Rmod2, f3, swap01]
  omega

/-- BladeLicence.v `f3_not_swap_eq`. -/
theorem f3_not_swap_eq : ¬invariant_under f3 swap01 := by
  intro h
  exact absurd (h fun p => p) (by decide)

/-- BladeLicence.v `kmod2`: `x + 3 y`, declared `comm`. -/
def kmod2 : kernel := ⟨2, f3, true⟩

/-- BladeLicence.v `kmod2_kwf_R`. -/
theorem kmod2_kwf_R : kwf_R Rmod2 kmod2 := by
  refine ⟨fun v v' hv => ?_, fun _ s s' hp v => ?_⟩
  · change Rmod2 (f3 v) (f3 v')
    rw [f3, f3, hv 0 (by decide), hv 1 (by decide)]
    exact Rmod2_refl _
  · change (v (s 0) + 3 * v (s 1)) % 2 = (v 0 + 3 * v 1) % 2
    rcases perm_pair_2 s s' hp with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · rw [e0, e1]
    · rw [e0, e1]
      omega

/-- BladeLicence.v `kmod2_not_kwf`. -/
theorem kmod2_not_kwf : ¬kwf kmod2 := fun h => f3_not_swap_eq (h.2 rfl swap01 swap01 swap01_perm)

/-- BladeLicence.v `licensed_not_exact`: the `comm` claim on `f3` is licensed up to parity and
refused up to equality. -/
theorem licensed_not_exact :
    kwf_R Rmod2 kmod2 ∧ ¬kwf kmod2 ∧ (∀ G L t, ¬has_ty G (EAppM L kmod2) t) ∧
      ∀ G rho xs b, env_ok G rho → bind_names G xs = some b → b.length = 2 →
        has_ty_R Rmod2 G (EAppM (EMethod xs) kmod2) (TComp (out_shape true b)) ∧
          (den rho (EAppM (EMethod xs) kmod2)).1 = out_shape true b ∧
          (∀ t, t ∈ enumShape (dense_shape b) →
            shape_dense (out_shape true b) t ∧
              Rmod2 (qread (den rho (EAppM (EMethod xs) kmod2)) t)
                ((den rho (EAppM (EMethod xs) kmod2)).2 t)) := by
  refine ⟨kmod2_kwf_R, kmod2_not_kwf, not_kwf_untypable kmod2 kmod2_not_kwf, ?_⟩
  intro G rho xs b hok hb hl
  have h := binding_app_is_quotient_R Rmod2 Rmod2_refl Rmod2_trans G rho xs kmod2 b hok hb
    kmod2_kwf_R hl.symm
  exact ⟨.TR_AppM _ b kmod2 (.TR_Method xs b hb) kmod2_kwf_R hl.symm, h.1, h.2.1⟩

/-- BladeLicence.v `s01_shape`. -/
def s01_shape : Blade.DMWF.Shape := [⟨1, 0, 2⟩]

/-- BladeLicence.v `s01_G`. -/
def s01_G : tenv := [(0, s01_shape)]

/-- BladeLicence.v `s01_rho`: the length-two identity array. -/
def s01_rho : venv := [(0, (s01_shape, fun t => t.headD 0))]

/-- BladeLicence.v `s01_app`. -/
def s01_app : expr := EAppM (EMethod [0, 0]) kmod2

/-- BladeLicence.v `s01_pipe`. -/
def s01_pipe : expr := EPipe s01_app fun x => x / 2

/-- BladeLicence.v `s01_env_ok`. -/
theorem s01_env_ok : env_ok s01_G s01_rho := by
  intro x s h
  simp only [s01_G, lookup] at h
  split at h
  · rename_i e
    obtain rfl := Option.some.inj h
    exact ⟨fun t => t.headD 0, by simp [s01_rho, lookup, e]⟩
  · exact absurd h (by simp)

/-- The identity array applied to itself is typed at `SymIdx<2, 2>` up to parity. -/
theorem s01_app_ty : has_ty_RC Rmod2 s01_G s01_app (TComp [⟨2, 0, 2⟩]) := by
  have h := has_ty_RC.TC_AppM (R := Rmod2) (G := s01_G) (EMethod [0, 0])
    [(0, s01_shape), (0, s01_shape)] kmod2 (.TC_Method [0, 0] _ rfl) kmod2_kwf_R rfl
  exact h

/-- BladeLicence.v `pipe_breaks_R_old`: an unrestricted pipe breaks `R`. -/
theorem pipe_breaks_R_old :
    has_ty_R Rmod2 s01_G s01_pipe (TComp [⟨2, 0, 2⟩]) ∧
      qread (den s01_rho s01_app) [1, 0] = 3 ∧
      (den s01_rho s01_app).2 [1, 0] = 1 ∧
      qread (den s01_rho s01_pipe) [1, 0] = 1 ∧
      (den s01_rho s01_pipe).2 [1, 0] = 0 ∧
      ¬Rmod2 (qread (den s01_rho s01_pipe) [1, 0]) ((den s01_rho s01_pipe).2 [1, 0]) := by
  refine ⟨.TR_PipeC _ _ _ (has_ty_RC_has_ty_R _ _ _ _ s01_app_ty), by decide, by decide,
    by decide, by decide, ?_⟩
  unfold Rmod2
  decide

/-- BladeLicence.v `div2_not_Rmod2_congruent`. -/
theorem div2_not_Rmod2_congruent : ¬∀ x y, Rmod2 x y → Rmod2 (x / 2) (y / 2) := by
  intro h
  exact absurd (h 1 3 rfl) (by unfold Rmod2; decide)

/-- BladeLicence.v `pipe_refused_RC`. -/
theorem pipe_refused_RC (T : ty) : ¬has_ty_RC Rmod2 s01_G s01_pipe T := by
  intro h
  cases h with
  | TC_PipeC _ _ _ _ hg => exact div2_not_Rmod2_congruent hg
  | TC_PipeA _ _ _ _ hg => exact div2_not_Rmod2_congruent hg

/-- BladeLicence.v `s01_good_pipe`. -/
def s01_good_pipe : expr := EPipe s01_app fun x => x * 3 + 1

/-- BladeLicence.v `congruent_pipe_keeps_R`. -/
theorem congruent_pipe_keeps_R :
    has_ty_RC Rmod2 s01_G s01_good_pipe (TComp [⟨2, 0, 2⟩]) ∧
      ∀ t, t ∈ qdom s01_G s01_good_pipe →
        Rmod2 (qread (den s01_rho s01_good_pipe) t) ((den s01_rho s01_good_pipe).2 t) := by
  have hty : has_ty_RC Rmod2 s01_G s01_good_pipe (TComp [⟨2, 0, 2⟩]) :=
    .TC_PipeC _ _ _ s01_app_ty fun x y h => by
      simp only [Rmod2] at h ⊢
      omega
  exact ⟨hty, typed_is_quotient_RC Rmod2 Rmod2_refl Rmod2_trans s01_G s01_rho _ _ s01_env_ok hty⟩

/-! ### The reassociation instance: a fold kernel -/

/-- BladeLicence.v `fold_k`: the left fold of `op` over the tabulation, in position order. -/
def fold_k (op : ℕ → ℕ → ℕ) (e r : ℕ) (v : ℕ → ℕ) : ℕ := (tab r v).foldl op e

/-- BladeLicence.v `kfold`. -/
def kfold (op : ℕ → ℕ → ℕ) (e r : ℕ) : kernel := ⟨r, fold_k op e r, true⟩

/-- BladeLicence.v `tab_perm`. -/
theorem tab_perm (r : ℕ) (s s' v : ℕ → ℕ) (hp : perm_pair r s s') :
    (tab r fun p => v (s p)).Perm (tab r v) :=
  perm_of_isort_eq _ _ (scls_perm r s s' hp v)

/-- BladeLicence.v `tab_local`. -/
theorem tab_local (r : ℕ) (v v' : ℕ → ℕ) (h : ∀ p, p < r → v p = v' p) : tab r v = tab r v' := by
  refine List.map_congr_left fun a ha => h a ?_
  have := List.mem_range'_1.mp ha
  omega

/-- BladeLicence.v `fold_left_perm`: an associative commutative operation folds to the same value
in every order. -/
theorem fold_left_perm (op : ℕ → ℕ → ℕ) (ha : ∀ x y z, op (op x y) z = op x (op y z))
    (hc : ∀ x y, op x y = op y x) (l l' : List ℕ) (hp : l.Perm l') (acc : ℕ) :
    l.foldl op acc = l'.foldl op acc :=
  hp.foldl_eq' (fun x _ y _ z => by rw [ha, ha, hc x y]) acc

/-- BladeLicence.v `fold_perm_invariant`. -/
theorem fold_perm_invariant (op : ℕ → ℕ → ℕ) (e r : ℕ)
    (ha : ∀ x y z, op (op x y) z = op x (op y z)) (hc : ∀ x y, op x y = op y x) (s s' : ℕ → ℕ)
    (hp : perm_pair r s s') : invariant_under (fold_k op e r) s :=
  fun v => fold_left_perm op ha hc _ _ (tab_perm r s s' v hp) e

/-- BladeLicence.v `kfold_kwf`. -/
theorem kfold_kwf (op : ℕ → ℕ → ℕ) (e r : ℕ) (ha : ∀ x y z, op (op x y) z = op x (op y z))
    (hc : ∀ x y, op x y = op y x) : kwf (kfold op e r) :=
  ⟨fun v v' hv => congrArg (List.foldl op e) (tab_local r v v' hv),
    fun _ s s' hp => fold_perm_invariant op e r ha hc s s' hp⟩

/-- BladeLicence.v `rtree`: how a parallel reduction brackets its operands. -/
inductive rtree : Type
  | RLeaf : ℕ → rtree
  | RNode : rtree → rtree → rtree

/-- BladeLicence.v `rt_eval`. -/
def rt_eval (op : ℕ → ℕ → ℕ) : rtree → ℕ
  | .RLeaf x => x
  | .RNode t1 t2 => op (rt_eval op t1) (rt_eval op t2)

/-- BladeLicence.v `rt_leaves`. -/
def rt_leaves : rtree → List ℕ
  | .RLeaf x => [x]
  | .RNode t1 t2 => rt_leaves t1 ++ rt_leaves t2

/-- BladeLicence.v `fold_left_R_acc`. -/
theorem fold_left_R_acc (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y')) (l : List ℕ)
    (acc acc' : ℕ) (h : R acc acc') : R (l.foldl op acc) (l.foldl op acc') := by
  induction l generalizing acc acc' with
  | nil => exact h
  | cons x l ih => exact ih _ _ (op_cong _ _ _ _ h (R_refl x))

/-- BladeLicence.v `fold_left_perm_R`. -/
theorem fold_left_perm_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (l l' : List ℕ) (hp : l.Perm l') (acc : ℕ) :
    R (l.foldl op acc) (l'.foldl op acc) := by
  induction hp generalizing acc with
  | nil => exact R_refl _
  | cons x _ ih => exact ih _
  | swap x y l =>
    refine fold_left_R_acc R R_refl op op_cong l _ _ ?_
    exact R_trans _ _ _ (op_assoc_R acc y x)
      (R_trans _ _ _ (op_cong _ _ _ _ (R_refl acc) (op_comm_R y x))
        (R_sym _ _ (op_assoc_R acc x y)))
  | trans _ _ ih1 ih2 => exact R_trans _ _ _ (ih1 acc) (ih2 acc)

/-- BladeLicence.v `fold_perm_invariant_R`: reordering a reduce, licensed by a congruence. -/
theorem fold_perm_invariant_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x)
    (R_sym : ∀ x y, R x y → R y x) (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e r : ℕ) (s s' : ℕ → ℕ) (hp : perm_pair r s s') :
    invariant_under_R R (fold_k op e r) s :=
  fun v => fold_left_perm_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R _ _
    (tab_perm r s s' v hp) e

/-- BladeLicence.v `kfold_kwf_R`. -/
theorem kfold_kwf_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e r : ℕ) : kwf_R R (kfold op e r) := by
  refine ⟨fun v v' hv => ?_, fun _ s s' hp =>
    fold_perm_invariant_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e r s s' hp⟩
  change R ((tab r v).foldl op e) ((tab r v').foldl op e)
  rw [tab_local r v v' hv]
  exact R_refl _

/-- BladeLicence.v `kfold_typable_R`. -/
theorem kfold_typable_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (G : tenv) (xs : List ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (hb : bind_names G xs = some b) :
    has_ty_R R G (EAppM (EMethod xs) (kfold op e b.length)) (TComp (out_shape true b)) :=
  .TR_AppM _ b (kfold op e b.length) (.TR_Method xs b hb)
    (kfold_kwf_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e b.length) rfl

/-- BladeLicence.v `kfold_quotient_R`. -/
theorem kfold_quotient_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (G : tenv) (rho : venv) (xs : List ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho) (hb : bind_names G xs = some b)
    (t : List ℕ) (ht : t ∈ enumShape (dense_shape b)) :
    shape_dense (out_shape true b) t ∧
      R (qread (den rho (EAppM (EMethod xs) (kfold op e b.length))) t)
        ((den rho (EAppM (EMethod xs) (kfold op e b.length))).2 t) :=
  (binding_app_is_quotient_R R R_refl R_trans G rho xs (kfold op e b.length) b hok hb
    (kfold_kwf_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e b.length) rfl).2.1 t ht

/-- BladeLicence.v `fold_left_acc_R`: re-bracketing needs `e` to be an `R`-identity. -/
theorem fold_left_acc_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (e_id_R : ∀ x, R (op e x) x)
    (l : List ℕ) (a : ℕ) : R (l.foldl op a) (op a (l.foldl op e)) := by
  induction l generalizing a with
  | nil => exact R_sym _ _ (R_trans _ _ _ (op_comm_R a e) (e_id_R a))
  | cons x l ih =>
    refine R_trans _ _ _ (ih (op a x)) (R_trans _ _ _ (op_assoc_R a x _) ?_)
    refine op_cong _ _ _ _ (R_refl a) (R_sym _ _ (R_trans _ (l.foldl op x) _ ?_ (ih x)))
    exact fold_left_R_acc R R_refl op op_cong l _ _ (e_id_R x)

/-- BladeLicence.v `fold_split_R`: two partial folds combined. -/
theorem fold_split_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (e_id_R : ∀ x, R (op e x) x)
    (l1 l2 : List ℕ) : R (op (l1.foldl op e) (l2.foldl op e)) ((l1 ++ l2).foldl op e) := by
  rw [List.foldl_append]
  exact R_sym _ _
    (fold_left_acc_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e e_id_R l2 _)

/-- BladeLicence.v `fold_chunks_R`: per-chunk partials folded left to right. -/
theorem fold_chunks_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (e_id_R : ∀ x, R (op e x) x)
    (cs : List (List ℕ)) :
    R ((cs.map fun c => c.foldl op e).foldl op e) (cs.flatten.foldl op e) := by
  induction cs with
  | nil => exact R_refl _
  | cons c cs ih =>
    rw [List.map_cons, List.foldl_cons, List.flatten_cons]
    refine R_trans _ _ _ (fold_left_acc_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e
      e_id_R _ _) (R_trans _ _ _ (op_cong _ _ _ _ (e_id_R _) ih) ?_)
    exact fold_split_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e e_id_R _ _

/-- BladeLicence.v `tree_reduce_R`: a combination tree evaluates, up to `R`, to the left fold of
its leaves. -/
theorem tree_reduce_R (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (e_id_R : ∀ x, R (op e x) x) (t : rtree) :
    R (rt_eval op t) ((rt_leaves t).foldl op e) := by
  induction t with
  | RLeaf x => exact R_sym _ _ (e_id_R x)
  | RNode t1 t2 ih1 ih2 =>
    exact R_trans _ _ _ (op_cong _ _ _ _ ih1 ih2)
      (fold_split_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e e_id_R _ _)

/-- BladeLicence.v `reassoc_licence`: any bracketing of any reordering of the operands equals the
canonical left fold up to `R`. -/
theorem reassoc_licence (R : ℕ → ℕ → Prop) (R_refl : ∀ x, R x x) (R_sym : ∀ x y, R x y → R y x)
    (R_trans : ∀ x y z, R x y → R y z → R x z) (op : ℕ → ℕ → ℕ)
    (op_cong : ∀ x x' y y', R x x' → R y y' → R (op x y) (op x' y'))
    (op_assoc_R : ∀ x y z, R (op (op x y) z) (op x (op y z)))
    (op_comm_R : ∀ x y, R (op x y) (op y x)) (e : ℕ) (e_id_R : ∀ x, R (op e x) x) (r : ℕ)
    (s s' v : ℕ → ℕ) (t : rtree) (hp : perm_pair r s s')
    (hl : rt_leaves t = tab r fun p => v (s p)) : R (rt_eval op t) (fold_k op e r v) := by
  refine R_trans _ _ _
    (tree_reduce_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e e_id_R t) ?_
  rw [hl]
  exact fold_perm_invariant_R R R_refl R_sym R_trans op op_cong op_assoc_R op_comm_R e r s s' hp v

/-- BladeLicence.v `fold_split_needs_identity`: with `e = 1` the split counts `e` twice. -/
theorem fold_split_needs_identity :
    List.foldl Nat.add 1 [0] + List.foldl Nat.add 1 [0] = 2 ∧
      List.foldl Nat.add 1 ([0] ++ [0]) = 1 := by decide

/-- BladeLicence.v `op3`. -/
def op3 (x y : ℕ) : ℕ := 3 * x + y

/-- BladeLicence.v `op3_mod2`. -/
theorem op3_mod2 (x y : ℕ) : op3 x y % 2 = (x + y) % 2 := by
  rw [op3]
  omega

/-- BladeLicence.v `op3_cong`. -/
theorem op3_cong (x x' y y' : ℕ) (hx : Rmod2 x x') (hy : Rmod2 y y') :
    Rmod2 (op3 x y) (op3 x' y') := by
  simp only [Rmod2, op3] at *
  omega

/-- BladeLicence.v `op3_assoc_R`. -/
theorem op3_assoc_R (x y z : ℕ) : Rmod2 (op3 (op3 x y) z) (op3 x (op3 y z)) := by
  simp only [Rmod2, op3]
  omega

/-- BladeLicence.v `op3_comm_R`. -/
theorem op3_comm_R (x y : ℕ) : Rmod2 (op3 x y) (op3 y x) := by
  simp only [Rmod2, op3]
  omega

/-- BladeLicence.v `fold_licensed_not_exact`. -/
theorem fold_licensed_not_exact :
    kwf_R Rmod2 (kfold op3 0 2) ∧ ¬kwf (kfold op3 0 2) := by
  refine ⟨kfold_kwf_R Rmod2 Rmod2_refl Rmod2_sym Rmod2_trans op3 op3_cong op3_assoc_R op3_comm_R
    0 2, fun h => ?_⟩
  exact absurd (h.2 rfl swap01 swap01 swap01_perm fun p => 1 - p) (by decide)

/-! ### Rounded addition: the licence must be declared, and is coarse -/

/-- BladeLicence.v `opr`: round-to-nearest-even addition at precision `p`, on `ℕ` data. -/
def opr (p : ℤ) (x y : ℕ) : ℕ := (fadd p (x : ℤ) (y : ℤ)).toNat

/-- BladeLicence.v `opr_comm`. -/
theorem opr_comm (p : ℤ) (x y : ℕ) : opr p x y = opr p y x := by
  rw [opr, opr, fadd, fadd, add_comm]

/-- BladeLicence.v `rot3`: the rotation `0 -> 1 -> 2 -> 0`. -/
def rot3 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 0
  | p => p

/-- BladeLicence.v `rot3'`. -/
def rot3' : ℕ → ℕ
  | 0 => 2
  | 1 => 0
  | 2 => 1
  | p => p

/-- BladeLicence.v `rot3_perm`. -/
theorem rot3_perm : perm_pair 3 rot3 rot3' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro q hq <;> interval_cases q <;> decide

/-- The section's `P`, the natural number `2 ^ p`. -/
abbrev PP (p : ℤ) : ℕ := ((2 : ℤ) ^ p.toNat).toNat

/-- BladeLicence.v `pow2_ge4`. -/
theorem pow2_ge4 (p : ℤ) (hp : 2 ≤ p) : (4 : ℤ) ≤ 2 ^ p.toNat := pow2_gt p hp

/-- BladeLicence.v `opr_small`. -/
theorem opr_small (p : ℤ) (hp : 2 ≤ p) (x y : ℕ) (h : (x : ℤ) + (y : ℤ) < 2 ^ p.toNat) :
    opr p x y = x + y := by
  rw [opr, fadd, rne_exact p _ (by omega) (by rwa [abs_of_nonneg (by omega)])]
  omega

/-- BladeLicence.v `opr_0_P`. -/
theorem opr_0_P (p : ℤ) (hp : 2 ≤ p) : opr p 0 (PP p) = PP p := by
  have h4 := pow2_ge4 p hp
  rw [opr, fadd, Int.toNat_of_nonneg (by omega), Nat.cast_zero, zero_add, rne_pow2 p (by omega)]

/-- BladeLicence.v `opr_P_1`: the tie, `2 ^ p + 1` rounds to `2 ^ p`. -/
theorem opr_P_1 (p : ℤ) (hp : 2 ≤ p) : opr p (PP p) 1 = PP p := by
  have h4 := pow2_ge4 p hp
  rw [opr, fadd, Int.toNat_of_nonneg (by omega), Nat.cast_one, rne_tie p hp]

/-- BladeLicence.v `rne_P2`: `2 ^ p + 2` is representable. -/
theorem rne_P2 (p : ℤ) (hp : 2 ≤ p) :
    rne p (2 ^ p.toNat + 2) = 2 ^ p.toNat + 2 := by
  have h4 := pow2_ge4 p hp
  have hs := pow2_split p (by omega)
  have h := rne_binade_even p (2 ^ (p - 1).toNat + 1) (by omega) ⟨by omega, by omega⟩
  rwa [show (2 : ℤ) * (2 ^ (p - 1).toNat + 1) = 2 ^ p.toNat + 2 by omega] at h

/-- BladeLicence.v `opr_2_P`. -/
theorem opr_2_P (p : ℤ) (hp : 2 ≤ p) : opr p 2 (PP p) = ((2 : ℤ) ^ p.toNat + 2).toNat := by
  have h4 := pow2_ge4 p hp
  rw [opr, fadd, Int.toNat_of_nonneg (by omega), Nat.cast_ofNat, add_comm, rne_P2 p hp]

/-- BladeLicence.v `opr_P1_tie`. -/
theorem opr_P1_tie (p : ℤ) (hp : 2 ≤ p) :
    opr p 0 ((2 : ℤ) ^ p.toNat + 1).toNat = PP p := by
  have h4 := pow2_ge4 p hp
  rw [opr, fadd, Int.toNat_of_nonneg (by omega), Nat.cast_zero, zero_add, rne_tie p hp]

/-- BladeLicence.v `opr_1_P1`. -/
theorem opr_1_P1 (p : ℤ) (hp : 2 ≤ p) :
    opr p 1 ((2 : ℤ) ^ p.toNat + 1).toNat = ((2 : ℤ) ^ p.toNat + 2).toNat := by
  have h4 := pow2_ge4 p hp
  rw [opr, fadd, Int.toNat_of_nonneg (by omega), Nat.cast_one,
    show (1 : ℤ) + (2 ^ p.toNat + 1) = 2 ^ p.toNat + 2 by ring, rne_P2 p hp]

/-- BladeLicence.v `P2_neq_P`. -/
theorem P2_neq_P (p : ℤ) (hp : 2 ≤ p) : ((2 : ℤ) ^ p.toNat + 2).toNat ≠ PP p := by
  have h4 := pow2_ge4 p hp
  unfold PP
  omega

/-- BladeLicence.v `rounded_fold_values`: the two orders of `(2 ^ p, 1, 1)`. -/
theorem rounded_fold_values (p : ℤ) (hp : 2 ≤ p) :
    fold_k (opr p) 0 3 (fun q => match q with | 0 => PP p | _ => 1) = PP p ∧
      fold_k (opr p) 0 3 (fun q => match rot3 q with | 0 => PP p | _ => 1) =
        ((2 : ℤ) ^ p.toNat + 2).toNat := by
  have h4 := pow2_ge4 p hp
  have e1 : opr p 0 1 = 1 := opr_small p hp 0 1 (by push_cast; omega)
  have e2 : opr p 1 1 = 2 := opr_small p hp 1 1 (by push_cast; omega)
  constructor
  · change opr p (opr p (opr p 0 (PP p)) 1) 1 = _
    rw [opr_0_P p hp, opr_P_1 p hp, opr_P_1 p hp]
  · change opr p (opr p (opr p 0 1) 1) (PP p) = _
    rw [e1, e2, opr_2_P p hp]

/-- BladeLicence.v `rounded_fold_not_exact`. -/
theorem rounded_fold_not_exact (p : ℤ) (hp : 2 ≤ p) :
    ¬invariant_under (fold_k (opr p) 0 3) rot3 := by
  intro h
  obtain ⟨e1, e2⟩ := rounded_fold_values p hp
  exact P2_neq_P p hp ((e2.symm.trans (h fun q => match q with | 0 => PP p | _ => 1)).trans e1)

/-- BladeLicence.v `kfold_opr_not_kwf`: the `comm` rounded reduce is never `kwf`. -/
theorem kfold_opr_not_kwf (p : ℤ) (hp : 2 ≤ p) : ¬kwf (kfold (opr p) 0 3) :=
  fun h => rounded_fold_not_exact p hp (h.2 rfl rot3 rot3' rot3_perm)

/-- BladeLicence.v `rounded_licence_coarse`: any declared licence for the rounded reduce relates
`2 ^ p` and `2 ^ p + 2`. -/
theorem rounded_licence_coarse (p : ℤ) (hp : 2 ≤ p) (R : ℕ → ℕ → Prop)
    (h : kwf_R R (kfold (opr p) 0 3)) : R ((2 : ℤ) ^ p.toNat + 2).toNat (PP p) := by
  obtain ⟨e1, e2⟩ := rounded_fold_values p hp
  have h' := h.2 rfl rot3 rot3' rot3_perm fun q => match q with | 0 => PP p | _ => 1
  change R (fold_k (opr p) 0 3 fun q => match rot3 q with | 0 => PP p | _ => 1)
    (fold_k (opr p) 0 3 fun q => match q with | 0 => PP p | _ => 1) at h'
  rwa [e1, e2] at h'

/-- BladeLicence.v `assoc_congruence_collapses`: associativity up to `R` alone relates `2 ^ p` and
`2 ^ p + 2`. -/
theorem assoc_congruence_collapses (p : ℤ) (hp : 2 ≤ p) (R : ℕ → ℕ → Prop)
    (ha : ∀ x y z, R (opr p (opr p x y) z) (opr p x (opr p y z))) :
    R (PP p) ((2 : ℤ) ^ p.toNat + 2).toNat := by
  have h4 := pow2_ge4 p hp
  have e2 : opr p 1 1 = 2 := opr_small p hp 1 1 (by push_cast; omega)
  have h := ha (PP p) 1 1
  rwa [opr_P_1 p hp, opr_P_1 p hp, e2, opr_comm p (PP p) 2, opr_2_P p hp] at h

/-- BladeLicence.v `rounded_fold2_not_exact`: arity 2, first operand not representable. -/
theorem rounded_fold2_not_exact (p : ℤ) (hp : 2 ≤ p) :
    fold_k (opr p) 0 2 (fun q => match q with | 0 => ((2 : ℤ) ^ p.toNat + 1).toNat | _ => 1) =
        PP p ∧
      fold_k (opr p) 0 2
          (fun q => match swap01 q with | 0 => ((2 : ℤ) ^ p.toNat + 1).toNat | _ => 1) =
        ((2 : ℤ) ^ p.toNat + 2).toNat := by
  have h4 := pow2_ge4 p hp
  have e1 : opr p 0 1 = 1 := opr_small p hp 0 1 (by push_cast; omega)
  constructor
  · change opr p (opr p 0 ((2 : ℤ) ^ p.toNat + 1).toNat) 1 = _
    rw [opr_P1_tie p hp, opr_P_1 p hp]
  · change opr p (opr p 0 1) ((2 : ℤ) ^ p.toNat + 1).toNat = _
    rw [e1, opr_1_P1 p hp]

/-- BladeLicence.v `rounded_fold2_exact`: arity 2 on representable data is exactly
order-independent. -/
theorem rounded_fold2_exact (p : ℤ) (v : ℕ → ℕ)
    (hrep : ∀ q, q < 2 → rne p (v q : ℤ) = (v q : ℤ)) :
    fold_k (opr p) 0 2 (fun q => v (swap01 q)) = fold_k (opr p) 0 2 v := by
  have h0 : ∀ x : ℕ, rne p (x : ℤ) = x → opr p 0 x = x := fun x hx => by
    rw [opr, fadd, Nat.cast_zero, zero_add, hx, Int.toNat_natCast]
  change opr p (opr p 0 (v 1)) (v 0) = opr p (opr p 0 (v 0)) (v 1)
  rw [h0 _ (hrep 1 (by omega)), h0 _ (hrep 0 (by omega)), opr_comm]

/-- BladeLicence.v `assoc_congruence_collapses_p2`: with the congruence, at `p = 2`, the relation
reaches from 4 to 24. -/
theorem assoc_congruence_collapses_p2 (R : ℕ → ℕ → Prop)
    (htr : ∀ x y z, R x y → R y z → R x z) (hr : ∀ x, R x x)
    (hc : ∀ x x' y y', R x x' → R y y' → R (opr 2 x y) (opr 2 x' y'))
    (ha : ∀ x y z, R (opr 2 (opr 2 x y) z) (opr 2 x (opr 2 y z))) : R 4 24 := by
  have a46 : R 4 6 := ha 4 1 1
  have a68 : R 6 8 := hc 4 6 2 2 a46 (hr 2)
  have a812 : R 8 12 := hc 4 6 4 6 a46 a46
  have a1216 : R 12 16 := hc 4 6 8 12 a46 a812
  have a1624 : R 16 24 := hc 8 12 8 12 a812 a812
  exact htr _ _ _ a46 (htr _ _ _ a68 (htr _ _ _ a812 (htr _ _ _ a1216 a1624)))

/-! ## Part D. Pins -/

/-- BladeLicence.v `pin_mod2_swap`. -/
theorem pin_mod2_swap :
    f3 (fun p => swap01 p) = 1 ∧ f3 (fun p => p) = 3 ∧ Rmod2 1 3 := ⟨rfl, rfl, rfl⟩

/-- BladeLicence.v `pin_rounded_fold`. -/
theorem pin_rounded_fold :
    fold_k (opr 2) 0 3 (fun q => match q with | 0 => 4 | _ => 1) = 4 ∧
      fold_k (opr 2) 0 3 (fun q => match rot3 q with | 0 => 4 | _ => 1) = 6 := by decide

end Blade.Licence
