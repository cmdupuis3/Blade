module

public import Mathlib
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
public import BladeProofs.Surface

@[expose] public section

/-!
# BladeTransport.v: functoriality of the quotient through every combinator

A shape is the group data, so the group of a computation is the shape its typing derivation
assigns. Part A: the outer product concatenates shapes, glued at the seam. Part B: `zip` keeps the
operands' group. Part C: `>>@` keeps the first stage's group. Part D: a pair layer for `<&>` and
`<&!>`. Part E: the orbit work of a pipeline, attained. Parts F and I: pins. Part G: `group_of`,
the group as a function on the syntax. Part H: every stage is a surface term.

Encoding: `concat` is `List.flatten`; `repeat x n` is `List.replicate n x`; `combine` is
`List.zip`; `Forall2` is `List.Forall₂`; `nth_error l i` is `l[i]?`; `hd_error` is `List.head?`;
`fold_right Nat.mul 1` is `List.prod`; `nodup qry_dec` is `List.dedup`, which keeps the same
elements and so the same length; `gmerge` is one match on both lists instead of three nested ones.
The list helpers `in_firstn'` and `in_skipn'` are Lean core's `List.mem_of_mem_take` and
`List.mem_of_mem_drop`.
-/

namespace Blade.Transport

open Blade.DMWF Blade.Shape Blade.TrinityAsym Blade.Binomial Blade.Compute Blade.Monad
  Blade.MixedRadix Blade.Lowering Blade.Completeness Blade.Optimal Blade.Object Blade.Surface
open Blade.Surface.expr Blade.Surface.ty
open Blade.OrbitWork (tm qry eval Kc all_classes kfree targets2 cleaf chash chash_inj
  two_node_orbit_work two_node_orbit_work_nat)
open Blade.OrbitWork.tm Blade.OrbitWork.qry

/-! ## Part A. The outer product: shape concatenation, with the seam -/

/-- BladeTransport.v `push`: the run-length step, `rle ((x, s) :: b) = push (x, s) (rle b)`. -/
def push (p : ℕ × Blade.DMWF.Shape) : List grp → List grp
  | g :: gs =>
    if p.1 = g.g_name then
      if p.2 = g.g_shape then ⟨p.1, p.2, g.g_mult + 1⟩ :: gs else ⟨p.1, p.2, 1⟩ :: g :: gs
    else ⟨p.1, p.2, 1⟩ :: g :: gs
  | [] => [⟨p.1, p.2, 1⟩]

/-- BladeTransport.v `rle_cons`. -/
theorem rle_cons (x : ℕ) (s : Blade.DMWF.Shape) (b : List (ℕ × Blade.DMWF.Shape)) :
    rle ((x, s) :: b) = push (x, s) (rle b) := by
  rw [rle]
  cases rle b <;> rfl

/-- BladeTransport.v `same_grp`: two groups that may be glued, same name and same shape. -/
def same_grp (g h : grp) : Bool :=
  if g.g_name = h.g_name then if g.g_shape = h.g_shape then true else false else false

/-- BladeTransport.v `gmerge`: gluing two run-length encodings; the last group of the first meets
the first group of the second at the seam. -/
def gmerge : List grp → List grp → List grp
  | [], gs2 => gs2
  | [g], [] => [g]
  | [g], h :: hs =>
    if same_grp g h then ⟨g.g_name, g.g_shape, g.g_mult + h.g_mult⟩ :: hs else g :: h :: hs
  | g :: g2 :: gs1, gs2 => g :: gmerge (g2 :: gs1) gs2

/-- What `same_grp` says. -/
theorem same_grp_iff (g h : grp) :
    same_grp g h = true ↔ g.g_name = h.g_name ∧ g.g_shape = h.g_shape := by
  unfold same_grp
  split_ifs with h1 h2 <;> simp [*]

/-- BladeTransport.v `push_gmerge`. -/
theorem push_gmerge (p : ℕ × Blade.DMWF.Shape) (G H : List grp) (hG : G ≠ []) :
    push p (gmerge G H) = gmerge (push p G) H := by
  obtain ⟨x, s⟩ := p
  match G, H, hG with
  | [g], [], _ =>
    simp only [gmerge, push]
    split_ifs <;> rfl
  | [g], h :: hs, _ =>
    obtain ⟨n, sh, m⟩ := g
    obtain ⟨n', sh', m'⟩ := h
    by_cases h1 : x = n <;> by_cases h2 : s = sh <;> by_cases h3 : n = n' <;>
      by_cases h4 : sh = sh' <;>
      simp_all [gmerge, push, same_grp, Nat.add_right_comm]
  | g :: g2 :: G, H, _ =>
    simp only [gmerge, push]
    split_ifs <;> simp only [gmerge]

/-- BladeTransport.v `push_nonnil`. -/
theorem push_nonnil (p : ℕ × Blade.DMWF.Shape) (gs : List grp) : push p gs ≠ [] := by
  cases gs with
  | nil => simp [push]
  | cons g gs =>
    simp only [push]
    split_ifs <;> simp

/-- BladeTransport.v `rle_nil`. -/
theorem rle_nil (b : List (ℕ × Blade.DMWF.Shape)) (h : rle b = []) : b = [] := by
  cases b with
  | nil => rfl
  | cons p b =>
    rw [rle_cons p.1 p.2 b] at h
    exact absurd h (push_nonnil _ _)

/-- BladeTransport.v `rle_app`, the seam law: the identity groups of a concatenated binding are
the two encodings glued at the seam. -/
theorem rle_app (b1 b2 : List (ℕ × Blade.DMWF.Shape)) :
    rle (b1 ++ b2) = gmerge (rle b1) (rle b2) := by
  induction b1 with
  | nil => rfl
  | cons p b1 ih =>
    obtain ⟨x, s⟩ := p
    rw [List.cons_append, rle_cons, rle_cons, ih]
    cases b1 with
    | nil =>
      cases rle b2 with
      | nil => rfl
      | cons h hs =>
        simp only [rle, push, gmerge, same_grp]
        split_ifs <;> simp_all [Nat.add_comm]
    | cons p b1 => exact push_gmerge _ _ _ fun e => by simpa using rle_nil _ e

/-- BladeTransport.v `last_name`. -/
def last_name (b : List (ℕ × Blade.DMWF.Shape)) : Option ℕ := (b.map Prod.fst).reverse.head?

/-- BladeTransport.v `first_name`. -/
def first_name (b : List (ℕ × Blade.DMWF.Shape)) : Option ℕ := (b.map Prod.fst).head?

/-- BladeTransport.v `seam_clean`: no identity group straddles the seam, the boundary names
differ. -/
def seam_clean (b1 b2 : List (ℕ × Blade.DMWF.Shape)) : Prop :=
  ∀ x y, last_name b1 = some x → first_name b2 = some y → x ≠ y

/-- BladeTransport.v `rle_hd`. -/
theorem rle_hd (y : ℕ) (s : Blade.DMWF.Shape) (b : List (ℕ × Blade.DMWF.Shape)) :
    ∃ g gs, rle ((y, s) :: b) = g :: gs ∧ g.g_name = y := by
  rw [rle_cons]
  cases rle b with
  | nil => exact ⟨_, _, rfl, rfl⟩
  | cons g gs =>
    simp only [push]
    split_ifs <;> exact ⟨_, _, rfl, rfl⟩

/-- BladeTransport.v `push_app`. -/
theorem push_app (p : ℕ × Blade.DMWF.Shape) (G H : List grp) (hG : G ≠ []) :
    push p (G ++ H) = push p G ++ H := by
  cases G with
  | nil => exact absurd rfl hG
  | cons g G =>
    simp only [List.cons_append, push]
    split_ifs <;> rfl

/-- BladeTransport.v `last_name_cons`. -/
theorem last_name_cons (p : ℕ × Blade.DMWF.Shape) (b : List (ℕ × Blade.DMWF.Shape))
    (hb : b ≠ []) : last_name (p :: b) = last_name b := by
  cases b with
  | nil => exact absurd rfl hb
  | cons q b => simp [last_name]

/-- BladeTransport.v `rle_app_clean`. -/
theorem rle_app_clean (b1 b2 : List (ℕ × Blade.DMWF.Shape)) (hc : seam_clean b1 b2) :
    rle (b1 ++ b2) = rle b1 ++ rle b2 := by
  induction b1 with
  | nil => rfl
  | cons p b1 ih =>
    obtain ⟨x, s⟩ := p
    rw [List.cons_append, rle_cons, rle_cons]
    cases b1 with
    | nil =>
      cases b2 with
      | nil => rfl
      | cons q b2 =>
        obtain ⟨y, s'⟩ := q
        obtain ⟨g, gs, e, hn⟩ := rle_hd y s' b2
        have hxy : x ≠ g.g_name := by
          rw [hn]
          exact hc x y rfl rfl
        rw [List.nil_append, e]
        simp only [push, hxy, ite_false, rle]
        rfl
    | cons p b1 =>
      rw [ih fun a c ha hb => hc a c (by rwa [last_name_cons _ _ (by simp)]) hb]
      exact push_app _ _ _ fun e => by simpa using rle_nil _ e

/-- BladeTransport.v `dense_shape_app`: the dense shape of a product always splits. -/
theorem dense_shape_app (b1 b2 : List (ℕ × Blade.DMWF.Shape)) :
    dense_shape (b1 ++ b2) = dense_shape b1 ++ dense_shape b2 := by
  simp [dense_shape]

/-- BladeTransport.v `out_shape_app_clean`: `<*>` is shape concatenation when no identity group
straddles the seam. -/
theorem out_shape_app_clean (comm : Bool) (b1 b2 : List (ℕ × Blade.DMWF.Shape))
    (hc : seam_clean b1 b2) : out_shape comm (b1 ++ b2) = out_shape comm b1 ++ out_shape comm b2 := by
  rw [out_shape, rle_app_clean b1 b2 hc, List.map_append, List.flatten_append]
  rfl

/-- BladeTransport.v `out_shape_app`: in general the factors' groups are glued at the seam. -/
theorem out_shape_app (comm : Bool) (b1 b2 : List (ℕ × Blade.DMWF.Shape)) :
    out_shape comm (b1 ++ b2) =
      ((gmerge (rle b1) (rle b2)).map (group_shape comm)).flatten := by
  rw [out_shape, rle_app]

/-- BladeTransport.v `out_shape_app_nocomm`: without a claim the seam is invisible. -/
theorem out_shape_app_nocomm (b1 b2 : List (ℕ × Blade.DMWF.Shape)) :
    out_shape false (b1 ++ b2) = out_shape false b1 ++ out_shape false b2 := by
  rw [comm_license_needed, comm_license_needed, comm_license_needed, dense_shape_app]

/-- BladeTransport.v `shapeCard_app`. -/
theorem shapeCard_app (s1 s2 : Blade.DMWF.Shape) :
    shapeCard (s1 ++ s2) = shapeCard s1 * shapeCard s2 := by
  rw [shapeCard, List.map_append, List.prod_append]
  rfl

/-- BladeTransport.v `block_perm_app`: the orbit relation of a concatenated shape is the product
of the two orbit relations. -/
theorem block_perm_app (s1 s2 : Blade.DMWF.Shape) (t1 t2 t1' t2' : List ℕ)
    (l1 : t1.length = swidth s1) (l1' : t1'.length = swidth s1) :
    block_perm (s1 ++ s2) (t1 ++ t2) (t1' ++ t2') ↔
      block_perm s1 t1 t1' ∧ block_perm s2 t2 t2' := by
  induction s1 generalizing t1 t1' with
  | nil =>
    have e : t1 = [] := List.length_eq_zero_iff.mp l1
    have e' : t1' = [] := List.length_eq_zero_iff.mp l1'
    subst e e'
    simp [block_perm]
  | cons c s1 ih =>
    have h1 : t1.length = c.ix_r + swidth s1 := l1
    have h1' : t1'.length = c.ix_r + swidth s1 := l1'
    rw [List.cons_append, block_perm, block_perm, List.take_append_of_le_length (by omega),
      List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega),
      ih _ _ (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega), and_assoc]

/-- BladeTransport.v `shapeCard_product_clean`. -/
theorem shapeCard_product_clean (comm : Bool) (b1 b2 : List (ℕ × Blade.DMWF.Shape))
    (hc : seam_clean b1 b2) :
    shapeCard (out_shape comm (b1 ++ b2)) =
      shapeCard (out_shape comm b1) * shapeCard (out_shape comm b2) := by
  rw [out_shape_app_clean comm b1 b2 hc, shapeCard_app]

/-- BladeTransport.v `nondecr_cons_intro`. -/
theorem nondecr_cons_intro (a : ℕ) (t : List ℕ) (hf : ∀ x, x ∈ t → a ≤ x) (hn : nondecr t) :
    nondecr (a :: t) := by
  cases t with
  | nil => trivial
  | cons b t => exact ⟨hf b (by simp), hn⟩

/-- BladeTransport.v `nondecr_firstn`. -/
theorem nondecr_firstn (t : List ℕ) (n : ℕ) (h : nondecr t) : nondecr (t.take n) := by
  induction t generalizing n with
  | nil => rwa [List.take_nil]
  | cons a t ih =>
    cases n with
    | zero => trivial
    | succ n =>
      exact nondecr_cons_intro a _ (fun x hx => nondecr_lb a t h x (List.mem_of_mem_take hx))
        (ih n (nondecr_tail a t h))

/-- BladeTransport.v `nondecr_skipn`. -/
theorem nondecr_skipn (t : List ℕ) (n : ℕ) (h : nondecr t) : nondecr (t.drop n) := by
  induction t generalizing n with
  | nil => rwa [List.drop_nil]
  | cons a t ih =>
    cases n with
    | zero => exact h
    | succ n => exact ih n (nondecr_tail a t h)

/-- BladeTransport.v `enum_split_incl`: one sorted block splits into two sorted blocks. -/
theorem enum_split_incl (m1 m2 l u : ℕ) (t : List ℕ) (ht : t ∈ enum (m1 + m2) l u) :
    t ∈ enumShape [⟨m1, l, u⟩, ⟨m2, l, u⟩] := by
  obtain ⟨⟨hl, hf⟩, hn⟩ := (canonical_iff_nondecr _ _ _ _).mp (enum_sound _ _ _ _ ht)
  refine (in_enumShape_app [⟨m1, l, u⟩] [⟨m2, l, u⟩] t).mpr
    ⟨t.take m1, t.drop m1, ?_, ?_, (List.take_append_drop m1 t).symm⟩
  · rw [enumShape_single_eq]
    exact enum_complete _ _ _ _ ((canonical_iff_nondecr _ _ _ _).mpr
      ⟨⟨List.length_take_of_le (by omega), fun x hx => hf x (List.mem_of_mem_take hx)⟩,
        nondecr_firstn t m1 hn⟩)
  · rw [enumShape_single_eq]
    exact enum_complete _ _ _ _ ((canonical_iff_nondecr _ _ _ _).mpr
      ⟨⟨by rw [List.length_drop, hl, Nat.add_sub_cancel_left], fun x hx => hf x (List.mem_of_mem_drop hx)⟩,
        nondecr_skipn t m1 hn⟩)

/-- BladeTransport.v `groupCard_merge_le`. -/
theorem groupCard_merge_le (m1 m2 l u : ℕ) :
    groupCard ⟨m1 + m2, l, u⟩ ≤ groupCard ⟨m1, l, u⟩ * groupCard ⟨m2, l, u⟩ := by
  have h : groupCard ⟨m1, l, u⟩ * groupCard ⟨m2, l, u⟩ =
      shapeCard [⟨m1, l, u⟩, ⟨m2, l, u⟩] := by simp [shapeCard]
  rw [h, groupCard_length, shapeCard_is_length]
  exact (enum_NoDup _ _ _).length_le_of_subset fun t ht => enum_split_incl m1 m2 l u t ht

/-- BladeTransport.v `gmerge_snoc`. -/
theorem gmerge_snoc (G : List grp) (g h : grp) (H : List grp) :
    gmerge (G ++ [g]) (h :: H) = G ++ gmerge [g] (h :: H) := by
  induction G with
  | nil => rfl
  | cons a G ih =>
    cases G with
    | nil => rfl
    | cons b G => exact congrArg (a :: ·) ih

/-- BladeTransport.v `shapeCard_concat_map`. -/
theorem shapeCard_concat_map {A : Type} (f : A → Blade.DMWF.Shape) (l : List A) :
    shapeCard (l.map f).flatten = (l.map fun a => shapeCard (f a)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.flatten_cons, shapeCard_app, ih, List.map_cons, List.prod_cons]

/-- BladeTransport.v `dshape_merge`. -/
theorem dshape_merge (g h : grp) (e : g.g_shape = h.g_shape) :
    dshape ⟨g.g_name, g.g_shape, g.g_mult + h.g_mult⟩ = dshape g ++ dshape h := by
  simp only [dshape, List.replicate_add, List.flatten_append, e]

/-- BladeTransport.v `merge_card_le`. -/
theorem merge_card_le (comm : Bool) (g h : grp) (hs : same_grp g h = true) :
    shapeCard (group_shape comm ⟨g.g_name, g.g_shape, g.g_mult + h.g_mult⟩) ≤
      shapeCard (group_shape comm g) * shapeCard (group_shape comm h) := by
  obtain ⟨_, esh⟩ := (same_grp_iff g h).mp hs
  have hgm : grouped comm ⟨g.g_name, g.g_shape, g.g_mult + h.g_mult⟩ = grouped comm g := rfl
  have hgh : grouped comm h = grouped comm g := by rw [grouped, ← esh, ← grouped]
  cases e : grouped comm g with
  | true =>
    obtain ⟨_, c, hc, _⟩ := grouped_true comm g e
    rw [group_shape_grouped comm _ c (hgm.trans e) hc, group_shape_grouped comm g c e hc,
      group_shape_grouped comm h c (hgh.trans e) (esh ▸ hc)]
    simpa [shapeCard] using groupCard_merge_le g.g_mult h.g_mult c.ix_l c.ix_u
  | false =>
    rw [group_shape_ungrouped comm _ (hgm.trans e), group_shape_ungrouped comm g e,
      group_shape_ungrouped comm h (hgh.trans e), dshape_merge g h esh, shapeCard_app]

/-- BladeTransport.v `gmerge_nil_r`. -/
theorem gmerge_nil_r (G : List grp) : gmerge G [] = G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    cases G with
    | nil => rfl
    | cons g2 G => exact congrArg (g :: ·) ih

/-- BladeTransport.v `shapeCard_product_seam`: the orbit count of a product never exceeds the
product of the factors' counts; gluing the seam can only enlarge the group. -/
theorem shapeCard_product_seam (comm : Bool) (b1 b2 : List (ℕ × Blade.DMWF.Shape)) :
    shapeCard (out_shape comm (b1 ++ b2)) ≤
      shapeCard (out_shape comm b1) * shapeCard (out_shape comm b2) := by
  rw [out_shape_app, out_shape, out_shape]
  cases rle b2 with
  | nil => simp [gmerge_nil_r, shapeCard]
  | cons h H =>
    rcases List.eq_nil_or_concat (rle b1) with e | ⟨G, g, e⟩
    · simp [e, gmerge, shapeCard]
    · rw [List.concat_eq_append] at e
      rw [e, gmerge_snoc, shapeCard_concat_map, shapeCard_concat_map, shapeCard_concat_map]
      simp only [List.map_append, List.prod_append, gmerge, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, Nat.mul_one]
      split_ifs with es
      · rw [List.map_cons, List.prod_cons, Nat.mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (merge_card_le comm g h es)
      · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Nat.mul_assoc]

/-- BladeTransport.v `den_shape_comp`: a deferred computation denotes an array of exactly its
typed shape. -/
theorem den_shape_comp (G : tenv) (rho : venv) (c : expr) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty G c (TComp s)) : (den rho c).1 = s := by
  obtain ⟨k, _, hd⟩ := eval_sound G rho (ECompute c) s hok (.T_Compute c s ht)
  rw [den] at hd
  rw [hd]

/-- BladeTransport.v `bind_names_app`. -/
theorem bind_names_app (G : tenv) (xs1 xs2 : List ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (hb : bind_names G (xs1 ++ xs2) = some b) :
    ∃ b1 b2, bind_names G xs1 = some b1 ∧ bind_names G xs2 = some b2 ∧ b = b1 ++ b2 := by
  induction xs1 generalizing b with
  | nil => exact ⟨[], b, rfl, hb, rfl⟩
  | cons y xs1 ih =>
    obtain ⟨s, b', h1, h2, rfl⟩ := bind_names_cons hb
    obtain ⟨b1, b2, e1, e2, rfl⟩ := ih b' h2
    exact ⟨(y, s) :: b1, b2, by rw [bind_names, h1, e1], e2, rfl⟩

/-- BladeTransport.v `method_product_transport`: `<*>` as a typed law. -/
theorem method_product_transport (G : tenv) (rho : venv) (xs1 xs2 : List ℕ) (f : kernel)
    (s : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty G (EAppM (EMethod (xs1 ++ xs2)) f) (TComp s)) :
    ∃ b1 b2, bind_names G xs1 = some b1 ∧ bind_names G xs2 = some b2 ∧
      (den rho (EAppM (EMethod (xs1 ++ xs2)) f)).1 = s ∧
      s = ((gmerge (rle b1) (rle b2)).map (group_shape f.k_comm)).flatten ∧
      shapeCard s ≤ shapeCard (out_shape f.k_comm b1) * shapeCard (out_shape f.k_comm b2) ∧
      (seam_clean b1 b2 →
        s = out_shape f.k_comm b1 ++ out_shape f.k_comm b2 ∧
          shapeCard s =
            shapeCard (out_shape f.k_comm b1) * shapeCard (out_shape f.k_comm b2)) := by
  have hd := den_shape_comp G rho _ s hok ht
  obtain ⟨b, hb, _, _, rfl⟩ := ty_appM_method _ _ _ _ ht
  obtain ⟨b1, b2, h1, h2, rfl⟩ := bind_names_app G xs1 xs2 b hb
  exact ⟨b1, b2, h1, h2, hd, out_shape_app _ _ _, shapeCard_product_seam _ _ _,
    fun hc => ⟨out_shape_app_clean _ _ _ hc, shapeCard_product_clean _ _ _ hc⟩⟩

/-! ## Part B. `zip` -/

/-- BladeTransport.v `bind_names_names`. -/
theorem bind_names_names (G : tenv) (xs : List ℕ) (b : List (ℕ × Blade.DMWF.Shape))
    (hb : bind_names G xs = some b) : b.map Prod.fst = xs := by
  induction xs generalizing b with
  | nil =>
    rw [bind_names, Option.some.injEq] at hb
    subst hb
    rfl
  | cons y xs ih =>
    obtain ⟨s, b', _, h2, rfl⟩ := bind_names_cons hb
    rw [List.map_cons, ih b' h2]

/-- BladeTransport.v `zip_transport`: the group of a co-iteration is the operands' own group,
whatever the arity, and its canonical read is the diagonal of the operands' reads. -/
theorem zip_transport (G : tenv) (rho : venv) (xs : List ℕ) (f : kernel) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty G (EAppM (EZip xs) f) (TComp s)) :
    (den rho (EAppM (EZip xs) f)).1 = s ∧
      (∀ x, x ∈ xs → (rd rho x).1 = s) ∧
      (∀ x, x ∈ xs → shapeCard (den rho (EAppM (EZip xs) f)).1 = shapeCard (rd rho x).1) ∧
      (∀ t, qread (den rho (EAppM (EZip xs) f)) t =
        f.k_body fun p => (xs.map fun x => qread (rd rho x) t).getD p 0) := by
  have hd := den_shape_comp G rho _ s hok ht
  obtain ⟨b, hb, _, hall, _, _⟩ := ty_appM_zip _ _ _ _ ht
  have hn := bind_names_names G xs b hb
  have hop : ∀ x, x ∈ xs → (rd rho x).1 = s := by
    intro x hx
    rw [← hn] at hx
    obtain ⟨⟨y, s'⟩, hin, rfl⟩ := List.mem_map.mp hx
    exact (binding_shapes G rho xs b hok hb y s' hin).trans (hall (y, s') hin)
  refine ⟨hd, hop, fun x hx => by rw [hd, hop x hx], fun t => ?_⟩
  have el : zvals (as_of (rd rho) b) (scanon s t) = xs.map fun x => qread (rd rho x) t := by
    conv_rhs => rw [← hn]
    rw [zvals, as_of, List.map_map, List.map_map]
    refine List.map_congr_left fun p hp => ?_
    have hx : p.1 ∈ xs := by
      rw [← hn]
      exact List.mem_map_of_mem hp
    simp only [Function.comp_apply, qread, hop p.1 hx]
  rw [qread, hd, ← el]
  simp only [den, bind_arrs_as_of G rho xs b hok hb]
  rfl

/-! ## Part C. The elementwise pipe -/

/-- BladeTransport.v `pipe_typed_inv`. -/
theorem pipe_typed_inv (G : tenv) (e : expr) (g : ℕ → ℕ) (t : ty) (h : has_ty G (EPipe e g) t) :
    has_ty G e t := by
  cases h with
  | T_PipeC _ _ _ h => exact h
  | T_PipeA _ _ _ h => exact h

/-- BladeTransport.v `pipe_transport`: the group of the first stage; the canonical read commutes
with every elementwise stage. -/
theorem pipe_transport (rho : venv) (e : expr) (g : ℕ → ℕ) :
    (den rho (EPipe e g)).1 = (den rho e).1 ∧
      (∀ t, qread (den rho (EPipe e g)) t = g (qread (den rho e) t)) ∧
      veval (den rho (EPipe e g)) = (veval (den rho e)).map g :=
  ⟨rfl, fun _ => rfl, compose_apply_duality (den rho e) g⟩

/-- BladeTransport.v `pipe_typed_transport`. -/
theorem pipe_typed_transport (G : tenv) (rho : venv) (e : expr) (g : ℕ → ℕ)
    (s : Blade.DMWF.Shape) (hok : env_ok G rho) (ht : has_ty G (EPipe e g) (TComp s)) :
    has_ty G e (TComp s) ∧ (den rho (EPipe e g)).1 = s ∧ (den rho e).1 = s := by
  have he := pipe_typed_inv G e g _ ht
  have hd := den_shape_comp G rho e s hok he
  exact ⟨he, hd, hd⟩

/-- BladeTransport.v `pipe_object_prog`: the object's program for a pipe asks the same questions
and maps the answers. -/
theorem pipe_object_prog (s : Blade.DMWF.Shape) (k : List ℕ → ℕ) (g : ℕ → ℕ) :
    run (object_prog s) (fun t => g (k t)) = (run (object_prog s) k).map g ∧
      trace (object_prog s) (fun t => g (k t)) = trace (object_prog s) k := by
  rw [object_prog_run, object_prog_run, object_prog_trace, object_prog_trace]
  refine ⟨?_, rfl⟩
  simp only [veval, List.map_map]
  rfl

/-! ## Part D. Parallel composition and fusion: a small pair layer -/

/-- BladeTransport.v `comp2`: `Par c1 c2` is `c1 <&> c2`; `Fuse xs f1 f2` is
`(method_for(xs) <@> f1) <&!> (method_for(xs) <@> f2)`. -/
inductive comp2 : Type
  | Par : expr → expr → comp2
  | Fuse : List ℕ → kernel → kernel → comp2

/-- BladeTransport.v `ty2`. -/
inductive ty2 : Type
  | TPair : Blade.DMWF.Shape → Blade.DMWF.Shape → ty2

open comp2 ty2

/-- BladeTransport.v `has_ty2`. -/
inductive has_ty2 (G : tenv) : comp2 → ty2 → Prop
  | T_Par : ∀ c1 c2 s1 s2, has_ty G c1 (TComp s1) → has_ty G c2 (TComp s2) →
      has_ty2 G (Par c1 c2) (TPair s1 s2)
  | T_Fuse : ∀ xs b f1 f2, bind_names G xs = some b → kwf f1 → kwf f2 →
      f1.k_arity = b.length → f2.k_arity = b.length →
      has_ty2 G (Fuse xs f1 f2)
        (TPair (out_shape (f1.k_comm && f2.k_comm) b) (out_shape (f1.k_comm && f2.k_comm) b))

/-- BladeTransport.v `den2`. -/
def den2 (rho : venv) : comp2 → Arr ℕ × Arr ℕ
  | Par c1 c2 => (den rho c1, den rho c2)
  | Fuse xs f1 f2 =>
    match bind_arrs rho xs with
    | some l => ((out_shape (f1.k_comm && f2.k_comm) (shapes_of l), apply_kernel f1 l),
        (out_shape (f1.k_comm && f2.k_comm) (shapes_of l), apply_kernel f2 l))
    | none => (dflt, dflt)

/-- BladeTransport.v `par_flat`: the flattened pair, one array over the concatenated shape. -/
def par_flat (A B : Arr ℕ) : Arr (ℕ × ℕ) :=
  (A.1 ++ B.1, fun t => (A.2 (t.take (swidth A.1)), B.2 (t.drop (swidth A.1))))

/-- BladeTransport.v `scanon_length_w`. -/
theorem scanon_length_w (s : Blade.DMWF.Shape) (t : List ℕ) (hl : t.length = swidth s) :
    (scanon s t).length = swidth s := by
  induction s generalizing t with
  | nil => rfl
  | cons c s ih =>
    have h : t.length = c.ix_r + swidth s := hl
    rw [scanon, List.length_append, isort_length, List.length_take,
      ih _ (by rw [List.length_drop]; omega)]
    change _ = c.ix_r + swidth s
    omega

/-- BladeTransport.v `par_group_product`: `σ(C1 <&> C2) = σ(C1) × σ(C2)`. -/
theorem par_group_product (G : tenv) (rho : venv) (c1 c2 : expr) (s1 s2 : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty2 G (Par c1 c2) (TPair s1 s2)) :
    (den2 rho (Par c1 c2)).1.1 = s1 ∧ (den2 rho (Par c1 c2)).2.1 = s2 ∧
      (par_flat (den rho c1) (den rho c2)).1 = s1 ++ s2 ∧
      shapeCard (s1 ++ s2) = shapeCard s1 * shapeCard s2 ∧
      (∀ t1 t2 t1' t2' : List ℕ, t1.length = swidth s1 → t1'.length = swidth s1 →
        (block_perm (s1 ++ s2) (t1 ++ t2) (t1' ++ t2') ↔
          block_perm s1 t1 t1' ∧ block_perm s2 t2 t2')) ∧
      (∀ t1 t2 : List ℕ, t1.length = swidth s1 →
        qread (par_flat (den rho c1) (den rho c2)) (t1 ++ t2) =
          (qread (den rho c1) t1, qread (den rho c2) t2)) := by
  cases ht with
  | T_Par _ _ _ _ h1 h2 =>
    have e1 := den_shape_comp G rho c1 s1 hok h1
    have e2 := den_shape_comp G rho c2 s2 hok h2
    refine ⟨e1, e2, by rw [par_flat, e1, e2], shapeCard_app s1 s2,
      fun t1 t2 t1' t2' l1 l1' => block_perm_app s1 s2 t1 t2 t1' t2' l1 l1', fun t1 t2 l1 => ?_⟩
    have l := scanon_length_w s1 t1 l1
    simp only [qread, par_flat, e1, e2]
    rw [scanon_app s1 s2 t1 t2 l1.symm, List.take_left' l, List.drop_left' l]

/-- BladeTransport.v `apply_kernel_canon_meet`: a kernel may be read on any traversal at least as
fine as its licence. -/
theorem apply_kernel_canon_meet (c : Bool) (f : kernel) (ro : ℕ → Arr ℕ)
    (b : List (ℕ × Blade.DMWF.Shape)) (t : List ℕ) (hwf : kwf f) (har : f.k_arity = b.length)
    (hro : ∀ x s, (x, s) ∈ b → (ro x).1 = s) (ht : t ∈ enumShape (dense_shape b))
    (hc : c = true → f.k_comm = true) :
    apply_kernel f (as_of ro b) (scanon (out_shape c b) t) = apply_kernel f (as_of ro b) t := by
  cases c with
  | true =>
    rw [← hc rfl]
    exact (apply_kernel_canon f ro b t hwf har hro ht).2
  | false => rw [comm_license_needed, scanon_fixes _ _ ht]

/-- BladeTransport.v `fuse_meet`: both outputs of a fusion carry one shape, the `out_shape` of the
conjunction of the licences. -/
theorem fuse_meet (G : tenv) (xs : List ℕ) (f1 f2 : kernel) (s1 s2 : Blade.DMWF.Shape)
    (ht : has_ty2 G (Fuse xs f1 f2) (TPair s1 s2)) :
    ∃ b, bind_names G xs = some b ∧ s1 = s2 ∧ s1 = out_shape (f1.k_comm && f2.k_comm) b ∧
      (f1.k_comm = f2.k_comm → s1 = out_shape f1.k_comm b ∧ s2 = out_shape f2.k_comm b) ∧
      (f1.k_comm = false ∨ f2.k_comm = false → s1 = dense_shape b) := by
  cases ht with
  | T_Fuse _ b _ _ hb _ _ _ _ =>
    refine ⟨b, hb, rfl, rfl, fun e => ?_, fun h => ?_⟩
    · rw [e, Bool.and_self]
      exact ⟨rfl, rfl⟩
    · rw [← comm_license_needed]
      rcases h with e | e <;> simp [e]

/-- BladeTransport.v `fuse_is_par`: at every cell of the dense output the canonical reads of the
two fused outputs are those of the two separate applications. -/
theorem fuse_is_par (G : tenv) (rho : venv) (xs : List ℕ) (f1 f2 : kernel)
    (s1 s2 : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty2 G (Fuse xs f1 f2) (TPair s1 s2)) :
    ∃ b, bind_names G xs = some b ∧
      (den2 rho (Fuse xs f1 f2)).1.1 = s1 ∧ (den2 rho (Fuse xs f1 f2)).2.1 = s2 ∧
      ∀ t, t ∈ enumShape (dense_shape b) →
        qread (den2 rho (Fuse xs f1 f2)).1 t = qread (den rho (EAppM (EMethod xs) f1)) t ∧
          qread (den2 rho (Fuse xs f1 f2)).2 t = qread (den rho (EAppM (EMethod xs) f2)) t := by
  cases ht with
  | T_Fuse _ b _ _ hb hw1 hw2 ha1 ha2 =>
    have hsh := binding_shapes G rho xs b hok hb
    simp only [den2, den, bind_arrs_as_of G rho xs b hok hb, shapes_of_as_of _ _ hsh]
    refine ⟨b, hb, trivial, trivial, fun t hdt => ⟨?_, ?_⟩⟩
    · exact (apply_kernel_canon_meet _ f1 (rd rho) b t hw1 ha1 hsh hdt fun e =>
        (Bool.and_eq_true_iff.mp e).1).trans
          (apply_kernel_canon f1 (rd rho) b t hw1 ha1 hsh hdt).2.symm
    · exact (apply_kernel_canon_meet _ f2 (rd rho) b t hw2 ha2 hsh hdt fun e =>
        (Bool.and_eq_true_iff.mp e).2).trans
          (apply_kernel_canon f2 (rd rho) b t hw2 ha2 hsh hdt).2.symm

/-- BladeTransport.v `pbind`: sequencing oracle programs. -/
def pbind {Q A O1 O2 : Type} : prog Q A O1 → (O1 → prog Q A O2) → prog Q A O2
  | .Ret o, K => K o
  | .Ask q c, K => .Ask q fun a => pbind (c a) K

/-- BladeTransport.v `pbind_run`. -/
theorem pbind_run {Q A O1 O2 : Type} (P : prog Q A O1) (K : O1 → prog Q A O2) (k : Q → A) :
    run (pbind P K) k = run (K (run P k)) k := by
  induction P with
  | Ret o => rfl
  | Ask q c ih => exact ih (k q)

/-- BladeTransport.v `pbind_trace`. -/
theorem pbind_trace {Q A O1 O2 : Type} (P : prog Q A O1) (K : O1 → prog Q A O2) (k : Q → A) :
    trace (pbind P K) k = trace P k ++ trace (K (run P k)) k := by
  induction P with
  | Ret o => rfl
  | Ask q c ih => exact congrArg (q :: ·) (ih (k q))

/-- BladeTransport.v `par_prog`: the unfused pair, two traversals, the oracle told which
kernel. -/
def par_prog (s1 s2 : Blade.DMWF.Shape) : prog (Bool × List ℕ) ℕ (List ℕ × List ℕ) :=
  pbind (ask_all ((enumShape s1).map (Prod.mk false)) []) fun r1 =>
    pbind (ask_all ((enumShape s2).map (Prod.mk true)) []) fun r2 => .Ret (r1, r2)

/-- BladeTransport.v `par_oracle`. -/
def par_oracle (k1 k2 : List ℕ → ℕ) (q : Bool × List ℕ) : ℕ := if q.1 then k2 q.2 else k1 q.2

/-- BladeTransport.v `fused_prog`: the fused pair, one traversal, both kernels answered at each
tuple. -/
def fused_prog (s : Blade.DMWF.Shape) : prog (List ℕ) (ℕ × ℕ) (List (ℕ × ℕ)) := object_prog s

/-- BladeTransport.v `fused_oracle`. -/
def fused_oracle (k1 k2 : List ℕ → ℕ) (t : List ℕ) : ℕ × ℕ := (k1 t, k2 t)

/-- BladeTransport.v `par_prog_spec`. -/
theorem par_prog_spec (s1 s2 : Blade.DMWF.Shape) (k1 k2 : List ℕ → ℕ) :
    run (par_prog s1 s2) (par_oracle k1 k2) = (veval (s1, k1), veval (s2, k2)) ∧
      (trace (par_prog s1 s2) (par_oracle k1 k2)).length = shapeCard s1 + shapeCard s2 := by
  constructor
  · rw [par_prog, pbind_run, pbind_run, run, ask_all_run, ask_all_run, List.map_map, List.map_map]
    rfl
  · rw [par_prog, pbind_trace, pbind_trace, trace, ask_all_trace, ask_all_trace, List.append_nil,
      List.length_append, List.length_map, List.length_map, shapeCard_is_length,
      shapeCard_is_length]

/-- BladeTransport.v `fusion_one_traversal`: the fused program computes both outputs and visits
each orbit representative once. -/
theorem fusion_one_traversal (s : Blade.DMWF.Shape) (k1 k2 : List ℕ → ℕ) :
    run (fused_prog s) (fused_oracle k1 k2) = (veval (s, k1)).zip (veval (s, k2)) ∧
      (run (fused_prog s) (fused_oracle k1 k2)).map Prod.fst = veval (s, k1) ∧
      (run (fused_prog s) (fused_oracle k1 k2)).map Prod.snd = veval (s, k2) ∧
      (trace (fused_prog s) (fused_oracle k1 k2)).length = shapeCard s ∧
      (trace (par_prog s s) (par_oracle k1 k2)).length = 2 * shapeCard s := by
  rw [fused_prog, object_prog_run]
  refine ⟨List.zip_map'.symm, ?_, ?_, object_work s _, ?_⟩
  · rw [veval, List.map_map]
    rfl
  · rw [veval, List.map_map]
    rfl
  · rw [(par_prog_spec s s k1 k2).2, Nat.two_mul]

/-- BladeTransport.v `fusion_traversals_never_cost`: the fused traversal is one of the two
separate ones. -/
theorem fusion_traversals_never_cost (c1 c2 : Bool) (b : List (ℕ × Blade.DMWF.Shape)) :
    shapeCard (out_shape (c1 && c2) b) ≤
      shapeCard (out_shape c1 b) + shapeCard (out_shape c2 b) := by
  cases c1 <;> cases c2 <;> simp

/-- BladeTransport.v `fuse_object_prog`: the fused object program of a typed fusion. -/
theorem fuse_object_prog (G : tenv) (rho : venv) (xs : List ℕ) (f1 f2 : kernel)
    (s1 s2 : Blade.DMWF.Shape) (hok : env_ok G rho)
    (ht : has_ty2 G (Fuse xs f1 f2) (TPair s1 s2)) :
    ∃ b, bind_names G xs = some b ∧ s1 = out_shape (f1.k_comm && f2.k_comm) b ∧
      run (fused_prog s1) (fused_oracle (apply_kernel f1 (as_of (rd rho) b))
          (apply_kernel f2 (as_of (rd rho) b))) =
        (veval (den2 rho (Fuse xs f1 f2)).1).zip (veval (den2 rho (Fuse xs f1 f2)).2) ∧
      (trace (fused_prog s1) (fused_oracle (apply_kernel f1 (as_of (rd rho) b))
          (apply_kernel f2 (as_of (rd rho) b)))).length = shapeCard s1 ∧
      (trace (par_prog (out_shape f1.k_comm b) (out_shape f2.k_comm b))
          (par_oracle (apply_kernel f1 (as_of (rd rho) b))
            (apply_kernel f2 (as_of (rd rho) b)))).length =
        shapeCard (out_shape f1.k_comm b) + shapeCard (out_shape f2.k_comm b) ∧
      (f1.k_comm = f2.k_comm →
        shapeCard (out_shape f1.k_comm b) + shapeCard (out_shape f2.k_comm b) =
          2 * shapeCard s1) := by
  cases ht with
  | T_Fuse _ b _ _ hb hw1 hw2 ha1 ha2 =>
    have hsh := shapes_of_as_of _ _ (binding_shapes G rho xs b hok hb)
    have hf := fusion_one_traversal (out_shape (f1.k_comm && f2.k_comm) b)
      (apply_kernel f1 (as_of (rd rho) b)) (apply_kernel f2 (as_of (rd rho) b))
    refine ⟨b, hb, rfl, ?_, hf.2.2.2.1, (par_prog_spec _ _ _ _).2, fun e => ?_⟩
    · simp only [den2, bind_arrs_as_of G rho xs b hok hb, hsh]
      exact hf.1
    · rw [e, Bool.and_self, Nat.two_mul]

/-- BladeTransport.v `step2`: a parallel pair hands each side to `compute`; a fused pair runs one
traversal producing both arrays. -/
inductive step2 (rho : venv) : comp2 → expr × expr → Prop
  | S2_Par : ∀ c1 c2, step2 rho (Par c1 c2) (ECompute c1, ECompute c2)
  | S2_Fuse : ∀ xs f1 f2 l, bind_arrs rho xs = some l →
      step2 rho (Fuse xs f1 f2)
        (EArr (out_shape (f1.k_comm && f2.k_comm) (shapes_of l)) (apply_kernel f1 l),
          EArr (out_shape (f1.k_comm && f2.k_comm) (shapes_of l)) (apply_kernel f2 l))

/-- BladeTransport.v `pair_sound`: progress, preservation and denotation for the pair layer. -/
theorem pair_sound (G : tenv) (rho : venv) (c : comp2) (s1 s2 : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty2 G c (TPair s1 s2)) :
    ∃ e1 e2, step2 rho c (e1, e2) ∧ has_ty G e1 (TArr s1) ∧ has_ty G e2 (TArr s2) ∧
      den rho e1 = (den2 rho c).1 ∧ den rho e2 = (den2 rho c).2 ∧
      ∃ k1 k2, Surface.star rho e1 (EArr s1 k1) ∧ Surface.star rho e2 (EArr s2 k2) := by
  have hev : ∀ e1 e2, has_ty G e1 (TArr s1) → has_ty G e2 (TArr s2) →
      ∃ k1 k2, Surface.star rho e1 (EArr s1 k1) ∧ Surface.star rho e2 (EArr s2 k2) := by
    intro e1 e2 h1 h2
    obtain ⟨k1, st1, _⟩ := eval_sound G rho e1 s1 hok h1
    obtain ⟨k2, st2, _⟩ := eval_sound G rho e2 s2 hok h2
    exact ⟨k1, k2, st1, st2⟩
  cases ht with
  | T_Par c1 c2 _ _ h1 h2 =>
    have t1 := has_ty.T_Compute c1 s1 h1
    have t2 := has_ty.T_Compute c2 s2 h2
    exact ⟨_, _, .S2_Par c1 c2, t1, t2, rfl, rfl, hev _ _ t1 t2⟩
  | T_Fuse xs b f1 f2 hb hw1 hw2 ha1 ha2 =>
    have hl := bind_arrs_as_of G rho xs b hok hb
    have es := shapes_of_as_of _ _ (binding_shapes G rho xs b hok hb)
    have hst := step2.S2_Fuse xs f1 f2 _ hl
    rw [es] at hst
    refine ⟨_, _, hst, .T_Arr _ _, .T_Arr _ _, ?_, ?_, hev _ _ (.T_Arr _ _) (.T_Arr _ _)⟩
    · simp only [den, den2, hl, es]
    · simp only [den, den2, hl, es]

/-! ## Part E. The orbit work of a composed computation -/

/-- BladeTransport.v `enum_group_in_dshape`. -/
theorem enum_group_in_dshape (c : Bool) (g : grp) (t : List ℕ)
    (ht : t ∈ enumShape (group_shape c g)) : t ∈ enumShape (dshape g) := by
  cases e : grouped c g with
  | true =>
    obtain ⟨_, d, hs, hr⟩ := grouped_true c g e
    rw [group_shape_grouped c g d e hs, enumShape_single_eq] at ht
    rw [dshape, hs, List.flatten_replicate_singleton, enumShape_repeat1 d _ _ hr]
    exact canonical_dense _ _ _ _ (enum_sound _ _ _ _ ht)
  | false => rwa [group_shape_ungrouped c g e] at ht

/-- BladeTransport.v `enum_out_in_dense`: every cell the typed output stores is a cell of the
dense output. -/
theorem enum_out_in_dense (c : Bool) (b : List (ℕ × Blade.DMWF.Shape)) (t : List ℕ)
    (ht : t ∈ enumShape (out_shape c b)) : t ∈ enumShape (dense_shape b) := by
  rw [dense_shape_groups]
  rw [out_shape] at ht
  generalize rle b = gs at ht ⊢
  induction gs generalizing t with
  | nil => exact ht
  | cons g gs ih =>
    rw [List.map_cons, List.flatten_cons] at ht ⊢
    obtain ⟨t1, t2, h1, h2, rfl⟩ := (in_enumShape_app _ _ _).mp ht
    exact (in_enumShape_app _ _ _).mpr ⟨t1, t2, enum_group_in_dshape c g t1 h1, ih t2 h2, rfl⟩

/-- BladeTransport.v `quotient_never_costs`. -/
theorem quotient_never_costs (c : Bool) (b : List (ℕ × Blade.DMWF.Shape)) :
    shapeCard (out_shape c b) ≤ shapeCard (dense_shape b) := by
  rw [shapeCard_is_length, shapeCard_is_length]
  exact (enumShape_NoDup _).length_le_of_subset fun t ht => enum_out_in_dense c b t ht

/-- BladeTransport.v `fusion_evaluations`: fusion never saves kernel evaluations, and costs some
when the licences disagree. -/
theorem fusion_evaluations (c1 c2 : Bool) (b : List (ℕ × Blade.DMWF.Shape)) :
    shapeCard (out_shape c1 b) + shapeCard (out_shape c2 b) ≤
        2 * shapeCard (out_shape (c1 && c2) b) ∧
      (c1 = c2 → shapeCard (out_shape c1 b) + shapeCard (out_shape c2 b) =
        2 * shapeCard (out_shape (c1 && c2) b)) := by
  have hq := quotient_never_costs true b
  rw [← comm_license_needed] at hq
  constructor
  · cases c1 <;> cases c2 <;> simp only [Bool.and_true, Bool.and_false] <;> omega
  · rintro rfl
    rw [Bool.and_self, Nat.two_mul]

/-- BladeTransport.v `agree`: agreement on the transversal. -/
def agree (A B : Arr ℕ) : Prop := A.1 = B.1 ∧ ∀ t, t ∈ enumShape A.1 → A.2 t = B.2 t

/-- BladeTransport.v `agree_refl`. -/
theorem agree_refl (A : Arr ℕ) : agree A A := ⟨rfl, fun _ _ => rfl⟩

/-- BladeTransport.v `agree_veval`. -/
theorem agree_veval (A B : Arr ℕ) (h : agree A B) : veval A = veval B := by
  rw [veval, veval, ← h.1]
  exact List.map_congr_left h.2

/-- BladeTransport.v `agree_nth`. -/
theorem agree_nth (j : ℕ) (prev prev' : List (Arr ℕ)) (h : List.Forall₂ agree prev prev') :
    agree (prev.getD j dflt) (prev'.getD j dflt) := by
  induction h generalizing j with
  | nil => exact agree_refl _
  | cons hab _ ih =>
    cases j with
    | zero => exact hab
    | succ j => exact ih j

/-- BladeTransport.v `op_agree`. -/
def op_agree (p p' : ℕ × Arr ℕ) : Prop := p.1 = p'.1 ∧ agree p.2 p'.2

/-- BladeTransport.v `vals_agree`: operands that agree give the same kernel arguments at every
dense cell. -/
theorem vals_agree (l l' : List (ℕ × Arr ℕ)) (h : List.Forall₂ op_agree l l') (t : List ℕ)
    (ht : t ∈ enumShape (dense_shape (shapes_of l))) : vals l t = vals l' t := by
  induction h generalizing t with
  | nil => rfl
  | @cons p p' l l' hp _ ih =>
    obtain ⟨x, A⟩ := p
    obtain ⟨x', A'⟩ := p'
    obtain ⟨_, es, ek⟩ := hp
    obtain ⟨t1, t2, h1, h2, rfl⟩ :=
      (in_enumShape_app A.1 (dense_shape (shapes_of l)) t).mp ht
    have l1 := enumShape_tuple_length _ _ h1
    have es : A.1 = A'.1 := es
    rw [vals, vals, ← es, List.take_left' l1, List.drop_left' l1, ih t2 h2]
    exact congrArg (· :: _) (ek t1 h1)

/-- BladeTransport.v `shapes_of_agree`. -/
theorem shapes_of_agree (l l' : List (ℕ × Arr ℕ)) (h : List.Forall₂ op_agree l l') :
    shapes_of l = shapes_of l' := by
  induction h with
  | nil => rfl
  | cons hp _ ih =>
    rw [shapes_of, shapes_of, List.map_cons, List.map_cons]
    exact congrArg₂ List.cons (Prod.ext hp.1 hp.2.1) ih

/-- BladeTransport.v `src`: a top-level array by name, or an earlier stage by index. -/
inductive src : Type
  | Env : ℕ → src
  | Prev : ℕ → src

open src

/-- BladeTransport.v `stage`. -/
structure stage : Type where
  /-- the kernel -/
  st_k : kernel
  /-- the operands -/
  st_srcs : List src

/-- BladeTransport.v `src_name`: a name per source, environment names and stage indices kept
apart. -/
def src_name : src → ℕ
  | Env x => 2 * x
  | Prev j => 2 * j + 1

/-- BladeTransport.v `src_arr`. -/
def src_arr (rho : venv) (prev : List (Arr ℕ)) (o : src) : ℕ × Arr ℕ :=
  (src_name o,
    match o with
    | Env x => rd rho x
    | Prev j => prev.getD j dflt)

/-- BladeTransport.v `stage_ops`. -/
def stage_ops (rho : venv) (prev : List (Arr ℕ)) (st : stage) : List (ℕ × Arr ℕ) :=
  st.st_srcs.map (src_arr rho prev)

/-- BladeTransport.v `stage_den`: the reference semantics of a stage, the surface rule's
denotation. -/
def stage_den (rho : venv) (prev : List (Arr ℕ)) (st : stage) : Arr ℕ :=
  (out_shape st.st_k.k_comm (shapes_of (stage_ops rho prev st)),
    apply_kernel st.st_k (stage_ops rho prev st))

/-- BladeTransport.v `den_pipe`. -/
def den_pipe (rho : venv) : List stage → List (Arr ℕ) → List (Arr ℕ)
  | [], prev => prev
  | st :: sts, prev => den_pipe rho sts (prev ++ [stage_den rho prev st])

/-- BladeTransport.v `src_shape`. -/
def src_shape (esh : ℕ → Blade.DMWF.Shape) (psh : List Blade.DMWF.Shape) (o : src) :
    ℕ × Blade.DMWF.Shape :=
  (src_name o,
    match o with
    | Env x => esh x
    | Prev j => psh.getD j [])

/-- BladeTransport.v `stage_shape`: static shapes, from the operand shapes alone. -/
def stage_shape (esh : ℕ → Blade.DMWF.Shape) (psh : List Blade.DMWF.Shape) (st : stage) :
    Blade.DMWF.Shape :=
  out_shape st.st_k.k_comm (st.st_srcs.map (src_shape esh psh))

/-- BladeTransport.v `pipe_shapes`. -/
def pipe_shapes (esh : ℕ → Blade.DMWF.Shape) :
    List stage → List Blade.DMWF.Shape → List Blade.DMWF.Shape
  | [], psh => psh
  | st :: sts, psh => pipe_shapes esh sts (psh ++ [stage_shape esh psh st])

/-- BladeTransport.v `orbit_work`: the sum of the stages' orbit counts. -/
def orbit_work (esh : ℕ → Blade.DMWF.Shape) (sts : List stage) : ℕ :=
  lsum ((pipe_shapes esh sts []).map shapeCard)

/-- BladeTransport.v `rsh`. -/
def rsh (rho : venv) (x : ℕ) : Blade.DMWF.Shape := (rd rho x).1

/-- BladeTransport.v `stage_den_shape`. -/
theorem stage_den_shape (rho : venv) (prev : List (Arr ℕ)) (st : stage) :
    (stage_den rho prev st).1 = stage_shape (rsh rho) (prev.map Prod.fst) st := by
  rw [stage_den, stage_shape, shapes_of, stage_ops, List.map_map]
  refine congrArg (out_shape st.st_k.k_comm) (List.map_congr_left fun o _ => Prod.ext rfl ?_)
  cases o with
  | Env x => rfl
  | Prev j => exact (List.getD_map prev dflt Prod.fst).symm

/-- BladeTransport.v `stage_ops_agree`. -/
theorem stage_ops_agree (rho : venv) (prev prev' : List (Arr ℕ)) (st : stage)
    (h : List.Forall₂ agree prev prev') :
    List.Forall₂ op_agree (stage_ops rho prev st) (stage_ops rho prev' st) := by
  rw [stage_ops, stage_ops]
  induction st.st_srcs with
  | nil => exact .nil
  | cons o os ih =>
    refine .cons ⟨rfl, ?_⟩ ih
    cases o with
    | Env x => exact agree_refl _
    | Prev j => exact agree_nth j prev prev' h

/-- BladeTransport.v `mat`: a stage materialized, its answers stored in transversal order and read
back by position. -/
def mat (s : Blade.DMWF.Shape) (ans : List ℕ) : Arr ℕ :=
  (s, fun t => ans.getD (index_of t (enumShape s)) 0)

/-- BladeTransport.v `mat_fst`. -/
theorem mat_fst (s : Blade.DMWF.Shape) (ans : List ℕ) : (mat s ans).1 = s := rfl

/-- BladeTransport.v `stage_queries`: a query is a stage index and the argument values. -/
def stage_queries (rho : venv) (prev : List (Arr ℕ)) (st : stage) : List (ℕ × List ℕ) :=
  (enumShape (stage_den rho prev st).1).map fun t => (prev.length, vals (stage_ops rho prev st) t)

/-- BladeTransport.v `stage_queries_length`. -/
theorem stage_queries_length (rho : venv) (prev : List (Arr ℕ)) (st : stage) :
    (stage_queries rho prev st).length = shapeCard (stage_den rho prev st).1 := by
  rw [stage_queries, List.length_map, shapeCard_is_length]

/-- BladeTransport.v `pipe_prog`: the composed object program. -/
def pipe_prog (rho : venv) : List stage → List (Arr ℕ) → prog (ℕ × List ℕ) ℕ (List (Arr ℕ))
  | [], prev => .Ret prev
  | st :: sts, prev =>
    pbind (ask_all (stage_queries rho prev st) []) fun ans =>
      pipe_prog rho sts (prev ++ [mat (stage_den rho prev st).1 ans])

/-- BladeTransport.v `oracle_ok`: the oracle answers stage `i`'s kernel. -/
def oracle_ok (K : ℕ × List ℕ → ℕ) (sts : List stage) (off : ℕ) : Prop :=
  ∀ (i : ℕ) (st : stage) (vs : List ℕ), sts[i]? = some st →
    K (off + i, vs) = st.st_k.k_body fun p => vs.getD p 0

/-- BladeTransport.v `oracle_ok_tail`. -/
theorem oracle_ok_tail (K : ℕ × List ℕ → ℕ) (st : stage) (sts : List stage) (off : ℕ)
    (h : oracle_ok K (st :: sts) off) : oracle_ok K sts (off + 1) := by
  intro i st' vs hi
  rw [show off + 1 + i = off + (i + 1) by omega]
  exact h (i + 1) st' vs (by simpa using hi)

/-- BladeTransport.v `pipe_prog_trace_gen`. -/
theorem pipe_prog_trace_gen (rho : venv) (sts : List stage) (prev : List (Arr ℕ))
    (K : ℕ × List ℕ → ℕ) :
    (trace (pipe_prog rho sts prev) K).length + lsum ((prev.map Prod.fst).map shapeCard) =
      lsum ((pipe_shapes (rsh rho) sts (prev.map Prod.fst)).map shapeCard) := by
  induction sts generalizing prev with
  | nil => exact Nat.zero_add _
  | cons st sts ih =>
    have h := ih (prev ++ [mat (stage_den rho prev st).1
      (run (ask_all (stage_queries rho prev st) []) K)])
    simp only [List.map_append, List.map_cons, List.map_nil, mat_fst, lsum, List.sum_append,
      List.sum_cons, List.sum_nil] at h
    rw [pipe_prog, pipe_shapes, pbind_trace, List.length_append, ask_all_trace,
      stage_queries_length, ← stage_den_shape, lsum, lsum, ← h]
    omega

/-- BladeTransport.v `pipe_prog_work`: the composed program asks the orbit work. -/
theorem pipe_prog_work (rho : venv) (sts : List stage) (K : ℕ × List ℕ → ℕ) :
    (trace (pipe_prog rho sts []) K).length = orbit_work (rsh rho) sts :=
  pipe_prog_trace_gen rho sts [] K

/-- BladeTransport.v `pipe_prog_correct_gen`: each materialized stage agrees with the reference
denotation on its transversal. -/
theorem pipe_prog_correct_gen (rho : venv) (sts : List stage) (prev prev' : List (Arr ℕ))
    (K : ℕ × List ℕ → ℕ) (hp : List.Forall₂ agree prev prev')
    (hk : oracle_ok K sts prev.length) :
    List.Forall₂ agree (run (pipe_prog rho sts prev) K) (den_pipe rho sts prev') := by
  induction sts generalizing prev prev' with
  | nil => exact hp
  | cons st sts ih =>
    rw [pipe_prog, den_pipe, pbind_run]
    refine ih _ _ (List.rel_append hp (.cons ?_ .nil)) ?_
    · have hops := stage_ops_agree rho prev prev' st hp
      have hsh := shapes_of_agree _ _ hops
      refine ⟨by rw [mat_fst, stage_den, stage_den, hsh], fun t ht => ?_⟩
      rw [mat_fst] at ht
      rw [mat, ask_all_run, List.reverse_nil, List.nil_append, stage_queries, List.map_map]
      refine (nth_index_of _ 0 t _ ht).trans ?_
      have e := hk 0 st (vals (stage_ops rho prev st) t) rfl
      rw [Nat.add_zero] at e
      refine e.trans ?_
      change _ = apply_kernel st.st_k (stage_ops rho prev' st) t
      rw [apply_kernel, ← vals_agree _ _ hops t (enum_out_in_dense _ _ t ht)]
    · rw [List.length_append]
      exact oracle_ok_tail K st sts prev.length hk

/-- BladeTransport.v `Forall2_agree_veval`. -/
theorem Forall2_agree_veval (l l' : List (Arr ℕ)) (h : List.Forall₂ agree l l') :
    l.map veval = l'.map veval := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, List.map_cons, agree_veval _ _ hab, ih]

/-- The number of denotations of a pipeline. -/
theorem den_pipe_length (rho : venv) (sts : List stage) (prev : List (Arr ℕ)) :
    (den_pipe rho sts prev).length = prev.length + sts.length := by
  induction sts generalizing prev with
  | nil => rfl
  | cons st sts ih =>
    rw [den_pipe, ih, List.length_append, List.length_cons, List.length_cons, List.length_nil]
    omega

/-- BladeTransport.v `pipeline_attains_orbit_work`: the orbit work formula, attained. -/
theorem pipeline_attains_orbit_work (rho : venv) (sts : List stage) (K : ℕ × List ℕ → ℕ)
    (hk : oracle_ok K sts 0) :
    (trace (pipe_prog rho sts []) K).length = orbit_work (rsh rho) sts ∧
      (run (pipe_prog rho sts []) K).length = sts.length ∧
      (run (pipe_prog rho sts []) K).map veval = (den_pipe rho sts []).map veval := by
  have h := pipe_prog_correct_gen rho sts [] [] K .nil hk
  refine ⟨pipe_prog_work rho sts K, ?_, Forall2_agree_veval _ _ h⟩
  rw [h.length_eq, den_pipe_length, List.length_nil, Nat.zero_add]

/-- BladeTransport.v `ren_grp`. -/
def ren_grp (r : ℕ → ℕ) (g : grp) : grp := ⟨r g.g_name, g.g_shape, g.g_mult⟩

/-- BladeTransport.v `rle_rename`: identity is by name only through equality. -/
theorem rle_rename (r : ℕ → ℕ) (hr : ∀ x y, r x = r y → x = y)
    (b : List (ℕ × Blade.DMWF.Shape)) :
    rle (b.map fun p => (r p.1, p.2)) = (rle b).map (ren_grp r) := by
  induction b with
  | nil => rfl
  | cons p b ih =>
    obtain ⟨x, s⟩ := p
    rw [List.map_cons, rle_cons, rle_cons, ih]
    cases rle b with
    | nil => rfl
    | cons g gs =>
      have he : r x = r g.g_name ↔ x = g.g_name := ⟨hr _ _, congrArg r⟩
      simp only [List.map_cons, push, ren_grp, he]
      split_ifs <;> rfl

/-- BladeTransport.v `out_shape_rename`. -/
theorem out_shape_rename (r : ℕ → ℕ) (hr : ∀ x y, r x = r y → x = y) (c : Bool)
    (b : List (ℕ × Blade.DMWF.Shape)) :
    out_shape c (b.map fun p => (r p.1, p.2)) = out_shape c b := by
  rw [out_shape, rle_rename r hr, List.map_map]
  rfl

/-- BladeTransport.v `vals_rename`. -/
theorem vals_rename (r : ℕ → ℕ) (l : List (ℕ × Arr ℕ)) (t : List ℕ) :
    vals (l.map fun p => (r p.1, p.2)) t = vals l t := by
  induction l generalizing t with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, A⟩ := p
    rw [List.map_cons, vals, vals, ih]

/-- BladeTransport.v `stage_env_is_surface`: a stage over top-level arrays is the surface
application. -/
theorem stage_env_is_surface (G : tenv) (rho : venv) (prev : List (Arr ℕ)) (k : kernel)
    (xs : List ℕ) (b : List (ℕ × Blade.DMWF.Shape)) (hok : env_ok G rho)
    (hb : bind_names G xs = some b) :
    (stage_den rho prev ⟨k, xs.map Env⟩).1 = (den rho (EAppM (EMethod xs) k)).1 ∧
      ∀ t, (stage_den rho prev ⟨k, xs.map Env⟩).2 t = (den rho (EAppM (EMethod xs) k)).2 t := by
  have eops : stage_ops rho prev ⟨k, xs.map Env⟩ =
      (as_of (rd rho) b).map fun p => (2 * p.1, p.2) := by
    rw [stage_ops, as_of, List.map_map, List.map_map]
    conv_lhs => rw [← bind_names_names G xs b hb]
    rw [List.map_map]
    rfl
  simp only [den, bind_arrs_as_of G rho xs b hok hb, stage_den, eops]
  constructor
  · rw [← out_shape_rename (fun x => 2 * x) (fun x y e => by omega) k.k_comm
      (shapes_of (as_of (rd rho) b)), shapes_of, shapes_of, List.map_map, List.map_map]
    rfl
  · intro t
    rw [apply_kernel, vals_rename fun x => 2 * x]
    rfl

/-- BladeTransport.v `two_node_pipeline`: `Out(i, j) = g(h(A i), h(A j))`. -/
def two_node_pipeline (fh fg : kernel) : List stage := [⟨fh, [Env 0]⟩, ⟨fg, [Prev 0, Prev 0]⟩]

/-- BladeTransport.v `shapeCard_idx`. -/
theorem shapeCard_idx (n : ℕ) : shapeCard [⟨1, 0, n⟩] = n := by
  simp [shapeCard, groupCard, mscard1]

/-- BladeTransport.v `two_node_pipeline_work_env`. -/
theorem two_node_pipeline_work_env (esh : ℕ → Blade.DMWF.Shape) (fh fg : kernel) (n : ℕ)
    (he : esh 0 = [⟨1, 0, n⟩]) (hg : fg.k_comm = true) :
    orbit_work esh (two_node_pipeline fh fg) = n + C (n + 1) 2 := by
  have h1 : ∀ c : Bool, out_shape c [(0, [⟨1, 0, n⟩])] = [⟨1, 0, n⟩] := by
    intro c
    cases c <;> rfl
  have hs : pipe_shapes esh (two_node_pipeline fh fg) [] =
      [[⟨1, 0, n⟩], out_shape true [(1, [⟨1, 0, n⟩]), (1, [⟨1, 0, n⟩])]] := by
    simp [two_node_pipeline, pipe_shapes, stage_shape, src_shape, src_name, he, hg, h1]
  rw [orbit_work, hs, (covariance_shape 1 n).1]
  simp only [List.map_cons, List.map_nil, lsum, List.sum_cons, List.sum_nil]
  rw [shapeCard_idx, (covariance_shape 1 n).2, Nat.add_zero]

/-- BladeTransport.v `two_node_pipeline_work`. -/
theorem two_node_pipeline_work (fh fg : kernel) (n : ℕ) (hg : fg.k_comm = true) :
    orbit_work (fun _ => [⟨1, 0, n⟩]) (two_node_pipeline fh fg) = n + C (n + 1) 2 :=
  two_node_pipeline_work_env _ fh fg n rfl hg

/-- BladeTransport.v `two_node_bound_is_orbit_work`: BladeOrbitWork's free-model class count for
the same schema is the same number. -/
theorem two_node_bound_is_orbit_work (fh fg : kernel) (n : ℕ) (hg : fg.k_comm = true) :
    let comm : ℕ → Bool := fun s => s == 1
    orbit_work (fun _ => [⟨1, 0, n⟩]) (two_node_pipeline fh fg) =
        (all_classes comm cleaf (kfree comm chash) (targets2 0 1 n)).dedup.length ∧
      (∀ P : prog qry ℕ (List ℕ),
        (∀ k, Kc comm k → run P k = (targets2 0 1 n).map (eval cleaf k)) →
        orbit_work (fun _ => [⟨1, 0, n⟩]) (two_node_pipeline fh fg) ≤
          (trace P (kfree comm chash)).length) := by
  intro comm
  rw [two_node_pipeline_work fh fg n hg]
  exact ⟨(two_node_orbit_work comm cleaf chash chash_inj
    (fun i j e => by unfold cleaf at e; omega) 0 1 rfl n).symm,
    fun P hcor => (two_node_orbit_work_nat n P hcor).1⟩

/-- BladeTransport.v `two_node_attained`. -/
theorem two_node_attained (rho : venv) (fh fg : kernel) (n : ℕ) (K : ℕ × List ℕ → ℕ)
    (hr : rsh rho 0 = [⟨1, 0, n⟩]) (hg : fg.k_comm = true)
    (hk : oracle_ok K (two_node_pipeline fh fg) 0) :
    (trace (pipe_prog rho (two_node_pipeline fh fg) []) K).length = n + C (n + 1) 2 ∧
      (run (pipe_prog rho (two_node_pipeline fh fg) []) K).map veval =
        (den_pipe rho (two_node_pipeline fh fg) []).map veval := by
  obtain ⟨hw, _, hc⟩ := pipeline_attains_orbit_work rho _ K hk
  exact ⟨hw.trans (two_node_pipeline_work_env _ fh fg n hr hg), hc⟩

/-- BladeTransport.v `pipe_prog_shape_only`: a program depends on its stages only through their
operands and licences; the kernel bodies live in the oracle. -/
theorem pipe_prog_shape_only (rho : venv) (sts sts' : List stage)
    (h : List.Forall₂
      (fun st st' : stage => st.st_srcs = st'.st_srcs ∧ st.st_k.k_comm = st'.st_k.k_comm)
      sts sts') (prev : List (Arr ℕ)) (K : ℕ × List ℕ → ℕ) :
    run (pipe_prog rho sts prev) K = run (pipe_prog rho sts' prev) K ∧
      trace (pipe_prog rho sts prev) K = trace (pipe_prog rho sts' prev) K := by
  induction h generalizing prev with
  | nil => exact ⟨rfl, rfl⟩
  | @cons st st' sts sts' hp _ ih =>
    have eo : stage_ops rho prev st = stage_ops rho prev st' := by
      rw [stage_ops, stage_ops, hp.1]
    have ed : (stage_den rho prev st).1 = (stage_den rho prev st').1 := by
      rw [stage_den, stage_den, eo, hp.2]
    have eq : stage_queries rho prev st = stage_queries rho prev st' := by
      rw [stage_queries, stage_queries, eo, ed]
    rw [pipe_prog, pipe_prog, pbind_run, pbind_run, pbind_trace, pbind_trace, eq, ed]
    exact ⟨(ih _).1, by rw [(ih _).2]⟩

/-- BladeTransport.v `tr_prog`: relabel the queries of a program. -/
def tr_prog {Q Q' O : Type} (tq : Q → Q') : prog Q ℕ O → prog Q' ℕ O
  | .Ret o => .Ret o
  | .Ask q c => .Ask (tq q) fun a => tr_prog tq (c a)

/-- BladeTransport.v `tr_prog_run`. -/
theorem tr_prog_run {Q Q' O : Type} (tq : Q → Q') (P : prog Q ℕ O) (k : Q' → ℕ) :
    run (tr_prog tq P) k = run P fun q => k (tq q) := by
  induction P with
  | Ret o => rfl
  | Ask q c ih => exact ih (k (tq q))

/-- BladeTransport.v `tr_prog_trace`. -/
theorem tr_prog_trace {Q Q' O : Type} (tq : Q → Q') (P : prog Q ℕ O) (k : Q' → ℕ) :
    trace (tr_prog tq P) k = (trace P fun q => k (tq q)).map tq := by
  induction P with
  | Ret o => rfl
  | Ask q c ih => exact congrArg (tq q :: ·) (ih (k (tq q)))

/-- BladeTransport.v `tq2`: stage 0 asks symbol 0 (`h`, unary), stage 1 asks symbol 1 (`g`,
binary). -/
def tq2 (q : ℕ × List ℕ) : qry :=
  match q.1 with
  | 0 => Q1 0 (q.2.getD 0 0)
  | _ => Q2 1 (q.2.getD 0 0) (q.2.getD 1 0)

/-- BladeTransport.v `rhoA`: `A` is BladeOrbitWork's data `cleaf` over `Idx<n>`. -/
def rhoA (n : ℕ) : venv := [(0, ([⟨1, 0, n⟩], fun t => cleaf (t.headD 0)))]

/-- BladeTransport.v `kh0`. -/
def kh0 : kernel := ⟨1, fun _ => 0, false⟩

/-- BladeTransport.v `kg0`. -/
def kg0 : kernel := ⟨2, fun _ => 0, true⟩

/-- BladeTransport.v `two_node_readout`: read the stored triangle canonically at every dense
`(i, j)`. -/
def two_node_readout (n : ℕ) (mats : List (Arr ℕ)) : List ℕ :=
  (OrbitWork.dense n).map fun ij => qread (mats.getD 1 dflt) [ij.1, ij.2]

/-- BladeTransport.v `two_node_qprog`: the calculus's program, as a free-model program. -/
def two_node_qprog (n : ℕ) : prog qry ℕ (List ℕ) :=
  pbind (tr_prog tq2 (pipe_prog (rhoA n) (two_node_pipeline kh0 kg0) [])) fun mats =>
    .Ret (two_node_readout n mats)

/-- BladeTransport.v `isort2`. -/
theorem isort2 (i j : ℕ) : isort [i, j] = [i, j] ∨ isort [i, j] = [j, i] := by
  simp only [isort, Optimal.insert]
  split_ifs <;> simp

/-- BladeTransport.v `two_node_translation`: the calculus's composed program, relabelled and read
back canonically, is a free-model program that is correct for every oracle in the law class and
asks exactly the orbit work; the free-model lower bound applies to it and it attains it. -/
theorem two_node_translation (n : ℕ) :
    let comm : ℕ → Bool := fun s => s == 1
    (∀ k, Kc comm k → run (two_node_qprog n) k = (targets2 0 1 n).map (eval cleaf k)) ∧
      (trace (two_node_qprog n) (kfree comm chash)).length =
        orbit_work (rsh (rhoA n)) (two_node_pipeline kh0 kg0) ∧
      orbit_work (rsh (rhoA n)) (two_node_pipeline kh0 kg0) = n + C (n + 1) 2 ∧
      (∀ P : prog qry ℕ (List ℕ),
        (∀ k, Kc comm k → run P k = (targets2 0 1 n).map (eval cleaf k)) →
        (trace (two_node_qprog n) (kfree comm chash)).length ≤
          (trace P (kfree comm chash)).length) := by
  intro comm
  have hw : orbit_work (rsh (rhoA n)) (two_node_pipeline kh0 kg0) = n + C (n + 1) 2 :=
    two_node_pipeline_work_env _ kh0 kg0 n rfl rfl
  have ht : ∀ k, (trace (two_node_qprog n) k).length =
      orbit_work (rsh (rhoA n)) (two_node_pipeline kh0 kg0) := by
    intro k
    rw [two_node_qprog, pbind_trace, tr_prog_trace, trace, List.append_nil, List.length_map]
    exact pipe_prog_work _ _ _
  refine ⟨fun k hk => ?_, ht _, hw, fun P hcor => ?_⟩
  · let fh : kernel := ⟨1, fun v => k (Q1 0 (v 0)), false⟩
    let fg : kernel := ⟨2, fun v => k (Q2 1 (v 0) (v 1)), true⟩
    let K : ℕ × List ℕ → ℕ := fun q => k (tq2 q)
    have hok : oracle_ok K (two_node_pipeline fh fg) 0 := by
      intro i st vs hi
      match i, hi with
      | 0, hi =>
        obtain rfl := Option.some.inj hi
        rfl
      | 1, hi =>
        obtain rfl := Option.some.inj hi
        rfl
    have hag := pipe_prog_correct_gen (rhoA n) (two_node_pipeline fh fg) [] [] K .nil hok
    have h1 := agree_nth 1 _ _ hag
    rw [two_node_qprog, pbind_run, tr_prog_run, run,
      (pipe_prog_shape_only (rhoA n) (two_node_pipeline kh0 kg0) (two_node_pipeline fh fg)
        (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) [] K).1]
    generalize run (pipe_prog (rhoA n) (two_node_pipeline fh fg) []) K = mats at h1
    let S0 := stage_den (rhoA n) [] ⟨fh, [Env 0]⟩
    have es1 : (den_pipe (rhoA n) (two_node_pipeline fh fg) []).getD 1 dflt =
        stage_den (rhoA n) [S0] ⟨fg, [Prev 0, Prev 0]⟩ := rfl
    have esh : (stage_den (rhoA n) [S0] ⟨fg, [Prev 0, Prev 0]⟩).1 = [⟨2, 0, n⟩] :=
      (covariance_shape 1 n).1
    rw [es1] at h1
    obtain ⟨ef, ek⟩ := h1
    rw [esh] at ef
    rw [ef] at ek
    rw [two_node_readout, targets2, List.map_map]
    refine List.map_congr_left fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    obtain ⟨hi, hj⟩ := List.mem_product.mp hij
    have hi := List.mem_range'_1.mp hi
    have hj := List.mem_range'_1.mp hj
    have hsc : scanon [⟨2, 0, n⟩] [i, j] = isort [i, j] := List.append_nil _
    have hin : isort [i, j] ∈ enumShape [⟨2, 0, n⟩] := by
      rw [← hsc]
      refine scanon_in_shape [⟨2, 0, n⟩] [i, j] ⟨⟨rfl, fun x hx => ?_⟩, rfl⟩
      have hx : x ∈ [i, j] := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only <;> omega
    rw [qread, ef, hsc, ek _ hin]
    rcases isort2 i j with e | e <;> rw [e]
    · rfl
    · exact hk 1 _ _ rfl
  · rw [ht, hw]
    exact (two_node_orbit_work_nat n P hcor).1

/-! ## Part F. Pins -/

/-- BladeTransport.v `kh`. -/
def kh : kernel := ⟨1, fun v => v 0 + 1, false⟩

/-- BladeTransport.v `kg`. -/
def kg : kernel := ⟨2, fun v => v 0 * v 1, true⟩

/-- BladeTransport.v `kg_dense`. -/
def kg_dense : kernel := ⟨2, fun v => v 0 * v 1, false⟩

/-- BladeTransport.v `kq`. -/
def kq : kernel := ⟨1, fun v => 2 * v 0, false⟩

/-- BladeTransport.v `three_stage`. -/
def three_stage (g : kernel) : List stage :=
  [⟨kh, [Env 0]⟩, ⟨g, [Prev 0, Prev 0]⟩, ⟨kq, [Prev 1]⟩]

/-- BladeTransport.v `three_stage_orbit_work`. -/
theorem three_stage_orbit_work :
    orbit_work (fun _ => [⟨1, 0, 5⟩]) (three_stage kg) = 35 ∧
      orbit_work (fun _ => [⟨1, 0, 5⟩]) (three_stage kg_dense) = 55 := by decide +kernel

/-- BladeTransport.v `rho5`. -/
def rho5 : venv := [(0, ([⟨1, 0, 5⟩], fun t => t.headD 0))]

/-- BladeTransport.v `K3`. -/
def K3 (q : ℕ × List ℕ) : ℕ :=
  match q.1 with
  | 0 => q.2.getD 0 0 + 1
  | 1 => q.2.getD 0 0 * q.2.getD 1 0
  | _ => 2 * q.2.getD 0 0

/-- BladeTransport.v `three_stage_run`. -/
theorem three_stage_run :
    (trace (pipe_prog rho5 (three_stage kg) []) K3).length = 35 ∧
      (veval ((run (pipe_prog rho5 (three_stage kg) []) K3).getD 2 dflt)).take 6 =
        [2, 4, 6, 8, 10, 8] := by decide +kernel

/-- BladeTransport.v `fused_work_pin`. -/
theorem fused_work_pin :
    (trace (fused_prog [⟨2, 0, 5⟩])
        (fused_oracle (fun t => t.headD 0) fun t => t.length)).length = 15 ∧
      (trace (par_prog [⟨2, 0, 5⟩] [⟨2, 0, 5⟩])
        (par_oracle (fun t => t.headD 0) fun t => t.length)).length = 30 := by decide +kernel

/-- BladeTransport.v `seam_merge_pin`: the glued group is larger, 15 orbits where the product has
25. -/
theorem seam_merge_pin :
    let bA : List (ℕ × Blade.DMWF.Shape) := [(0, [⟨1, 0, 5⟩])]
    out_shape true (bA ++ bA) = [⟨2, 0, 5⟩] ∧
      shapeCard (out_shape true (bA ++ bA)) = 15 ∧
      shapeCard (out_shape true bA) * shapeCard (out_shape true bA) = 25 ∧
      dense_shape (bA ++ bA) = dense_shape bA ++ dense_shape bA := by decide +kernel

/-! ## Part G. The group a typing derivation assigns, as a function on the syntax -/

/-- BladeTransport.v `group_of`. -/
def group_of (G : tenv) : expr → Option Blade.DMWF.Shape
  | EArr s _ => some s
  | EVar x => lookup x G
  | EAppM (EMethod xs) f => (bind_names G xs).map (out_shape f.k_comm)
  | EAppM (EZip xs) _ =>
    match bind_names G xs with
    | some ((_, s) :: _) => some s
    | _ => none
  | EAppO (EObject f) xs => (bind_names G xs).map (out_shape f.k_comm)
  | ECompute c => group_of G c
  | EPipe e _ => group_of G e
  | _ => none

/-- BladeTransport.v `group_of_typed`. -/
theorem group_of_typed (G : tenv) (e : expr) (t : ty) (h : has_ty G e t)
    (s : Blade.DMWF.Shape) (hs : t = TComp s ∨ t = TArr s) : group_of G e = some s := by
  induction h generalizing s with
  | T_Arr s0 k =>
    rcases hs with e | e <;> cases e
    rfl
  | T_Var x s0 h =>
    rcases hs with e | e <;> cases e
    exact h
  | T_Method xs b _ => rcases hs with e | e <;> cases e
  | T_Zip xs b s0 _ _ _ => rcases hs with e | e <;> cases e
  | T_Object f _ => rcases hs with e | e <;> cases e
  | T_AppM L b f h _ _ _ =>
    rcases hs with e | e <;> cases e
    cases h with
    | T_Method xs _ hb => rw [group_of, hb, Option.map_some]
  | T_AppZ L s0 n f h _ _ _ =>
    rcases hs with e | e <;> cases e
    cases h with
    | T_Zip xs b _ hb hne hall =>
      cases b with
      | nil => exact absurd rfl hne
      | cons p b =>
        obtain ⟨y, s'⟩ := p
        have e : s' = s0 := hall (y, s') (by simp)
        simp only [group_of, hb, e]
  | T_AppO O f xs b h hb _ _ =>
    rcases hs with e | e <;> cases e
    cases h with
    | T_Object _ _ => rw [group_of, hb, Option.map_some]
  | T_Compute c s0 _ ih =>
    rcases hs with e | e <;> cases e
    exact ih _ (.inl rfl)
  | T_PipeC c g s0 _ ih =>
    rcases hs with e | e <;> cases e
    exact ih _ (.inl rfl)
  | T_PipeA e g s0 _ ih =>
    rcases hs with e | e <;> cases e
    exact ih _ (.inr rfl)

/-- BladeTransport.v `group_of_den`: `group_of` is the typed group, and it is the shape of the
denotation. -/
theorem group_of_den (G : tenv) (rho : venv) (e : expr) (s : Blade.DMWF.Shape)
    (hok : env_ok G rho) (ht : has_ty G e (TComp s) ∨ has_ty G e (TArr s)) :
    group_of G e = some s ∧ (den rho e).1 = s := by
  rcases ht with ht | ht
  · exact ⟨group_of_typed G e _ ht s (.inl rfl), den_shape_comp G rho e s hok ht⟩
  · obtain ⟨k, _, hd⟩ := eval_sound G rho e s hok ht
    exact ⟨group_of_typed G e _ ht s (.inr rfl), by rw [hd]⟩

/-- Concatenated name lists bind to the concatenated bindings. -/
theorem bind_names_append (G : tenv) (xs1 xs2 : List ℕ) (b1 b2 : List (ℕ × Blade.DMWF.Shape))
    (h1 : bind_names G xs1 = some b1) (h2 : bind_names G xs2 = some b2) :
    bind_names G (xs1 ++ xs2) = some (b1 ++ b2) := by
  induction xs1 generalizing b1 with
  | nil =>
    rw [bind_names, Option.some.injEq] at h1
    subst h1
    exact h2
  | cons x xs1 ih =>
    obtain ⟨s, b', e1, e2, rfl⟩ := bind_names_cons h1
    rw [List.cons_append, bind_names, e1, ih b' e2]
    rfl

/-- BladeTransport.v `group_of_laws`: the per-combinator laws. -/
theorem group_of_laws (G : tenv) (xs1 xs2 ys : List ℕ) (f : kernel) (e : expr) (g : ℕ → ℕ)
    (c : expr) :
    (∀ b1 b2, bind_names G xs1 = some b1 → bind_names G xs2 = some b2 →
      group_of G (EAppM (EMethod (xs1 ++ xs2)) f) =
          some ((gmerge (rle b1) (rle b2)).map (group_shape f.k_comm)).flatten ∧
        (seam_clean b1 b2 →
          group_of G (EAppM (EMethod (xs1 ++ xs2)) f) =
            some (out_shape f.k_comm b1 ++ out_shape f.k_comm b2))) ∧
      (∀ y s b, bind_names G ys = some ((y, s) :: b) → group_of G (EAppM (EZip ys) f) = some s) ∧
      group_of G (EPipe e g) = group_of G e ∧
      group_of G (ECompute c) = group_of G c := by
  refine ⟨fun b1 b2 h1 h2 => ?_, fun y s b h => by simp only [group_of, h], rfl, rfl⟩
  rw [group_of, bind_names_append G xs1 xs2 b1 b2 h1 h2, Option.map_some]
  exact ⟨by rw [out_shape_app], fun hc => by rw [out_shape_app_clean _ _ _ hc]⟩

/-! ## Part H. Every stage is a surface term; its shape is its `group_of` -/

/-- BladeTransport.v `src_name_inj`. -/
theorem src_name_inj (o o' : src) (e : src_name o = src_name o') : o = o' := by
  cases o <;> cases o' <;> simp only [src_name] at e <;> (congr 1; omega)

/-- BladeTransport.v `lookup_ops`. -/
theorem lookup_ops (rho : venv) (prev : List (Arr ℕ)) (os : List src) (o : src) (hin : o ∈ os) :
    lookup (src_name o) (os.map (src_arr rho prev)) = some (src_arr rho prev o).2 := by
  induction os with
  | nil => simp at hin
  | cons o' os ih =>
    change (if src_name o = src_name o' then some (src_arr rho prev o').2
      else lookup (src_name o) (os.map (src_arr rho prev))) = _
    split_ifs with e
    · rw [src_name_inj o o' e]
    · rcases List.mem_cons.mp hin with rfl | hin
      · exact absurd rfl e
      · exact ih hin

/-- BladeTransport.v `bind_arrs_ops`. -/
theorem bind_arrs_ops (rho : venv) (prev : List (Arr ℕ)) (os os' : List src) (h : os' ⊆ os) :
    bind_arrs (os.map (src_arr rho prev)) (os'.map src_name) =
      some (os'.map (src_arr rho prev)) := by
  induction os' with
  | nil => rfl
  | cons o os' ih =>
    rw [List.map_cons, bind_arrs, lookup_ops rho prev os o (h (by simp)),
      ih fun y hy => h (by simp [hy])]
    rfl

/-- BladeTransport.v `lookup_shapes`. -/
theorem lookup_shapes (x : ℕ) (l : List (ℕ × Arr ℕ)) :
    lookup x (shapes_of l) = (lookup x l).map Prod.fst := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨y, A⟩ := p
    change (if x = y then some A.1 else lookup x (shapes_of l)) = _
    rw [lookup, ih]
    split_ifs <;> rfl

/-- BladeTransport.v `bind_names_shapes`. -/
theorem bind_names_shapes (rho' : venv) (xs : List ℕ) (l : List (ℕ × Arr ℕ))
    (h : bind_arrs rho' xs = some l) : bind_names (shapes_of rho') xs = some (shapes_of l) := by
  induction xs generalizing l with
  | nil =>
    rw [bind_arrs, Option.some.injEq] at h
    subst h
    rfl
  | cons x xs ih =>
    rw [bind_arrs] at h
    split at h
    · rename_i A l' h1 h2
      obtain rfl := Option.some.inj h
      rw [bind_names, lookup_shapes, h1, ih l' h2]
      rfl
    · exact absurd h (by simp)

/-- BladeTransport.v `env_ok_shapes`. -/
theorem env_ok_shapes (rho' : venv) : env_ok (shapes_of rho') rho' := by
  intro x s h
  rw [lookup_shapes] at h
  obtain ⟨⟨s', k⟩, e, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨k, e⟩

/-- BladeTransport.v `stage_is_surface`: every stage denotes, on the nose, the surface application
`method_for` of its identity names over the local environment of its operands; when its kernel is
well formed and of the right arity the term is typed, `group_of` reads the stage's shape off the
derivation, and the stage is the quotient of the dense stage. -/
theorem stage_is_surface (rho : venv) (prev : List (Arr ℕ)) (st : stage) :
    let rho' := stage_ops rho prev st
    let e := EAppM (EMethod (st.st_srcs.map src_name)) st.st_k
    stage_den rho prev st = den rho' e ∧
      (kwf st.st_k → st.st_k.k_arity = st.st_srcs.length →
        env_ok (shapes_of rho') rho' ∧
          has_ty (shapes_of rho') e (TComp (stage_shape (rsh rho) (prev.map Prod.fst) st)) ∧
          group_of (shapes_of rho') e =
            some (stage_shape (rsh rho) (prev.map Prod.fst) st) ∧
          (∀ t, t ∈ enumShape (dense_shape (shapes_of rho')) →
            qread (stage_den rho prev st) t = apply_kernel st.st_k rho' t)) := by
  intro rho' e
  have hb : bind_arrs rho' (st.st_srcs.map src_name) = some rho' :=
    bind_arrs_ops rho prev st.st_srcs st.st_srcs fun _ h => h
  have hden : stage_den rho prev st = den rho' e := by
    simp only [e, den, hb]
    rfl
  refine ⟨hden, fun hwf har => ?_⟩
  have hok := env_ok_shapes rho'
  have hbn := bind_names_shapes rho' _ rho' hb
  have hty : has_ty (shapes_of rho') e (TComp (stage_den rho prev st).1) :=
    .T_AppM _ (shapes_of rho') _ (.T_Method _ _ hbn) hwf (by
      simp only [rho', shapes_of, stage_ops, List.length_map, har])
  rw [stage_den_shape] at hty
  refine ⟨hok, hty, (group_of_den _ rho' e _ hok (.inl hty)).1, fun t ht => ?_⟩
  obtain ⟨b, hb', _, _, hq, _⟩ := typed_app_is_quotient (shapes_of rho') rho' _ _ _ hok hty
  obtain rfl := Option.some.inj (hbn.symm.trans hb')
  have he := (hq t ht).2
  change qread (den rho' e) t = (den rho' e).2 t at he
  rw [← hden] at he
  exact he

/-- BladeTransport.v `pipe_ok`: every kernel well formed and of its operand count. -/
def pipe_ok (sts : List stage) : Prop :=
  ∀ st, st ∈ sts → kwf st.st_k ∧ st.st_k.k_arity = st.st_srcs.length

/-- BladeTransport.v `pipe_ok_stages_typed`. -/
theorem pipe_ok_stages_typed (rho : venv) (sts : List stage) (hp : pipe_ok sts) (st : stage)
    (prev : List (Arr ℕ)) (hin : st ∈ sts) :
    has_ty (shapes_of (stage_ops rho prev st))
        (EAppM (EMethod (st.st_srcs.map src_name)) st.st_k)
        (TComp (stage_shape (rsh rho) (prev.map Prod.fst) st)) ∧
      group_of (shapes_of (stage_ops rho prev st))
          (EAppM (EMethod (st.st_srcs.map src_name)) st.st_k) =
        some (stage_shape (rsh rho) (prev.map Prod.fst) st) := by
  obtain ⟨hwf, har⟩ := hp st hin
  obtain ⟨_, ht, hg, _⟩ := (stage_is_surface rho prev st).2 hwf har
  exact ⟨ht, hg⟩

/-! ## Part I. The scope pins -/

/-- BladeTransport.v `d1_not_built_pin`: compound identity groups stay dense, 16 cells where
flattening would give 10. -/
theorem d1_not_built_pin :
    orbit_work (fun _ => [⟨1, 0, 2⟩, ⟨1, 0, 2⟩]) [⟨kg, [Env 0, Env 0]⟩] = 16 ∧
      shapeCard [⟨2, 0, 4⟩] = C 5 2 ∧ C 5 2 = 10 := by decide +kernel

/-- BladeTransport.v `ktest`. -/
def ktest : qry → ℕ
  | Q1 _ a => 10 + a
  | Q2 _ a b => 100 + 7 * (a + b) + a * b

/-- BladeTransport.v `gg_cell`. -/
def gg_cell (t : List ℕ) : tm :=
  App2 1 (App2 1 (Leaf (t.getD 0 0)) (Leaf (t.getD 1 0)))
    (App2 1 (Leaf (t.getD 2 0)) (Leaf (t.getD 3 0)))

/-- BladeTransport.v `gg_targets`. -/
def gg_targets (n : ℕ) : List tm :=
  (enumShape [⟨1, 0, n⟩, ⟨1, 0, n⟩, ⟨1, 0, n⟩, ⟨1, 0, n⟩]).map gg_cell

/-- BladeTransport.v `typed_work_not_optimal_pin`: 12 against the free model's 9 classes. -/
theorem typed_work_not_optimal_pin :
    orbit_work (fun _ => [⟨1, 0, 2⟩])
        [⟨kg, [Env 0, Env 0]⟩, ⟨kg, [Prev 0, Prev 0]⟩] = 12 ∧
      (all_classes (fun s => s == 1) (fun i => i) ktest (gg_targets 2)).dedup.length = 9 ∧
      orbit_work (fun _ => [⟨1, 0, 5⟩])
        [⟨kg, [Env 0, Env 0]⟩, ⟨kg, [Prev 0, Prev 0]⟩] = 240 ∧
      15 + C 16 2 = 135 := by decide +kernel

/-- BladeTransport.v `fusion_mismatch_pin`: fusing a comm kernel with a non-comm one, 50 kernel
evaluations against 40. -/
theorem fusion_mismatch_pin :
    let b : List (ℕ × Blade.DMWF.Shape) := [(0, [⟨1, 0, 5⟩]), (0, [⟨1, 0, 5⟩])]
    shapeCard (out_shape (true && false) b) = 25 ∧
      2 * (trace (fused_prog (out_shape (true && false) b))
        (fused_oracle (fun t => t.headD 0) fun t => t.length)).length = 50 ∧
      (trace (par_prog (out_shape true b) (out_shape false b))
        (par_oracle (fun t => t.headD 0) fun t => t.length)).length = 40 := by decide +kernel

/-- BladeTransport.v `lA`. -/
def lA : List (ℕ × Arr ℕ) :=
  [(0, ([⟨1, 0, 2⟩], fun t => t.headD 0)), (0, ([⟨1, 0, 2⟩], fun t => t.headD 0))]

/-- BladeTransport.v `kfirst`. -/
def kfirst : kernel := ⟨2, fun v => v 0, false⟩

/-- BladeTransport.v `meet_necessary_pin`: read on the comm traversal, a non-symmetric kernel loses
the cell `(1, 0)`. -/
theorem meet_necessary_pin :
    qread (out_shape true (shapes_of lA), apply_kernel kfirst lA) [1, 0] = 0 ∧
      apply_kernel kfirst lA [1, 0] = 1 ∧
      qread (out_shape (true && false) (shapes_of lA), apply_kernel kfirst lA) [1, 0] = 1 := by
  decide +kernel

end Blade.Transport
