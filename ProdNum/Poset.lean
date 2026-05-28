/-
Copyright (c) 2024 Prod Gang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prod Gang
-/
import ProdNum.Bij
import ProdNum.PruneBasic
import ProdNum.QuotDefs
import Mathlib.Data.Prod.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.RelIso.Basic

/-!
# Productive Numbers — Partial Order

Defines the partial order `⊑` on `PreProdNum` and lifts it to a `PartialOrder` on `ProdNum`
(via the `Lattice` instance in `Lattice.lean`).

The order is defined componentwise: `brak xs ⊑ brak ys` iff `xs[i] ⊑ ys[i]` for all `i`,
with zeros truncating as for prune.

## Main definitions

- `PreProdNum.pleq`, `PreProdNum.pleq_list`: the mutual recursive order relation (notation `⊑`)
- `ProdNum.pleq`: lifted order (notation `⊑`)

## Main results

- `pleq_refl`, `pleq_antisymm`, `pleq_transitivity`: order axioms on `PreProdNum`
- `pleq_prune_iff`: `x ⊑ y ↔ (x ⊓ y).equiv x`
- `pleq_dvd`: `x ⊑ y → x ≠ 0 → interp x ∣ interp y` (both `PreProdNum` and `ProdNum` versions)
- `interpRelHom`: `interp` as a `RelHom` from `(ProdNum \ {0}, ⊑)` to `(ℕ, ∣)`
- `ProdNum.mk_pleq_mk_iff`, `lift_pleq₁`, `lift_pleq₂`: lifting API for order statements
-/

namespace PreProdNum

mutual
  /-- Componentwise partial order on `PreProdNum`: `brak xs ⊑ brak ys` iff
      `xs[i] ⊑ ys[i]` for all `i` (with the shorter list padded by zeros). -/
  def pleq : PreProdNum → PreProdNum → Prop
    | brak xs, brak ys => pleq_list xs ys
    | zero, _ => True
    | _, zero => False

  /-- Auxiliary for `pleq`: componentwise comparison of underlying lists,
      treating a missing tail as all-zeros. -/
  def pleq_list : List PreProdNum → List PreProdNum → Prop
    | [], _ => True
    | x :: xs, [] => allzero (x :: xs)
    | x :: xs, y :: ys => (pleq x y) ∧ pleq_list xs ys
end


scoped infixl:50 " ⊑ " => pleq


lemma zero_pleq {x : PreProdNum} : zero ⊑ x := by
  simp only [pleq]

lemma pleq_zero_eq_zero {x : PreProdNum} (hleq : x ⊑ zero) : x = zero := by
  cases x with
  | zero => rfl
  | brak xs  => simp_all only [pleq]

lemma pleq_zero_iff {x : PreProdNum} : x ⊑ zero ↔ x = zero :=
  ⟨pleq_zero_eq_zero, fun h ↦ h ▸ zero_pleq⟩

@[simp]
lemma nil_pleq_list_brak {xs : List PreProdNum} : pleq_list [] xs := by
  simp only [pleq_list]

lemma nil_pleq_brak {xs : List PreProdNum} : nil ⊑ brak xs := by
  induction xs with
  | nil => simp only [pleq, nil_pleq_list_brak]
  | cons x xx ih =>
    simp_all only [pleq, nil_pleq_list_brak]

lemma cons_pleq_cons_iff {x y : PreProdNum} {xs ys : List PreProdNum} : brak (x::xs) ⊑ brak (y::ys) ↔  x ⊑ y ∧ brak xs ⊑ brak ys := by
  constructor
  · simp_all only [pleq, pleq_list, and_self, implies_true]
  · intro ⟨h1, h2⟩; simp only [pleq] at h2; simp only [pleq, pleq_list]; exact ⟨h1, h2⟩


lemma pleq_head_tail_imp_pleq_cons {x y : PreProdNum} {xs ys : List PreProdNum } (h_head : x ⊑ y) (h_tail: brak xs ⊑ brak ys ) : brak (x::xs) ⊑ brak (y::ys) := by
  simp_all only [pleq, pleq_list, and_self]





lemma replicate_zero_pleq_brak {n: ℕ } (xs : List PreProdNum): brak (List.replicate n zero) ⊑ brak xs := by
  simp only [pleq]
  induction n generalizing xs with
  | zero => simp only [List.replicate_zero, pleq_list]
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [List.replicate_succ, pleq_list, allzero, List.length_cons, List.length_replicate]
    | cons y ys =>
      simp only [List.replicate_succ, pleq_list, zero_pleq, true_and]
      exact ih ys

lemma brak_pleq_nil_iff_allzero {xs : List PreProdNum} : brak xs ⊑ nil ↔ allzero xs := by
  constructor
  · intro hleq
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [pleq, pleq_list] at hleq
      exact hleq
  · intro h
    rw [allzero] at h
    rw [h]
    simp only [replicate_zero_pleq_brak]


lemma pleq_nil_cases {x : PreProdNum} (h : x ⊑ nil) :
    x = zero ∨ ∃ ys, x = brak ys ∧ allzero ys := by
    cases x with
    | zero => left; rfl
    | brak xs => right; use xs; exact ⟨rfl, brak_pleq_nil_iff_allzero.mp h⟩

lemma nil_pleq_iff_ne_zero {y : PreProdNum} : nil ⊑ y ↔ y ≠ zero := by
  cases y with
  | zero => simp only [pleq, ne_eq, not_true_eq_false]
  | brak ys => exact ⟨fun _ ↦ brak_ne_zero, fun _ ↦ nil_pleq_brak⟩

lemma pleq_nil_equiv_nil {x : PreProdNum} (h : x ⊑ nil) (hne : x ≠ zero) : x.equiv nil := by
  rcases pleq_nil_cases h with rfl | ⟨ys, rfl, haz⟩
  · exact absurd rfl hne
  · exact brak_equiv_nil_iff_allzero.mpr haz

lemma replicate_nil_pleq_iff (xs : List PreProdNum) (j : ℕ) :
    brak (List.replicate j zero ++ [nil]) ⊑ brak xs ↔ get xs j ≠ PreProdNum.zero := by
  induction j generalizing xs with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    cases xs with
    | nil =>
      simp only [get_nil, ne_eq, not_true, iff_false]; intro h
      exact absurd (allzero_iff.mp (brak_pleq_nil_iff_allzero.mp h) nil (by simp only [List.mem_cons, List.not_mem_nil, or_false])) brak_ne_zero
    | cons xh xt =>
      rw [cons_pleq_cons_iff]; simp only [get_cons_zero]
      exact ⟨fun ⟨h, _⟩ ↦ nil_pleq_iff_ne_zero.mp h,
             fun h ↦ ⟨nil_pleq_iff_ne_zero.mpr h, nil_pleq_brak⟩⟩
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [get_nil, ne_eq, not_true, iff_false]; intro h
      have h_nil : nil ∈ List.replicate (n + 1) zero ++ [nil] := by apply List.mem_append.mpr ; right; apply List.mem_singleton.mpr; rfl
      exact absurd (allzero_iff.mp (brak_pleq_nil_iff_allzero.mp h) nil (by simp only [h_nil])) brak_ne_zero
    | cons xh xt =>
      rw [List.replicate_succ, List.cons_append, cons_pleq_cons_iff]; simp only [get_cons_succ]
      exact ⟨fun ⟨_, ht⟩ ↦ (ih xt).mp ht, fun h ↦ ⟨zero_pleq, (ih xt).mpr h⟩⟩

lemma allzero_of_brak_pleq_allzero {xs ys : List PreProdNum}
    (hay : allzero ys) (hle : brak xs ⊑ brak ys) : allzero xs := by
  induction xs generalizing ys with
  | nil => exact rfl
  | cons xh xt ih =>
    cases ys with
    | nil => exact brak_pleq_nil_iff_allzero.mp hle
    | cons yh yt =>
      obtain ⟨hyh, hyt⟩ := allzero_cons hay
      obtain ⟨hh, ht⟩ := cons_pleq_cons_iff.mp hle
      simp only [allzero, List.length_cons, List.replicate_succ, List.cons.injEq]
      exact ⟨pleq_zero_eq_zero (hyh ▸ hh), ih hyt ht⟩

lemma brak_pleq_brak_get {xs ys : List PreProdNum} (h : brak xs ⊑ brak ys) (i : ℕ) :
    get xs i ⊑ get ys i := by
  revert i
  induction xs generalizing ys with
  | nil => intro i; simp only [get_nil]; exact zero_pleq
  | cons xh xt ih =>
    cases ys with
    | nil =>
      intro i
      rw [allzero_get_zero (brak_pleq_nil_iff_allzero.mp h)]
      exact zero_pleq
    | cons yh yt =>
      intro i
      obtain ⟨hh, ht⟩ := cons_pleq_cons_iff.mp h
      cases i with
      | zero => simp only [get_cons_zero]; exact hh
      | succ j => simp only [get_cons_succ]; exact ih ht j





/-- Reflexivity of `⊑`. -/
theorem pleq_refl {x : PreProdNum }: x ⊑ x := by
  revert x
  apply PreProdNum.induction
  case h_zero => apply zero_pleq
  case h_brak =>
    intro xs ih
    induction xs with
    | nil => apply nil_pleq_brak
    | cons x xs ihxs =>
        simp_all only [List.mem_cons, or_true, implies_true, pleq, forall_const,
          forall_eq_or_imp, pleq_list, and_self]


/-- Antisymmetry of `⊑`, up to `equiv`: `x ⊑ y → y ⊑ x → x.equiv y`.
    The conclusion is `equiv` rather than `=` because, for example, `brak [zero, zero] ⊑ nil`
    but they are not literally equal. -/
theorem pleq_antisymm {x y : PreProdNum} (h1 : x ⊑ y) (h2 : y ⊑ x) : x.equiv y := by
  revert h1 h2 x y
  apply PreProdNum.induction_list₂
  case h_zero_left => intro y hz hy; apply pleq_zero_eq_zero at hy; simp only [equiv, normalize_zero, hy]
  case h_zero_right => intro x hx hz; apply pleq_zero_eq_zero at hx ; simp only [equiv, normalize_zero, hx]
  case h_nil_left =>
    intro ys h1 h2
    rw [brak_pleq_nil_iff_allzero.mp h2]
    simp only [equiv, normalize, List.map_nil, trim_nil, List.map_replicate, normalize_zero, trim_replicate_zero_eq_nil]
  case h_nil_right =>
    intro ys h1 h2
    rw [brak_pleq_nil_iff_allzero.mp h1]
    simp only [equiv, normalize, List.map_nil, trim_nil, List.map_replicate, normalize_zero, trim_replicate_zero_eq_nil]
  case h_cons_cons =>
    intro x y xs ys hx hxs hleq hleq2
    obtain ⟨hxy,h_xs_ys⟩ := cons_pleq_cons_iff.mp hleq
    obtain ⟨hyx,h_ys_xs⟩ := cons_pleq_cons_iff.mp hleq2
    exact cons_equiv_cons_iff.mp ⟨hx hxy hyx, hxs h_xs_ys h_ys_xs⟩


/-- Transitivity of `⊑`. -/
theorem pleq_transitivity {x y z : PreProdNum} (hxy : x ⊑ y) (hyz : y ⊑ z) : x ⊑ z := by
  revert hxy hyz x y z
  apply PreProdNum.induction_list₃
  case h_zero_left => intro y z h1 h2; exact zero_pleq
  case h_zero_mid => intro x z h1 h2; rw [pleq_zero_eq_zero h1]; exact zero_pleq
  case h_zero_right => intro x y h1 h2; rwa [pleq_zero_eq_zero h2] at h1
  case h_nil_left => simp only [nil_pleq_brak, implies_true]
  case h_nil_mid =>
    intro xs zs hl1 hl2
    rw [brak_pleq_nil_iff_allzero.mp hl1]
    apply replicate_zero_pleq_brak
  case h_nil_right =>
    intro xs zs hl1 hl2
    exact brak_pleq_nil_iff_allzero.mpr
      (allzero_of_brak_pleq_allzero (brak_pleq_nil_iff_allzero.mp hl2) hl1)
  case h_cons_cons_cons =>
      intro x y z xs ys zs hx hxs hl1 hl2
      obtain ⟨hxy, hxsys⟩ := cons_pleq_cons_iff.mp hl1
      obtain ⟨hyz, hyszs⟩ := cons_pleq_cons_iff.mp hl2

      exact pleq_head_tail_imp_pleq_cons (hx hxy hyz) (hxs hxsys hyszs)


/-- `x ⊑ y ↔ (x ⊓ y).equiv x`: the order is characterized by the meet. -/
theorem pleq_prune_iff { x y : PreProdNum } : x ⊑ y ↔ (x ⊓ y).equiv x := by
  constructor
  · revert x y
    apply PreProdNum.induction_list₂
    case h_zero_left => intro _ _ ; rw [zero_prune]; rfl
    case h_zero_right => intro x hx; simp only [prune_zero, pleq_zero_eq_zero hx, equiv_refl]
    case h_nil_left => intro _ _; rw [nil_prune_brak_eq_nil]; rfl
    case h_nil_right =>
      intro xs hleq
      have haz := brak_pleq_nil_iff_allzero.mp hleq
      rw [brak_prune_nil_eq_nil, haz]
      simp only [equiv, normalize_nil, normalize, equiv_zero_eq_zero, List.map_replicate, brak.injEq, List.nil_eq]
      apply trim_eq_nil_iff.mpr
      simp only [allzero, List.length_replicate]
    case h_cons_cons =>
      intro xh yh xt yt h ht hcons
      simp only [cons_prune_cons]
      simp only [prune] at ht
      exact cons_equiv_cons_iff.mp ⟨h (cons_pleq_cons_iff.mp hcons).1,
                                     ht (cons_pleq_cons_iff.mp hcons).2⟩
  · revert x y
    apply PreProdNum.induction_list₂
    case h_zero_left => intro _ _ ; exact zero_pleq
    case h_zero_right => intro x hx; simp only [prune_zero, equiv, normalize] at hx; rw [← zero_eq_normalize_eq_zero hx]; exact pleq_refl
    case h_nil_left => intro _ _ ; exact nil_pleq_brak
    case h_nil_right =>
      intro xs hprune
      rw [brak_prune_nil_eq_nil] at hprune
      have hxs_az : allzero xs := nil_equiv_brak_iff_allzero.mp hprune
      simp only [allzero] at hxs_az
      rw [hxs_az]
      exact replicate_zero_pleq_brak []

    case h_cons_cons =>
      intro xh yh xt yt hh ht hcons
      simp only [cons_prune_cons] at hcons
      obtain ⟨hl, hr⟩ := cons_equiv_cons_iff.mpr hcons
      simp only [prune] at ht
      exact cons_pleq_cons_iff.mpr ⟨hh hl, ht hr⟩


lemma pleq_normalize_right (x y : PreProdNum) :
    x ⊑ y ↔ x ⊑ normalize y := by
  rw [pleq_prune_iff, pleq_prune_iff]
  have h : (x ⊓ y).equiv (x ⊓ normalize y) :=
    prune_respects_equiv (equiv_refl x) (equiv_symm equiv_of_normalize)
  simp only [equiv] at h ⊢; rw [h]

lemma pleq_normalize_left (x y : PreProdNum) :
    x ⊑ y ↔ normalize x ⊑ y := by
  rw [pleq_prune_iff, pleq_prune_iff]
  have h : (x ⊓ y).equiv (normalize x ⊓ y) :=
    prune_respects_equiv (equiv_symm equiv_of_normalize) (equiv_refl y)
  simp only [equiv, normalize_idem] at h ⊢; rw [h]


/-- If `x ⊑ y` and `x ≠ zero`, then `interp x ∣ interp y`. -/
theorem pleq_dvd {x y : PreProdNum } (hnz: x ≠ zero) (hlq: x ⊑ y ): interp x ∣ interp y := by
  revert x y
  apply induction_list₂
  case h_zero_left => intros; contradiction;
  case h_zero_right => intro x hx hx2; exact absurd (pleq_zero_eq_zero hx2) hx
  case h_nil_left => intros; simp only [interp, interp_nil, isUnit_iff_eq_one, IsUnit.dvd]
  case h_nil_right => intro xs hnz hl; have haz :=  brak_pleq_nil_iff_allzero.mp hl; simp only [interp, interp_list_allzero_eq_one_iff.mp haz, interp_nil, dvd_refl]
  case h_cons_cons =>
    intro x y xs ys h1 h2 h3 h4
    apply (Nat.factorization_prime_le_iff_dvd (interp_list_neq_zero _) (interp_list_neq_zero _)).mp
    intro p hp
    obtain ⟨hxy, hbrak⟩ := cons_pleq_cons_iff.mp h4
    obtain ⟨i, hi⟩ := prime_index hp
    rw [hi]
    rw [factorization_interp_list_zero, factorization_interp_list_zero]
    cases i with
    | zero =>
      simp only [get_cons_zero]
      by_cases hxz : x = zero
      · simp only [hxz, interp_zero, zero_le]
      · have hyz : y ≠ zero := fun h ↦ hxz (pleq_zero_eq_zero (h ▸ hxy))
        have hynz : interp y ≠ 0 := fun h ↦ hyz (interp_eq_zero_eq_zero h)
        exact Nat.le_of_dvd (by omega) (h1 hxz hxy)
    | succ j =>
      simp only [get_cons_succ]
      have hdvd := h2 brak_ne_zero hbrak
      simp only [interp] at hdvd
      have hle := (Nat.factorization_prime_le_iff_dvd
        (interp_list_neq_zero xs) (interp_list_neq_zero ys)).mpr hdvd (Nat.nth Nat.Prime j) (Nat.prime_nth_prime j)
      rw [← factorization_interp_list_zero j (xs := xs), ← factorization_interp_list_zero j (xs := ys)]
      exact hle

/-- The converse of `pleq_dvd` fails: `x = [[[]]]` and `y = [[0, []]]` give
`interp x = 4`, `interp y = 8`, so `4 ∣ 8`, but `x ⊄ y`. -/
theorem converse_counterexample :
    let x := brak [brak [nil]]
    let y := brak [brak [zero, nil]]
    interp x = 4 ∧ interp y = 8 ∧ (4 : ℕ) ∣ 8 ∧ ¬ (x ⊑ y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [interp, interp_list, Nat.nth_prime_zero_eq_two]; norm_num
  · simp only [interp, interp_list, Nat.nth_prime_zero_eq_two]; norm_num
  · norm_num
  · intro h
    have : nil ⊑ (zero : PreProdNum) :=
      (cons_pleq_cons_iff.mp (cons_pleq_cons_iff.mp h).1).1
    simp only [pleq] at this



end PreProdNum

namespace ProdNum


/-- Partial order on `ProdNum`: compare normalized representatives componentwise. -/
def pleq (x y : ProdNum) : Prop :=
  PreProdNum.pleq (rep x) (rep y)


scoped infixl:50 " ⊑ " => pleq


theorem pleq_transitivity (x y z : ProdNum) (hxy : x ⊑ y) (hyz : y ⊑ z) : x ⊑ z := by
  simp_all only [pleq]
  exact PreProdNum.pleq_transitivity hxy hyz


/-- `mk a ⊑ mk b` in ProdNum iff `a ⊑ b` as PreProdNum terms.
    Replaces the need for separate `le_mk_iff` / `mk_le_iff` variants. -/
lemma mk_pleq_mk_iff {a b : PreProdNum} : (mk a : ProdNum) ⊑ mk b ↔ PreProdNum.pleq a b := by
  show PreProdNum.pleq (PreProdNum.normalize a) (PreProdNum.normalize b) ↔ PreProdNum.pleq a b
  exact (PreProdNum.pleq_normalize_left a (PreProdNum.normalize b)).symm.trans
        (PreProdNum.pleq_normalize_right a b).symm

/-- Lift a unary ProdNum order statement from a PreProdNum `pleq` statement.
    Analogue of `lift_eq₁` for `⊑` instead of `=`.
    Note: uses term-mode `▸` rather than `rw` because `rw` cannot match `mk a` against `⟦a⟧`
    even though they are definitionally equal. -/
lemma lift_pleq₁ {f g : PreProdNum → PreProdNum} {F G : ProdNum → ProdNum}
    (hF : ∀ a, F (mk a) = mk (f a) := by intro _; rfl)
    (hG : ∀ a, G (mk a) = mk (g a) := by intro _; rfl)
    (h : ∀ a, PreProdNum.pleq (f a) (g a)) :
    ∀ x, F x ⊑ G x :=
  Quotient.ind (fun a ↦ hF a ▸ hG a ▸ mk_pleq_mk_iff.mpr (h a))

/-- Lift a binary ProdNum order statement from a PreProdNum `pleq` statement.
    Analogue of `lift_eq₂` for `⊑` instead of `=`.
    Note: uses term-mode `▸` rather than `rw` — see `lift_pleq₁`. -/
lemma lift_pleq₂ {f g : PreProdNum → PreProdNum → PreProdNum} {F G : ProdNum → ProdNum → ProdNum}
    (hF : ∀ a b, F (mk a) (mk b) = mk (f a b) := by intro _ _; rfl)
    (hG : ∀ a b, G (mk a) (mk b) = mk (g a b) := by intro _ _; rfl)
    (h : ∀ a b, PreProdNum.pleq (f a b) (g a b)) :
    ∀ x y, F x y ⊑ G x y :=
  fun x y ↦ Quotient.ind₂ (fun a b ↦ hF a b ▸ hG a b ▸ mk_pleq_mk_iff.mpr (h a b)) x y


theorem pleq_dvd {x y : ProdNum} (hnz : x ≠ zero) (h : x ⊑ y) : interp x ∣ interp y := by
  induction x using Quotient.ind; induction y using Quotient.ind; next a b =>
  exact PreProdNum.pleq_dvd
    (fun haz ↦ hnz (mk_zero_eq_zero ▸ congrArg mk haz))
    (mk_pleq_mk_iff.mp h)

/-- `interp` as a relation homomorphism from `(ProdNum \ {0}, ⊑)` to `(ℕ, ∣)`. -/
noncomputable def interpRelHom :
    RelHom (fun (a b : {x : ProdNum // x ≠ zero}) ↦ a.1 ⊑ b.1) (· ∣ · : ℕ → ℕ → Prop) where
  toFun x := interp x.1
  map_rel' {a _} h := pleq_dvd a.2 h

lemma pleq_prune_iff {x y : ProdNum} : x ⊑ y ↔ x ⊓ y = x := by
  rw [prune_rep]
  constructor
  · intro h; exact (Quotient.sound (PreProdNum.pleq_prune_iff.mp h)).trans mk_rep_eq
  · intro h
    exact PreProdNum.pleq_prune_iff.mpr (Quotient.exact (h.trans mk_rep_eq.symm))


end ProdNum
