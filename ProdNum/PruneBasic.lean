/-
Copyright (c) 2024 Prod Gang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prod Gang
-/
import ProdNum.Interp
import ProdNum.QuotDefs

/-!
# Productive Numbers — Prune (Meet) Operation

Defines the **prune** operation `⊓` on `PreProdNum` and lifts it to `ProdNum`.
Prune is the pointwise meet of two lists, truncating to the shorter:
`brak xs ⊓ brak ys = brak (zipWith (⊓) xs ys)` where the result has length `min |xs| |ys|`.

## Main definitions

- `PreProdNum.prune`, `PreProdNum.prune_list`: the mutual recursive definition
- `ProdNum.prune`: the lifted version, with notation `⊓`

## Main results

- `prune_idem`, `prune_comm`, `prune_assoc`: algebraic laws on `PreProdNum`
- `ProdNum.prune_idem`, `ProdNum.prune_comm`, `ProdNum.prune_assoc`: lifted laws
-/

namespace PreProdNum

mutual
  /-- Pointwise meet of two `PreProdNum` values: `brak xs ⊓ brak ys` zips the lists
  by taking `xs[i] ⊓ ys[i]` at each index, truncating to the shorter length. -/
  def prune : PreProdNum → PreProdNum → PreProdNum
    | brak xs, brak ys => brak (prune_list xs ys)
    | zero, _ => zero
    | _, zero => zero

  /-- Pointwise meet on the underlying lists; truncates to the shorter. -/
  def prune_list : List PreProdNum → List PreProdNum → List PreProdNum
    | [], _ => []
    | _, [] => []
    | x :: xs, y :: ys => (prune x y) :: prune_list xs ys
end


infixl:70 " ⊓ " => prune


@[simp]
lemma zero_prune (x : PreProdNum) : zero ⊓ x = zero := by simp only [prune]

@[simp]
lemma prune_zero (x : PreProdNum) : x ⊓ zero = zero := by
  cases x <;> simp only [prune]

@[simp]
lemma prune_list_nil_right (xs : List PreProdNum) : prune_list xs [] = [] := by
  cases xs <;> rfl

@[simp]
lemma prune_list_nil_left (xs : List PreProdNum) : prune_list [] xs = [] := by
  simp only [prune_list]

@[simp]
lemma brak_prune_nil_eq_nil (xs : List PreProdNum) : (brak xs) ⊓ nil = nil := by
    cases xs <;> simp only [prune, prune_list_nil_right]


@[simp]
lemma nil_prune_brak_eq_nil (xs : List PreProdNum) : nil ⊓ (brak xs) = nil := by
  cases xs <;> simp only [prune, prune_list_nil_left]


lemma brak_prune_brak_ne_zero (xs ys : List PreProdNum) : (brak xs) ⊓ (brak ys) ≠ zero := by
  simp only [prune, ne_eq, reduceCtorEq, not_false_eq_true]

lemma cons_prune_cons {xs ys : List PreProdNum} {x y : PreProdNum} :
    (brak (x::xs)) ⊓ (brak (y::ys)) = brak ((x ⊓ y)::(prune_list xs ys)) := by
  simp only [prune, prune_list]

lemma prune_list_cons {x y : PreProdNum} {xs ys : List PreProdNum} :
    prune_list (x::xs) (y::ys) = (x ⊓ y) :: prune_list xs ys := by
  simp only [prune_list]

lemma get_prune_list (xs ys : List PreProdNum) (i : ℕ) :
    get (prune_list xs ys) i = prune (get xs i) (get ys i) := by
  induction xs generalizing ys i with
  | nil => simp only [prune_list, get_nil, zero_prune]
  | cons xh xt ih =>
    cases ys with
    | nil => simp only [prune_list, get_nil, prune_zero]
    | cons yh yt =>
      simp only [prune_list]; cases i with
      | zero => simp only [get_cons_zero]
      | succ n => simp only [get_cons_succ, ih]


lemma prune_eq_zero_iff {x y : PreProdNum } : x ⊓ y = zero ↔ x = zero ∨ y = zero := by
  constructor
  · intro h
    cases x <;> cases y <;> simp only [brak_ne_zero, or_self, or_true, or_false]
    simp only [prune, brak_ne_zero] at h
  · rintro (rfl | rfl) <;> simp


lemma prune_list_allzero_iff {xs ys : List PreProdNum} :
    allzero (prune_list xs ys) ↔ ∀ i, get xs i = zero ∨ get ys i = zero := by
  constructor
  · intro h i
    have := allzero_get_zero h i
    rwa [get_prune_list, prune_eq_zero_iff] at this
  · intro h
    rw [allzero_iff]
    intro x hx
    obtain ⟨i, hi⟩ := mem_imp_exists_get hx
    rw [← hi, get_prune_list]
    cases h i with
    | inl hgx => rw [hgx, zero_prune]
    | inr hgy => rw [hgy, prune_zero]


lemma allzero_prune_eq_replicate {xs ys : List PreProdNum} (haz : allzero xs) :
    ((brak xs) ⊓ (brak ys)) = brak (List.replicate (min xs.length ys.length) zero) := by
  simp only [prune]
  induction xs generalizing ys with
  | nil => simp only [prune_list, List.length_nil, Nat.zero_min, List.replicate_zero]
  | cons x xs ih =>
    obtain ⟨hxz, hxsaz⟩ := allzero_cons haz
    subst hxz
    cases ys with
    | nil =>
      simp only [prune_list, List.length_cons, List.length_nil,
        Nat.le_add_left, Nat.min_eq_right, List.replicate_zero]
    | cons y ys =>
      simp only [prune_list, zero_prune, List.length_cons]
      have hmin : min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 := by omega
      rw [hmin, List.replicate_succ]
      specialize ih hxsaz
      · exact ys
      simp only [brak.injEq, List.cons.injEq, true_and]
      simp only [brak.injEq] at ih
      exact ih

theorem prune_idem (x : PreProdNum) : x ⊓ x = x := by
  induction x using PreProdNum.induction_list with
  | h_zero => apply prune_zero
  | h_nil => exact brak_prune_nil_eq_nil _
  | h_cons xs ih =>
    simp_all only [prune, brak.injEq, prune_list]


theorem prune_comm (x y : PreProdNum) : x ⊓ y = y ⊓ x := by
  revert x y
  apply PreProdNum.induction_list₂
  case h_zero_left => simp only [zero_prune, prune_zero, implies_true]
  case h_zero_right => simp only [prune_zero, zero_prune, implies_true]
  case h_nil_left => simp only [nil_prune_brak_eq_nil, brak_prune_nil_eq_nil, implies_true]
  case h_nil_right => simp only [brak_prune_nil_eq_nil, nil_prune_brak_eq_nil, implies_true]
  case h_cons_cons =>
    intro x y xs ys hx hxs
    simp only [prune, brak.injEq, prune_list, List.cons.injEq] at hxs ⊢
    exact ⟨hx, hxs⟩


theorem prune_assoc (x y z : PreProdNum) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) := by
  revert x y z
  apply PreProdNum.induction_list₃
  case h_zero_left => simp only [zero_prune, implies_true];
  case h_zero_mid => simp only [zero_prune, prune_zero, implies_true]
  case h_zero_right => simp only [prune_zero, implies_true]
  case h_nil_left => simp only [prune, prune_list_nil_left, nil_prune_brak_eq_nil, implies_true];
  case h_nil_mid => simp only [brak_prune_nil_eq_nil, nil_prune_brak_eq_nil, implies_true]
  case h_nil_right => simp only [prune, brak_prune_nil_eq_nil, prune_list_nil_right, implies_true]
  case h_cons_cons_cons =>
    intros x y z xs ys zs hx hxs
    simp only [prune, brak.injEq, prune_list, List.cons.injEq] at ⊢ hxs
    exact ⟨hx, hxs⟩


lemma prune_trim_equiv {xs ys : List PreProdNum} :
    nil.equiv (brak xs) → nil.equiv (brak xs ⊓ brak ys) := by
  intro h1
  have haz : allzero xs := by exact nil_equiv_brak_iff_allzero.mp h1
  simp only [allzero_prune_eq_replicate haz]
  simp only [nil_equiv_brak_iff_allzero, allzero, List.length_replicate]

theorem prune_respects_equiv {x x' y y' : PreProdNum} (hx : x.equiv x') (hy : y.equiv y') :
    (x ⊓ y).equiv (x' ⊓ y') := by
  revert x x' y y'
  apply induction_list₄
  case h_zero1 =>
    intro x y z h1 h2; rw [equiv_zero_eq_zero h1]; simp only [zero_prune]; rfl
  case h_zero2 =>
    intro x y z h1 h2; rw [zero_equiv_eq_zero h1]; simp only [zero_prune]; rfl
  case h_zero3 =>
    intro x y z h1 h2; rw [equiv_zero_eq_zero h2]; simp only [prune_zero]; rfl
  case h_zero4 =>
    intro x y z h1 h2; rw [zero_equiv_eq_zero h2]; simp only [prune_zero]; rfl
  case h_nil1 =>
    intros; simp only [nil_prune_brak_eq_nil]; apply prune_trim_equiv; assumption
  case h_nil2 =>
    intros; simp only [nil_prune_brak_eq_nil]
    apply equiv_symm; apply prune_trim_equiv; apply equiv_symm; assumption
  case h_nil3 =>
    intros ws xs zs h1 h2
    rw [prune_comm (brak xs) (brak zs)]; simp only [brak_prune_nil_eq_nil]
    apply prune_trim_equiv; exact h2
  case h_nil4 =>
    intros ws xs zs h1 h2
    rw [prune_comm (brak ws) (brak zs)]; simp only [brak_prune_nil_eq_nil]
    apply equiv_symm; apply prune_trim_equiv; apply equiv_symm; exact h2
  case h_cons_cons_cons_cons =>
    intro w x y z ws xs ys zs h hs h1 h2
    simp only [cons_prune_cons]
    obtain ⟨h1h, h1t⟩ := cons_equiv_cons_iff.mpr h1
    obtain ⟨h2h, h2t⟩ := cons_equiv_cons_iff.mpr h2
    simp only [prune] at hs
    exact cons_equiv_cons_iff.mp ⟨h h1h h2h, hs h1t h2t⟩

-- non-zero hypotheses required because gcd(0, x) = x but 0 ⊓ x = 0 so there's a mismatch
theorem prune_equiv_nil_iff_gcd_one {x y : PreProdNum} :
    (x ⊓ y).equiv nil ↔ x ≠ zero ∧ y ≠ zero ∧ Nat.gcd (interp x) (interp y) = 1 := by
  constructor
  · revert x y
    apply induction_list₂
    case h_zero_left =>
      intro y h; rw [zero_prune] at h; absurd equiv_zero_eq_zero h; exact brak_ne_zero
    case h_zero_right =>
      intro y h; rw [prune_zero] at h; absurd equiv_zero_eq_zero h; exact brak_ne_zero
    case h_nil_left =>
      intro ys h
      simp only [interp, interp_nil, Nat.gcd_one_left, and_true]
      exact ⟨brak_ne_zero, brak_ne_zero⟩
    case h_nil_right =>
      intro xs h
      simp only [interp, interp_nil, Nat.gcd_one_right, and_true]
      exact ⟨brak_ne_zero, brak_ne_zero⟩
    case h_cons_cons =>
      intro x y xs ys ih hs hnil
      refine ⟨brak_ne_zero, brak_ne_zero, ?_⟩
      simp only [interp, Nat.gcd_eq_one_iff]; intro c hcx hcy
      rw [prune] at hnil
      have haz := brak_equiv_nil_iff_allzero.mp hnil
      rw [prune_list_allzero_iff] at haz
      have hcnz : c ≠ 0 := by
        intro hc; rw [hc, Nat.zero_dvd] at hcx; exact interp_list_neq_zero (x :: xs) hcx
      apply (Nat.factorization_prime_le_iff_dvd hcnz (interp_list_neq_zero (x::xs))).mpr at hcx
      apply (Nat.factorization_prime_le_iff_dvd hcnz (interp_list_neq_zero (y::ys))).mpr at hcy
      suffices hz : ∀ p, Nat.Prime p → c.factorization p = 0 by
        apply Nat.eq_of_factorization_eq; exact hcnz; omega
        intro p; rw [Nat.factorization_one]
        by_cases hp : Nat.Prime p; apply hz p hp; apply Nat.factorization_eq_zero_of_not_prime c hp
      intro p hp
      obtain ⟨i, hi⟩ := prime_index hp
      specialize hcx p; specialize hcy p
      rw [hi] at hcx hcy
      rw [factorization_interp_list_zero] at hcx hcy
      cases haz i with
      | inl h =>
        simp only [Nat.prime_nth_prime, h, interp_zero, nonpos_iff_eq_zero, forall_const] at hcx
        simp only [hi, hcx]
      | inr h =>
        simp only [Nat.prime_nth_prime, h, interp_zero, nonpos_iff_eq_zero, forall_const] at hcy
        simp only [hi, hcy]


  · revert x y
    apply induction_list₂

    case h_zero_left => intro y h; absurd h.1; rfl
    case h_zero_right => intro x h; absurd h.2.1; rfl
    case h_nil_left => intro xs h; rw [nil_prune_brak_eq_nil]; exact equiv_refl nil
    case h_nil_right => intro ys h; rw [brak_prune_nil_eq_nil]; rfl
    case h_cons_cons =>
      intro x y xs ys ih hs hnil
      rw [prune, prune_list, brak_equiv_nil_iff_allzero, ← prune_list_cons,
        prune_list_allzero_iff]
      intro i
      apply gcd_one_imp_pointwise_zero
      simpa only [interp] using hnil.2.2



end PreProdNum

namespace ProdNum

/-- Lift `prune` to `ProdNum`. -/
def prune (x y : ProdNum) : ProdNum :=
  Quotient.liftOn₂ x y (fun a b ↦ mk (PreProdNum.prune a b)) fun _ _ _ _ hx hy ↦
    Quotient.sound (PreProdNum.prune_respects_equiv hx hy)

infixl:70 " ⊓ " => prune

/-- compute on `mk`ed representatives -/
lemma prune_mk_mk (x y : PreProdNum) : (mk x) ⊓ (mk y) = mk (x ⊓ y) := rfl

/-- Express prune in terms of normalized representatives. -/
lemma prune_rep (x y : ProdNum) : x ⊓ y = mk (x.rep ⊓ y.rep) := by
  conv_lhs => rw [← mk_rep_eq (q := x), ← mk_rep_eq (q := y)]
  exact prune_mk_mk x.rep y.rep

theorem prune_idem (q : ProdNum) : q ⊓ q = q := by
  revert q; apply lift_eq₁ PreProdNum.prune_idem

theorem prune_comm (x y : ProdNum) : x ⊓ y = y ⊓ x := by
  revert x y; apply lift_eq₂ PreProdNum.prune_comm

theorem prune_assoc (x y z : ProdNum) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) := by
  revert x y z; apply lift_eq₃ PreProdNum.prune_assoc

end ProdNum
