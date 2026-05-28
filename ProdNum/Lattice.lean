/-
Copyright (c) 2024 Prod Gang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prod Gang
-/
import ProdNum.GraftBasic
import ProdNum.Poset
import ProdNum.PruneBasic
import ProdNum.QuotDefs
import Mathlib.Order.Lattice

/-!
# Productive Numbers — Lattice Structure

Proves that `ProdNum` is a distributive lattice under graft (`⊔`) and prune (`⊓`).

## Main results

- `PreProdNum.inf_sup_left`: `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)` (PreProdNum level)
- `PreProdNum.sup_inf_self`, `inf_sup_self`: absorption laws
- `instance : Lattice ProdNum`
- `instance : DistribLattice ProdNum`
-/

namespace PreProdNum

/-- Distributivity of prune over graft: `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_left (x y z : PreProdNum) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  revert x y z
  apply PreProdNum.induction_list₃
  case h_zero_left => simp only [zero_prune, graft_zero, implies_true]
  case h_zero_mid => simp only [zero_graft, prune_zero, implies_true]
  case h_zero_right => simp only [graft_zero, prune_zero, implies_true]
  case h_nil_left =>
    simp only [graft, nil_prune_brak_eq_nil, ne_eq, brak_ne_zero, not_false_eq_true,
      graft_nil_eq_self, implies_true]
  case h_nil_mid =>
    simp only [ne_eq, brak_ne_zero, not_false_eq_true, nil_graft_eq_self,
      brak_prune_nil_eq_nil, brak_prune_brak_ne_zero, implies_true]
  case h_nil_right =>
    simp only [ne_eq, brak_ne_zero, not_false_eq_true, graft_nil_eq_self,
      brak_prune_nil_eq_nil, brak_prune_brak_ne_zero, implies_true]
  case h_cons_cons_cons =>
    intros _ _ _ _ _ _ hx hxs
    simp only [prune, graft, brak.injEq, graft_list, prune_list, List.cons.injEq] at hxs ⊢
    exact ⟨hx, hxs⟩


/-- Absorption: `x ⊔ (x ⊓ y) = x`. -/
theorem sup_inf_self (x y : PreProdNum) : x ⊔ (x ⊓ y) = x := by
  revert x y
  apply PreProdNum.induction_list₂
  case h_zero_left => simp only [zero_prune, graft_zero, implies_true]
  case h_zero_right => simp only [prune_zero, graft_zero, implies_true]
  case h_nil_left =>
    simp only [nil_prune_brak_eq_nil, ne_eq, brak_ne_zero, not_false_eq_true,
      graft_nil_eq_self, implies_true]
  case h_nil_right =>
    simp only [brak_prune_nil_eq_nil, ne_eq, brak_ne_zero, not_false_eq_true,
      graft_nil_eq_self, implies_true]
  case h_cons_cons =>
    intro x y xs ys hx hxs
    simp only [graft, prune, brak.injEq, prune_list, graft_list, List.cons.injEq] at hxs ⊢
    exact ⟨hx, hxs⟩

/-- Absorption: `x ⊓ (x ⊔ y) = x`. -/
theorem inf_sup_self (x y : PreProdNum) : x ⊓ (x ⊔ y) = x := by
  revert x y
  apply PreProdNum.induction_list₂
  case h_zero_left => simp only [zero_graft, zero_prune, implies_true]
  case h_zero_right =>  intro x; simp only [graft_zero, prune_idem]
  case h_nil_left =>
    simp only [ne_eq, brak_ne_zero, not_false_eq_true, nil_graft_eq_self,
      nil_prune_brak_eq_nil, implies_true]
  case h_nil_right =>
    simp only [ne_eq, brak_ne_zero, not_false_eq_true, graft_nil_eq_self,
      prune_idem, implies_true]
  case h_cons_cons =>
    intro x y xs ys hx hxs
    simp only [prune, graft, brak.injEq, graft_list, prune_list, List.cons.injEq] at hxs ⊢
    exact ⟨hx, hxs⟩

end PreProdNum

namespace ProdNum

/-- Distributivity of prune over graft on `ProdNum`: `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_left (x y z : ProdNum) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  apply (lift_eq₃ PreProdNum.inf_sup_left) x y z

/-- Absorption on `ProdNum`: `x ⊔ (x ⊓ y) = x`. -/
theorem sup_inf_self (x y : ProdNum) : x ⊔ (x ⊓ y) = x := by
  apply (lift_eq₂ PreProdNum.sup_inf_self) x y

/-- Absorption on `ProdNum`: `x ⊓ (x ⊔ y) = x`. -/
theorem inf_sup_self (x y : ProdNum) : x ⊓ (x ⊔ y) = x := by
  apply (lift_eq₂ PreProdNum.inf_sup_self) x y


/-- `⊔` on `ProdNum` is graft. -/
instance : Max ProdNum := ⟨graft⟩
/-- `⊓` on `ProdNum` is prune. -/
instance : Min ProdNum := ⟨prune⟩

/-- `ProdNum` is a lattice under graft (`⊔`) and prune (`⊓`). -/
instance : Lattice ProdNum := Lattice.mk'
  (sup_comm  := graft_comm)
  (sup_assoc := graft_assoc)
  (inf_comm  := prune_comm)
  (inf_assoc := prune_assoc)
  (sup_inf_self := sup_inf_self)
  (inf_sup_self := inf_sup_self)

/-- `ProdNum` is a distributive lattice. -/
instance : DistribLattice ProdNum := DistribLattice.ofInfSupLe
  fun x y z ↦ le_of_eq (inf_sup_left x y z)


lemma pleq_iff_le {x y : ProdNum} : x ⊑ y ↔ x ≤ y :=
  pleq_prune_iff.trans inf_eq_left

lemma zero_le (y : ProdNum) : ProdNum.zero ≤ y :=
  pleq_iff_le.mp (Quotient.ind (fun _ ↦ mk_pleq_mk_iff.mpr PreProdNum.zero_pleq) y)

/-- `ProdNum.zero` is the bottom element of the lattice. -/
instance : OrderBot ProdNum where
  bot := zero
  bot_le := zero_le

lemma le_of_mk_pleq {a b : PreProdNum} (h : PreProdNum.pleq a b) : (mk a : ProdNum) ≤ mk b :=
  pleq_iff_le.mp (mk_pleq_mk_iff.mpr h)

/-- Any `ProdNum` above `nil` has representative `brak xs` for some `xs`. -/
lemma exists_brak_rep_of_nil_le {x : ProdNum} (h : (nil : ProdNum) ≤ x) :
    ∃ xs, x.rep = PreProdNum.brak xs := by
  rcases hrep : x.rep with _ | xs
  · rw [← pleq_iff_le, ← mk_rep_eq (q := x), hrep, mk_pleq_mk_iff] at h
    exact absurd h (by simp only [PreProdNum.pleq, not_false_eq_true])
  · exact ⟨xs, rfl⟩

end ProdNum
