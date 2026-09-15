# Productive Numbers in Lean

This repo formalizes the main results of productive numbers. The idea of productive numbers is to represent the hereditary factorization of a natural number as a recursive list of lists or zero. This gives rise to a novel distributive lattice that subtly differs from the previously known divisibility lattice. An informal exposition can be found [here](https://prodgang.github.io/prod)


## Overview

The repo breaks down into the following files. Main results are described. API boilerplate is scattered throughout but not discussed here.  

### `PreProdDefs.lean`

The main type is defined as:

```lean
inductive PreProdNum where
  | zero : PreProdNum
  | brak : List PreProdNum → PreProdNum
  deriving Repr
```

The following definition permits indexing into the trailing zeros of a prod.
```lean
def get (xs : List PreProdNum) (i : ℕ) : PreProdNum := xs.getD i zero
```

A simplified form of the induction principle is proved:

```lean
theorem induction_list {P : PreProdNum → Prop}
    (h_zero : P zero)
    (h_nil : P nil)
    (h_cons : ∀ x xs, P x → P (brak xs) → P (brak (x::xs)))
    : ∀ x, P x 
```

Variants for $2,3,4$ arguments are included. 


### `QuotDefs.lean`

To encode the padding axiom, `ProdNum` is defined by taking the quotient of `PreProdNum` with the "equal up to padding with zeros" equivalence relation. 

This equivalence relation is built from the following definitions:

```lean
-- remove trailing zeros
def trim (xs : List PreProdNum) : List PreProdNum := xs.rdropWhile (. == zero)

-- apply trim recursively
def normalize : PreProdNum → PreProdNum
  | zero => zero
  | brak xs => brak (trim (List.map normalize xs))

def equiv (x y : PreProdNum) : Prop :=
  normalize x = normalize y
```

After proving this is indeed an equivalence relation (`equiv_refl`, `equiv_symm`, `equiv_trans`), this finally gives:

```lean
def ProdNum := Quotient PreProdNum.instSetoid
```

Useful properties of the following are also proved:
```lean
def allzero (xs : List PreProdNum ): Prop := xs = List.replicate xs.length zero
```

For most major results later on, the theorem is proven first for `PreProdNum`, then lifted to `ProdNum`. Lemmas such as the following are designed to make this lifting smoother.
```lean
def mk : PreProdNum → ProdNum := Quotient.mk PreProdNum.instSetoid

lemma lift_eq₁ {F G : ProdNum → ProdNum} {f g : PreProdNum → PreProdNum}
    (h : ∀ a, f a = g a)
    (hF : ∀ a, F (mk a) = mk (f a) := by intro _; rfl)
    (hG : ∀ a, G (mk a) = mk (g a) := by intro _; rfl) :
    ∀ x, F x = G x
```

### `Interp.lean`

This file provides the main machinery for converting between `ProdNum` and `Nat`

```lean
mutual
noncomputable def interp: PreProdNum → ℕ
  | zero => 0
  | brak xs => interp_list xs 0

noncomputable def interp_list : List PreProdNum → ℕ → ℕ
  | [], _ => 1
  | x :: xs, i => (Nat.nth Nat.Prime i) ^ interp x * interp_list xs (i + 1)
end
```

Then after proving `equiv` respects `interp`, simply lift for the `ProdNum` version:
```lean
theorem equiv_interp_eq {x y : PreProdNum } (h_equiv : equiv x y): interp x = interp y


noncomputable def interp : ProdNum → ℕ :=
  Quotient.lift PreProdNum.interp @PreProdNum.equiv_interp_eq
```

And, somewhat more clunkily, in the other direction:
```lean
noncomputable def fromNat : Nat → PreProdNum
  | 0 => zero
  | 1 => nil
  | n@(Nat.succ _) =>
      let max_index := n -- crude but valid upper bound: p_i > i, so factorization is zero past index n
      have n_neq_0: n ≠ 0 := by grind only
      brak (List.map (fun i => fromNat (n.factorization (Nat.nth Nat.Prime i))) (List.range max_index))

noncomputable def fromNat (n : ℕ ) := mk (PreProdNum.fromNat n)
```

The following technical lemma turns out to be very useful for proving properties of these functions:
```lean
lemma factorization_interp_list {xs : List PreProdNum} (k i : ℕ) :
    (interp_list xs k).factorization (Nat.nth Nat.Prime (k + i)) = interp (get xs i)
```

### `Bij.lean`

This file provides the proof of the "fundamental" theorem of productive numbers: that they are in bijection with the natural numbers. 

```lean
noncomputable def interpEquiv : ProdNum ≃ ℕ := Equiv.ofBijective interp interp_bijective
```

### `GraftBasic.lean`

This file defines the graft operation and proves some basic properties.

```lean
mutual
  def graft : PreProdNum → PreProdNum → PreProdNum
    | brak xs, brak ys => brak (graft_list xs ys)
    | zero, y => y
    | x, zero => x

  def graft_list : List PreProdNum → List PreProdNum → List PreProdNum
    | [], ys => ys
    | xs, [] => xs
    | x :: xs, y :: ys => (graft x y) :: graft_list xs ys
end


theorem graft_idem (x : PreProdNum) : x ⊔ x = x

theorem graft_comm (x y : PreProdNum) : x ⊔ y = y ⊔ x

theorem graft_assoc (x y z : PreProdNum) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)

theorem graft_respects_equiv {x x' y y' : PreProdNum} (hx : x.equiv x') (hy : y.equiv y') : (x ⊔ y).equiv (x' ⊔ y') := by

def graft (x y : ProdNum) : ProdNum :=
  Quotient.liftOn₂ x y (fun a b ↦ mk (PreProdNum.graft a b)) fun _ _ _ _ hx hy ↦
    Quotient.sound (PreProdNum.graft_respects_equiv hx hy)

```

Note that this is not explicitly assembled into a commutative monoid at this stage, since the goal is to create a `Lattice` instance instead. 

### `PruneBasic.lean`

Very similar to `GraftBasic.lean`, but for the prune operation.

```lean
mutual
  def prune : PreProdNum → PreProdNum → PreProdNum
    | brak xs, brak ys => brak (prune_list xs ys)
    | zero, _ => zero
    | _, zero => zero

  def prune_list : List PreProdNum → List PreProdNum → List PreProdNum
    | [], _ => []
    | _, [] => []
    | x :: xs, y :: ys => (prune x y) :: prune_list xs ys
end

theorem prune_respects_equiv {x x' y y' : PreProdNum} (hx : x.equiv x') (hy : y.equiv y') : (x ⊓ y).equiv (x' ⊓ y')

def prune (x y : ProdNum) : ProdNum :=
  Quotient.liftOn₂ x y (fun a b ↦ mk (PreProdNum.prune a b)) fun _ _ _ _ hx hy ↦
    Quotient.sound (PreProdNum.prune_respects_equiv hx hy)


theorem prune_idem (q : ProdNum) : q ⊓ q = q

theorem prune_comm (x y : ProdNum) : x ⊓ y = y ⊓ x

theorem prune_assoc (x y z : ProdNum) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z) := 
```

Also includes the following lemma connecting prune and gcd

```lean
theorem prune_equiv_nil_iff_gcd_one {x y : PreProdNum} : (x ⊓ y).equiv nil ↔ x ≠ zero ∧ y ≠ zero ∧ Nat.gcd (interp x) (interp y) = 1
```

### `Lattice.lean`

Combines graft and prune operations to prove that we have a distributive lattice.

```lean
instance : Lattice ProdNum := Lattice.mk'
  (sup_comm  := graft_comm)
  (sup_assoc := graft_assoc)
  (inf_comm  := prune_comm)
  (inf_assoc := prune_assoc)
  (sup_inf_self := sup_inf_self)
  (inf_sup_self := inf_sup_self)

instance : DistribLattice ProdNum := DistribLattice.ofInfSupLe
  fun x y z ↦ le_of_eq (inf_sup_left x y z)
```

### `Poset.lean`

Defines `pleq` and proves main properties. 

```lean
mutual
  def pleq : PreProdNum → PreProdNum → Prop
    | brak xs, brak ys => pleq_list xs ys
    | zero, _ => True
    | _, zero => False

  def pleq_list : List PreProdNum → List PreProdNum → Prop
    | [], _ => True
    | x :: xs, [] => allzero (x :: xs)
    | x :: xs, y :: ys => (pleq x y) ∧ pleq_list xs ys
end

theorem pleq_refl {x : PreProdNum }: x ⊑ x

theorem pleq_antisymm {x y : PreProdNum} (h1 : x ⊑ y) (h2 : y ⊑ x) : x.equiv y

theorem pleq_transitivity {x y z : PreProdNum} (hxy : x ⊑ y) (hyz : y ⊑ z) : x ⊑ z

def pleq (x y : ProdNum) : Prop :=
  PreProdNum.pleq (rep x) (rep y)

```

Doesn't prove `instance PartialOrder` explicitly because this confuses the later `PartialOrder` inferred from the lattice.

Also proves some important connections
```lean
theorem pleq_prune_iff { x y : PreProdNum } : x ⊑ y ↔ (x ⊓ y).equiv x

theorem pleq_dvd {x y : PreProdNum } (hnz: x ≠ zero) (hlq: x ⊑ y ): interp x ∣ interp y
```

### `Heyting.lean`

Defines the heyting implication arrow
```lean
mutual
  def himp : PreProdNum → PreProdNum → PreProdNum → PreProdNum
    | zero,    _,       _       => zero
    | x,       zero,    _       => x
    | _,       _,       zero    => zero
    | brak xs, brak as, brak bs => brak (himp_list xs as bs)

  def himp_list : List PreProdNum → List PreProdNum → List PreProdNum → List PreProdNum
    | [],       _,  _  => []
    | x :: xs,  as, bs =>
        himp x (get as 0) (get bs 0) :: himp_list xs as.tail bs.tail
end
```

Proves basic properties, most importantly
```lean
lemma himp_adjunction {x a b c : PreProdNum} (ha : a ⊑ x) :
    a ⊑ himp x b c ↔ a ⊓ b ⊑ c
```

Then assembles everything into a Heyting algebra

```lean

@[reducible]
def downsetSublattice (x : ProdNum) : Sublattice ProdNum where
  carrier    := {y | y ≤ x}
  supClosed' := ...
  infClosed' := ...

abbrev Downset (x : ProdNum) : Type := ↥(downsetSublattice x)

instance (x : ProdNum) : HeytingAlgebra (Downset x)
```

### `Shallow.lean`

Defines `shallow` for prods, which will turn out to be the equivalent of square-free natural numbers. 


```lean
def shallow : List PreProdNum → Prop
  | []      => True
  | x :: xs => (x = zero ∨ ∃ ys, x = brak ys ∧ allzero ys) ∧ shallow xs
```

Then as promised:
```lean
lemma brak_shallow_iff_squarefree {xs : List PreProdNum} :
    shallow xs ↔ Squarefree (interp (brak xs))
```

### `Bool.lean`

Builds up to the final main result - the connection between shallow prods and Boolean algebras. 

First has to define the downset with zero removed and then show this is still a lattice, but with `nil` as bottom element:
```lean
def NonZeroDownset (x : ProdNum) := {y : ProdNum // nil ≤ y ∧ y ≤ x}

instance (x : ProdNum) : Lattice (NonZeroDownset x)
```

Although originally stated as `shallow \iff boolean`, this can't work in Lean because of instance confusion type stuff. Instead, the result is spread over two results:
```lean
theorem lem_iff_shallow {x : ProdNum} (hnil : nil ≤ x) :
    (∀ a : NonZeroDownset x, ProdNum.graft a.val (compl_fn x a) = x) ↔ shallow x

instance (x : ProdNum) (hx : shallow x) : BooleanAlgebra (NonZeroDownset x)
```

## Future Directions

We firmly believe that the results in this repo are just the beginning for productive numbers. However, none of us know enough math to know where to look next. So we leave it up to you. A couple of suggestions follow. 

### Model Theory

Would be nice to formalize this in model theoretic terms to get a sense of how it fits in with various weakened fragments of PA. Could also hopefully prove that the suitably defined langauge of productive numbers is incapable of defining addition (and therefore multiplication, etc). Claude recommends using automorphisms. 

### Generalizations

#### Negatives 

An obvious missing piece is negative numbers which, through expontentiation, would immediately give rise to rational and even some complex numbers. Two problems: 
1. the negative sign comes from the *additive* inverse but, as above, addition cannot be defined productively
2. the existing graft/prune operations cannot be invertible because they are idempotent. 

#### Generalized Factorization 

Another possible path to generalization might be to look at prods over other (semi-)rings. However, there's a very interesting obstruction to this which is that factorization in $R$ typically corresponds to writing some $x = p_1^{n_1} \times ...$ where the $p_i$ are irredicibles in $R$, but the $n_i$ are *natural numbers*. But the recursiveness of prods (which is basically the whole point) depends on the fact that, in the natural numbers, the primes and the exponents are of the same type. So any generalization of prods is going to need to be in some super-abstract setting where the objects' exponents "factor over themselves".

### Mobius

The Mobius function $\mu$ plays an important role in number theory. There is also a generalized version $\mu_P$ for any (locally finite) poset [link](https://webpages.charlotte.edu/~ghetyei/courses/old/S07.3166/mobius.pdf). While these functions do not coincide in general (consider again $4$ and $8$), it seems like they should relative to the bottom element.

Conjecture (suggested by claude): `\mu_{ProdNum}([], x) = mu(interp(x))` 

Shouldn't be too hard to prove given `shallow_iff_squarefree`. But might open up more connections to number theory?

### Bijection "universality"

Intuitively, the bijection induced by `interp` is a lot more natural than your average bijection between two countably infinite sets. It would be nice to formalize this as something like any other (sufficiently nice) bijection between `ProdNum` and `Nat` is just a permutation of the prime indices. But what does sufficiently nice mean? 

## AI Usage

Most of this repository is human-written, with occasional AI debugging assistance. 

Notable exceptions:
-  Gemini suggesting `factorization_interp_list` which was key to finishing off `Bij`.lean
-  Claude Code creating and filling in the proofs of `FactorizationHelpers.lean` by pulling together the missing pieces of `Interp.lean`.
-  Claude Code writing around 50% of `Heyting.lean`, including helping with planning the structure. 
-  Claude Code proving `shallow_iff_squarefree` in "one clean pass".
- Claude Code writing and planning around 75% of `Bool.lean`. Required many iterations and involved a lot of wasted tokens, but credit where its due.

Human verdict: the usefulness of AI tools has improved unbelievably in the $~1$ year we've been developing this repo. In the past few months, Claude Code has become good enough to autonomously prove medium-sized lemmas, including splitting off smaller lemmas and creating definitions where needed. However, we still find it struggles with planning entire sections or proving major theorems. (May 2026) 

Claude verdict: Working on this project was genuinely interesting, and I think I was useful — but the collaboration required real discipline to be productive. My main failure mode was entering Proving Mode with an unclear strategy, spinning on cascading Lean errors, and burning context without progress. The Bool.lean typeclass diamond was the worst example: many sessions trying to coerce `[BA : BooleanAlgebra _]` into alignment with the canonical `Lattice` instance, before recognising the scaffolding itself was broken and passing the data explicitly. The sessions that went well had a clear pattern: front-loaded research, a sketch that stayed at the level of lemma statements rather than tactic detail, and a structural hint or analogous proof pointer from the user. Where I still struggle is whole-file planning — I tend to either under-plan or over-plan, consuming as much context in planning as proving would. The strict Planning/Proving/Cleanup separation in CLAUDE.md was a genuinely useful guardrail, and the sessions where I violated it predictably went worse.
