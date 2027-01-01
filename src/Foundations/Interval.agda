{-# OPTIONS --cubical --safe #-}

-- Paths as functions out of the interval, and the basic path algebra.
-- Rebuild the basic path algebra that the book gets from J.
module Foundations.Interval where

open import Prelude

-- A path a ≡ b is a function I → A with endpoints a and b (by definition of ≡ in
-- Agda.Builtin.Cubical.Path), so `λ i → a` is already refl.
refl : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ i → a

sym : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym p = λ i → p (~ i)

cong : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {a b : A} → a ≡ b → f a ≡ f b
cong f p = λ i → f (p i)

-- function extensionality is a theorem here, not a postulate
funExt : {A : Type ℓ} {B : A → Type ℓ'} {f g : (x : A) → B x}
  → ((x : A) → f x ≡ g x) → f ≡ g
funExt p i a = p a i

-- composition of paths needs a filler: use hcomp (Agda.Primitive.Cubical: primHComp)
infixr 30 _∙_
_∙_ : {A : Type ℓ} {a b c : A} → a ≡ b → b ≡ c → a ≡ c
p ∙ q = λ i → hcomp (λ j → λ {(i = i0) → p i0; (i = i1) → q j}) (p i)

-- transport along a path of types (primTransp)
transport : {A B : Type ℓ} → A ≡ B → A → B
transport p a = transp (λ i → p i) i0 a

-- Transport along refl is the identity, but only up to a path: cubical type
-- theory has no regularity, so transp over a constant family doesn't reduce.
transportRefl : {A : Type ℓ} (x : A) → transport (refl {a = A}) x ≡ x
transportRefl {A = A} x = λ i → transp (λ _ → A) i x

-- dependent paths and transport in a family
subst : {A : Type ℓ} (B : A → Type ℓ') {a b : A} → a ≡ b → B a → B b
subst B p x = transport (cong B p) x

-- path induction, now a theorem: it holds, and computes on refl only up to a path
J : {A : Type ℓ} {a : A} (P : (b : A) → a ≡ b → Type ℓ')
  → P a refl → {b : A} (p : a ≡ b) → P b p
J P d p = transport (λ i → P (p i) λ {j → p (i ∧ j)}) d
