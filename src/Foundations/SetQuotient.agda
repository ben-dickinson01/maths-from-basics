{-# OPTIONS --cubical --safe #-}

-- Set quotients, as a higher inductive type.
module Foundations.SetQuotient where

open import Prelude
open import Foundations.Interval
open import Foundations.Props

infix 5 _/_

data _/_ (A : Type ℓ) (R : A → A → Type ℓ') : Type (ℓ ⊔ ℓ') where
  [_] : A → A / R
  eq/ : (a b : A) → R a b → [ a ] ≡ [ b ]
  squash/ : (x y : A / R) (p q : x ≡ y) → p ≡ q

module _ {A : Type ℓ} {R : A → A → Type ℓ'} where

  isSetSetQuotient : isSet (A / R)
  isSetSetQuotient = squash/

  -- Maps out of the quotient into a set: a function that respects R.
  rec : {B : Type ℓ''} → isSet B → (f : A → B) → ((a b : A) → R a b → f a ≡ f b)
    → A / R → B
  rec Bset f resp [ x ] = f x
  rec Bset f resp (eq/ a b x i) = resp a b x i
  rec Bset f resp (squash/ x y p q i j) =
    Bset (rec Bset f resp x) (rec Bset f resp y)
         (λ k → rec Bset f resp (p k)) (λ k → rec Bset f resp (q k)) i j

  -- Proving a property of every element of the quotient.
  elimProp : {B : A / R → Type ℓ''} → ((x : A / R) → isProp (B x))
    → ((a : A) → B [ a ]) → (x : A / R) → B x
  elimProp Bprop f [ x ] = f x
  elimProp Bprop f (eq/ a b x i) = isProp→PathP Bprop (eq/ a b x) (f a) (f b) i
  -- The square over squash/ is a dependent path in the propositions
  -- "dependent paths over r", as in isSetΣ.
  elimProp Bprop f (squash/ x y p q i j) =
    isProp→PathP
      (λ r → isSet→isPropPathP (λ z → isProp→isSet (Bprop z)) r
               (elimProp Bprop f x) (elimProp Bprop f y))
      (squash/ x y p q)
      (λ k → elimProp Bprop f (p k)) (λ k → elimProp Bprop f (q k)) i j
