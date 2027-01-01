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

  -- Two-argument versions, for binary operations on a quotient.
  rec2 : {B : Type ℓ''} → isSet B → (f : A → A → B)
    → ((a b c : A) → R a b → f a c ≡ f b c)
    → ((a b c : A) → R b c → f a b ≡ f a c)
    → A / R → A / R → B
  rec2 Bset f resp₁ resp₂ [ x ] y = rec Bset (f x) (resp₂ x) y
  -- For eq/ in the first argument, the two functions agree at every y, which is
  -- a proposition (equality in the set B), so it can be shown on representatives.
  rec2 Bset f resp₁ resp₂ (eq/ a b x i) y =
    elimProp (λ z → Bset (rec Bset (f a) (resp₂ a) z) (rec Bset (f b) (resp₂ b) z))
             (λ c → resp₁ a b c x) y i
  rec2 Bset f resp₁ resp₂ (squash/ x y p q i j) z =
    Bset (rec2 Bset f resp₁ resp₂ x z) (rec2 Bset f resp₁ resp₂ y z)
         (λ k → rec2 Bset f resp₁ resp₂ (p k) z)
         (λ k → rec2 Bset f resp₁ resp₂ (q k) z) i j

  elimProp2 : {C : A / R → A / R → Type ℓ''} → ((x y : A / R) → isProp (C x y))
    → ((a b : A) → C [ a ] [ b ]) → (x y : A / R) → C x y
  elimProp2 {C = C} Cprop f x y =
    elimProp {B = λ x → (y : A / R) → C x y}
             (λ a → isPropΠ (Cprop a))
             (λ a b → elimProp (λ c → Cprop [ a ] c) (λ c → f a c) b)
             x y

  elimProp3 : {D : A / R → A / R → A / R → Type ℓ''}
    → ((x y z : A / R) → isProp (D x y z))
    → ((a b c : A) → D [ a ] [ b ] [ c ]) → (x y z : A / R) → D x y z
  elimProp3 {D = D} Dprop f x y z =
    elimProp2 {C = λ y z → D x y z}
              (Dprop x)
              (λ a b → elimProp (λ w → Dprop w [ a ] [ b ]) (λ c → f c a b) x)
              y z
