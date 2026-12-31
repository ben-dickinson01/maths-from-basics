{-# OPTIONS --cubical --safe #-}

-- The h-level hierarchy (the book's is-prop, is-set, is-contr).
module Foundations.Props where

open import Prelude
open import Foundations.Interval

isProp : Type ℓ → Type ℓ
isProp A = (x y : A) → x ≡ y

isSet : Type ℓ → Type ℓ
isSet A = (x y : A) → isProp (x ≡ y)

isContr : Type ℓ → Type ℓ
isContr A = Σ A λ a → (x : A) → x ≡ a

isContr→isProp : {A : Type ℓ} → isContr A → isProp A
isContr→isProp (a , p) = λ x y → p x ∙ sym (p y)

-- every proposition is a set
isProp→isSet : {A : Type ℓ} → isProp A → isSet A
isProp→isSet h = λ x y → isContr→isProp (h x y , λ p i j → hcomp (λ k → λ { (i = i0) → h x (p j) k
        ; (i = i1) → h x (h x y j) k
        ; (j = i0) → h x x k
        ; (j = i1) → h x y k }) x)

-- closure properties
isPropΠ : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isProp (B x)) → isProp ((x : A) → B x)
isPropΠ h f g = funExt (λ x → h x (f x) (g x))

-- Σ-types are not yet available; define them (as a record) before this one.
-- isPropΣ : ...
