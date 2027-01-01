{-# OPTIONS --cubical --safe #-}

-- Propositional truncation, as a higher inductive type, and the existential
-- quantifier built from it.
module Foundations.PropTrunc where

open import Prelude
open import Foundations.Interval
open import Foundations.Props

data ∥_∥ (A : Type ℓ) : Type ℓ where
  ∣_∣ : A → ∥ A ∥
  squash : (x y : ∥ A ∥) → x ≡ y

isPropPropTrunc : {A : Type ℓ} → isProp ∥ A ∥
isPropPropTrunc = squash

-- The universal property: maps out of ∥ A ∥ into a proposition.
rec : {A : Type ℓ} {P : Type ℓ'} → isProp P → (A → P) → ∥ A ∥ → P
rec Pprop f ∣ x ∣ = f x
rec Pprop f (squash x y i) = Pprop (rec Pprop f x) (rec Pprop f y) i

-- "There exists": the truncated Σ, remembering that a witness exists, not which.
∃ : (A : Type ℓ) (B : A → Type ℓ') → Type (ℓ ⊔ ℓ')
∃ A B = ∥ Σ A B ∥
