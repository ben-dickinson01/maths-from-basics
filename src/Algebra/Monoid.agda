{-# OPTIONS --cubical --safe #-}

-- Monoids: a set with an associative operation and a two-sided unit.
module Algebra.Monoid where

open import Prelude
open import Foundations.Interval
open import Foundations.Props

record Monoid : Type (lsuc ℓ) where
  infixl 7 _·_
  field
    Carrier : Type ℓ
    CarrierIsSet : isSet Carrier
    _·_ : Carrier → Carrier → Carrier
    ε : Carrier
    assoc : (x y z : Carrier) → (x · y) · z ≡ x · (y · z)
    left-unit : (x : Carrier) → (ε · x) ≡ x
    right-unit : (x : Carrier) → (x · ε) ≡ x
