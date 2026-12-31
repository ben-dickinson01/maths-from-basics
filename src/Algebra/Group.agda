{-# OPTIONS --cubical --safe #-}

-- Groups: a set with an associative operation, a two-sided unit and inverses.
module Algebra.Group where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Algebra.Monoid

record Group : Type (lsuc ℓ) where
  field
    Carrier : Type ℓ
    CarrierIsSet : isSet Carrier
    _·_ : Carrier → Carrier → Carrier
    ε : Carrier
    assoc : (x y z : Carrier) → (x · y) · z ≡ x · (y · z)
    left-unit : (x : Carrier) → (ε · x) ≡ x
    right-unit : (x : Carrier) → (x · ε) ≡ x
    inv : Carrier → Carrier
    left-inv : (x : Carrier) → (inv x) · x ≡ ε
    right-inv : (x : Carrier) → x · (inv x) ≡ ε