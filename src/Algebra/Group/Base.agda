{-# OPTIONS --cubical --safe #-}

-- Groups: a set with an associative operation, a two-sided unit and inverses.
module Algebra.Group.Base where

open import Prelude
open import Foundations.Interval
open import Foundations.Props

record Group : Type (lsuc ℓ) where
  infixl 7 _·_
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

-- Abelian groups: the operation is commutative.
isAbelian : Group {ℓ} → Type ℓ
isAbelian G = (g h : Carrier) → g · h ≡ h · g
  where open Group G
