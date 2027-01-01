{-# OPTIONS --cubical --safe #-}

-- Examples of groups.
module Algebra.Group.Examples where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Algebra.Group.Base

-- The trivial group, on the one-point type.
trivialGroup : Group {ℓ}
trivialGroup .Group.Carrier = Unit
trivialGroup .Group.CarrierIsSet = isSetUnit
trivialGroup .Group._·_ = λ {tt tt → tt}
trivialGroup .Group.ε = tt
trivialGroup .Group.assoc tt tt tt = refl
trivialGroup .Group.left-unit tt = refl
trivialGroup .Group.right-unit tt = refl
trivialGroup .Group.inv tt = tt
trivialGroup .Group.left-inv tt = refl
trivialGroup .Group.right-inv tt = refl
