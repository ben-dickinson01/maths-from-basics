{-# OPTIONS --cubical --safe #-}

-- The kernel of a group homomorphism is a subgroup of the domain.
module Algebra.Group.Kernel where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Algebra.Group.Base
open import Algebra.Group.Properties
open import Algebra.Group.Subgroup
open import Algebra.Group.Homomorphism

module _ (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
         (hom : IsGroupHom G H φ) where
  private
    module G = Group G
    module H = Group H
    module GL = GroupLemmas G
    module HL = GroupLemmas H
  open IsGroupHom hom

  -- x is in the kernel when φ sends it to the unit of H.
  ker : G.Carrier → Type ℓ'
  ker x = φ x ≡ H.ε

  ker-isSubgroup : IsSubgroup G ker
  ker-isSubgroup .IsSubgroup.isPropH x p q = H.CarrierIsSet (φ x) H.ε p q
  ker-isSubgroup .IsSubgroup.ε-closure = pres-ε G H φ hom
  ker-isSubgroup .IsSubgroup.·-closure a b ha hb =
    pres-· a b
    ∙ cong (λ x → x H.· φ b) ha
    ∙ cong (λ x → H.ε H.· x) hb
    ∙ H.left-unit _
  ker-isSubgroup .IsSubgroup.inv-closure a ha =
    pres-inv G H φ hom a
    ∙ cong H.inv ha
    ∙ HL.inv-unit
