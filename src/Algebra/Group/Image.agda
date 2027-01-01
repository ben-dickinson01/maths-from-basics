{-# OPTIONS --cubical --safe #-}

-- The image of a group homomorphism is a subgroup of the codomain.
module Algebra.Group.Image where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Foundations.PropTrunc
open import Algebra.Group.Base
open import Algebra.Group.Properties
open import Algebra.Group.Subgroup
open import Algebra.Group.Homomorphism

module _ (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
         (hom : IsGroupHom G H φ) where
  private
    module G = Group G
    module H = Group H
    module HL = GroupLemmas H
  open IsGroupHom hom

  -- y is in the image when some x is sent to it. The truncation makes this a
  -- proposition: it records that a preimage exists, not which one.
  im : H.Carrier → Type (ℓ ⊔ ℓ')
  im y = ∃ G.Carrier (λ x → φ x ≡ y)

  im-isSubgroup : IsSubgroup H im
  im-isSubgroup .IsSubgroup.isPropH y = squash
  im-isSubgroup .IsSubgroup.ε-closure = ∣ G.ε , pres-ε G H φ hom ∣
  -- Unpack both witnesses (into the proposition im (a · b)), then use g · h.
  im-isSubgroup .IsSubgroup.·-closure a b ha hb =
    rec squash
      (λ { (g , φga) →
        rec squash
          (λ { (h , φhb) →
            ∣ (g G.· h)
            , ( pres-· g h
              ∙ cong (λ x → x H.· φ h) φga
              ∙ cong (λ x → a H.· x) φhb) ∣ })
          hb })
      ha
  im-isSubgroup .IsSubgroup.inv-closure a ha =
    rec squash
      (λ { (x , φx) →
        ∣ G.inv x , (pres-inv G H φ hom x ∙ cong H.inv φx) ∣ })
      ha
