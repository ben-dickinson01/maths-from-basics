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

  -- A homomorphism is injective exactly when its kernel is trivial.
  inj→trivial-ker : ((a b : G.Carrier) → φ a ≡ φ b → a ≡ b)
    → (a : G.Carrier) → φ a ≡ H.ε → a ≡ G.ε
  inj→trivial-ker inj a ha = inj a G.ε (ha ∙ sym (pres-ε G H φ hom))

  trivial-ker→inj : ((a : G.Carrier) → φ a ≡ H.ε → a ≡ G.ε)
    → (a b : G.Carrier) → φ a ≡ φ b → a ≡ b
  -- a · inv b is in the kernel, hence ≡ ε, hence a ≡ inv (inv b) ≡ b.
  trivial-ker→inj triv a b p =
    GL.left-inv-unique (G.inv b) a (triv (a G.· G.inv b) el)
    ∙ GL.inv-inv b
    where
      -- φ (a · inv b) ≡ φ a · φ (inv b) ≡ φ b · φ (inv b) ≡ φ (b · inv b) ≡ φ ε ≡ ε
      el : φ (a G.· G.inv b) ≡ H.ε
      el =
        pres-· _ _
        ∙ cong (λ x → x H.· φ (G.inv b)) p
        ∙ sym (pres-· _ _)
        ∙ cong φ (G.right-inv b)
        ∙ pres-ε G H φ hom
