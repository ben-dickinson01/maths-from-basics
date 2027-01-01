{-# OPTIONS --cubical --safe #-}

-- Definition of Group Homomorphisms
module Algebra.Group.Homomorphism where

open import Prelude
open import Foundations.Interval
open import Algebra.Group.Base
open import Algebra.Group.Properties

record IsGroupHom (G : Group {ℓ}) (H : Group {ℓ'})
                  (φ : Group.Carrier G → Group.Carrier H) : Type (ℓ ⊔ ℓ') where
  private
    module G = Group G
    module H = Group H
  field
    pres-· : (a b : G.Carrier) → φ (G._·_ a b) ≡ H._·_ (φ a) (φ b)

-- A homomorphism also preserves the unit and inverses.
module _ (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
         (hom : IsGroupHom G H φ) where
  private
    module G = Group G
    module H = Group H
    module GL = GroupLemmas G
    module HL = GroupLemmas H
  open IsGroupHom hom

  pres-ε : φ G.ε ≡ H.ε
  -- φ ε · φ ε ≡ φ (ε · ε) ≡ φ ε ≡ φ ε · ε, so cancel φ ε on the left.
  pres-ε = HL.left-cancel (φ G.ε) (φ G.ε) H.ε
    (sym (H.right-unit (φ G.ε)
          ∙ cong φ (sym (G.left-unit G.ε))
          ∙ pres-· G.ε G.ε))

  pres-inv : (a : G.Carrier) → φ (G.inv a) ≡ H.inv (φ a)
  -- φ a · φ (inv a) ≡ φ (a · inv a) ≡ φ ε ≡ ε, so φ (inv a) is the inverse of φ a.
  pres-inv a = HL.right-inv-unique (φ a) (φ (G.inv a))
    (sym (pres-· _ _) ∙ cong φ (G.right-inv a) ∙ pres-ε)
