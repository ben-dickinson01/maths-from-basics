{-# OPTIONS --cubical --safe #-}

-- Normal subgroups, and the fact that the kernel of a homomorphism is normal.
module Algebra.Group.Normal where

open import Prelude
open import Foundations.Interval
open import Algebra.Group.Base
open import Algebra.Group.Subgroup
open import Algebra.Group.Homomorphism
open import Algebra.Group.Kernel

-- A subgroup H of G is normal when it is closed under conjugation by any g : G.
record IsNormal (G : Group {ℓ}) (H : Group.Carrier G → Type ℓ') : Type (ℓ ⊔ ℓ') where
  open Group G
  field
    isSubgroup : IsSubgroup G H
    conj-closure : (g h : Carrier) → H h → H (g · h · inv g)
  open IsSubgroup isSubgroup public

module _ (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
         (hom : IsGroupHom G H φ) where
  private
    module G = Group G
    module H = Group H
  open IsGroupHom hom

  ker-isNormal : IsNormal G (ker G H φ hom)
  ker-isNormal .IsNormal.isSubgroup = ker-isSubgroup G H φ hom
  -- φ (g · h · inv g) ≡ φ (g · h) · φ (inv g) ≡ (φ g · φ h) · φ (inv g)
  -- ≡ φ g · φ (inv g) ≡ φ (g · inv g) ≡ φ ε ≡ ε, using φ h ≡ ε.
  ker-isNormal .IsNormal.conj-closure g h kh =
    pres-· _ _
    ∙ cong (λ x → x H.· φ (G.inv g))
           (pres-· _ _
            ∙ cong (λ x → φ g H.· x) kh
            ∙ H.right-unit _)
    ∙ sym (pres-· _ _)
    ∙ cong φ (G.right-inv g)
    ∙ pres-ε G H φ hom
