{-# OPTIONS --cubical --safe #-}

-- The direct product of two groups, with the operations taken componentwise.
module Algebra.Group.Product where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Algebra.Group.Base
open import Algebra.Group.Homomorphism

module _ (G : Group {ℓ}) (H : Group {ℓ'}) where
  private
    module G = Group G
    module H = Group H

  GroupProduct : Group {ℓ ⊔ ℓ'}
  GroupProduct .Group.Carrier = Σ G.Carrier (λ _ → H.Carrier)
  GroupProduct .Group.CarrierIsSet = isSetΣ G.CarrierIsSet λ x → H.CarrierIsSet
  GroupProduct .Group._·_ (g , a) (h , b) = (g G.· h) , (a H.· b)
  GroupProduct .Group.ε = G.ε , H.ε
  GroupProduct .Group.inv (g , a) = G.inv g , H.inv a
  GroupProduct .Group.assoc (g , a) (h , b) (k , c) = λ i → G.assoc g h k i , H.assoc a b c i
  GroupProduct .Group.left-unit (g , a) = λ i → G.left-unit g i , H.left-unit a i
  GroupProduct .Group.right-unit (g , a) = λ i → G.right-unit g i , H.right-unit a i
  GroupProduct .Group.left-inv (g , a) = λ i → G.left-inv g i , H.left-inv a i
  GroupProduct .Group.right-inv (g , a) = λ i → G.right-inv g i , H.right-inv a i

  -- The two projections are homomorphisms.
  π₁ : GroupHom GroupProduct G
  π₁ = record
    { fun = fst
    ; isHom = record { pres-· = λ a b → refl }
    }

  π₂ : GroupHom GroupProduct H
  π₂ = record
    { fun = snd
    ; isHom = record { pres-· = λ a b → refl }
    }

  -- A pair of homomorphisms out of K is a homomorphism into the product.
  pairHom : {K : Group {ℓ''}} → GroupHom K G → GroupHom K H → GroupHom K GroupProduct
  pairHom f g = record
    { fun = λ x → GroupHom.fun f x , GroupHom.fun g x
    ; isHom = record
        { pres-· = λ a b i →
            IsGroupHom.pres-· (GroupHom.isHom f) a b i
            , IsGroupHom.pres-· (GroupHom.isHom g) a b i
        }
    }

  -- Projecting a pair of homomorphisms recovers each of them.
  π₁-pairHom : {K : Group {ℓ''}} (f : GroupHom K G) (g : GroupHom K H)
    → compHom π₁ (pairHom f g) ≡ f
  π₁-pairHom f g = GroupHom≡ refl

  π₂-pairHom : {K : Group {ℓ''}} (f : GroupHom K G) (g : GroupHom K H)
    → compHom π₂ (pairHom f g) ≡ g
  π₂-pairHom f g = GroupHom≡ refl

  -- Uniqueness: a homomorphism into the product is determined by its two projections.
  pairHom-unique : {K : Group {ℓ''}} (f : GroupHom K G) (g : GroupHom K H)
    (h : GroupHom K GroupProduct)
    → compHom π₁ h ≡ f → compHom π₂ h ≡ g → h ≡ pairHom f g
  pairHom-unique f g h p q = GroupHom≡ (funExt λ x → λ i → GroupHom.fun (p i) x , GroupHom.fun (q i) x)
