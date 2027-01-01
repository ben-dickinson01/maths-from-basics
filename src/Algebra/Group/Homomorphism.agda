{-# OPTIONS --cubical --safe #-}

-- Definition of Group Homomorphisms
module Algebra.Group.Homomorphism where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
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

-- The identity is a homomorphism.
id-isGroupHom : (G : Group {ℓ}) → IsGroupHom G G id
id-isGroupHom G .IsGroupHom.pres-· a b = refl

-- Composites of homomorphisms are homomorphisms.
module _ (G : Group {ℓ}) (H : Group {ℓ'}) (K : Group {ℓ''})
         (φ : Group.Carrier G → Group.Carrier H)
         (ψ : Group.Carrier H → Group.Carrier K)
         (homφ : IsGroupHom G H φ) (homψ : IsGroupHom H K ψ) where

  ∘-isGroupHom : IsGroupHom G K (ψ ∘ φ)
  ∘-isGroupHom .IsGroupHom.pres-· a b =
    cong ψ (IsGroupHom.pres-· homφ _ _) ∙ IsGroupHom.pres-· homψ _ _

-- A bundled homomorphism: a function together with a proof that it preserves ·.
record GroupHom (G : Group {ℓ}) (H : Group {ℓ'}) : Type (ℓ ⊔ ℓ') where
  field
    fun : Group.Carrier G → Group.Carrier H
    isHom : IsGroupHom G H fun

idHom : (G : Group {ℓ}) → GroupHom G G
idHom G = record { fun = id ; isHom = id-isGroupHom G }

-- compHom ψ φ is "ψ after φ", in the order of function composition.
compHom : {G : Group {ℓ}} {H : Group {ℓ'}} {K : Group {ℓ''}}
  → GroupHom H K → GroupHom G H → GroupHom G K
compHom {G = G} {H = H} {K = K} ψ φ = record
  { fun = GroupHom.fun ψ ∘ GroupHom.fun φ
  ; isHom = ∘-isGroupHom G H K
      (GroupHom.fun φ) (GroupHom.fun ψ)
      (GroupHom.isHom φ) (GroupHom.isHom ψ)
  }

-- Being a homomorphism is a property of a function, not extra structure.
isPropIsGroupHom : (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
  → isProp (IsGroupHom G H φ)
isPropIsGroupHom G H φ x y = λ i → record
  { pres-· = λ a b →
      Group.CarrierIsSet H _ _ (IsGroupHom.pres-· x a b) (IsGroupHom.pres-· y a b) i
  }

-- Two bundled homomorphisms are equal as soon as their underlying functions are.
GroupHom≡ : {G : Group {ℓ}} {H : Group {ℓ'}} {f g : GroupHom G H}
  → GroupHom.fun f ≡ GroupHom.fun g → f ≡ g
GroupHom≡ {G = G} {H = H} {f = f} {g = g} p i .GroupHom.fun x = p i x
GroupHom≡ {G = G} {H = H} {f = f} {g = g} p i .GroupHom.isHom =
  isProp→PathP (isPropIsGroupHom G H) p (GroupHom.isHom f) (GroupHom.isHom g) i
