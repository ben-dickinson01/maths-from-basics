{-# OPTIONS --cubical --safe #-}

-- Definition of a Subgroup
module Algebra.Group.Subgroup where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Algebra.Group.Base

record IsSubgroup (G : Group {ℓ}) (H : (Group.Carrier G) → Type ℓ') : Type (ℓ ⊔ ℓ') where
  open Group G
  field
    isPropH : (x : Carrier) → isProp (H x)
    ε-closure : H ε
    ·-closure : (a b : Carrier) → H a → H b → H (a · b)
    inv-closure : (a : Carrier) → H a → H (inv a)

-- A subgroup is itself a group, on the carrier Σ Carrier H. The laws hold
-- because they hold in G and H is proposition-valued (Σ≡Prop).
module _ (G : Group {ℓ}) (H : Group.Carrier G → Type ℓ') (p : IsSubgroup G H) where
  open Group G
  open IsSubgroup p

  IsSubgroup→Group : Group {ℓ ⊔ ℓ'}
  IsSubgroup→Group .Group.Carrier = Σ Carrier H
  IsSubgroup→Group .Group.CarrierIsSet =
    isSetΣ CarrierIsSet (λ x → isProp→isSet (isPropH x))
  IsSubgroup→Group .Group._·_ (a , ha) (b , hb) = (a · b) , ·-closure a b ha hb
  IsSubgroup→Group .Group.ε = ε , ε-closure
  IsSubgroup→Group .Group.inv (a , ha) = inv a , inv-closure a ha
  IsSubgroup→Group .Group.assoc (a , _) (b , _) (c , _) = Σ≡Prop isPropH (assoc a b c)
  IsSubgroup→Group .Group.left-unit (a , _) = Σ≡Prop isPropH (left-unit a)
  IsSubgroup→Group .Group.right-unit (a , _) = Σ≡Prop isPropH (right-unit a)
  IsSubgroup→Group .Group.left-inv (a , _) = Σ≡Prop isPropH (left-inv a)
  IsSubgroup→Group .Group.right-inv (a , _) = Σ≡Prop isPropH (right-inv a)
