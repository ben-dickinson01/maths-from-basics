{-# OPTIONS --cubical --safe #-}

-- Univalence: ua is an equivalence, with pathToEquiv as its inverse.
module Foundations.Univalence where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Foundations.Equiv

-- ua of the identity equivalence is the constant path.
uaIdEquiv : {A : Type ℓ} → ua (idEquiv A) ≡ refl
uaIdEquiv {A = A} = λ i j → primGlue A {φ = i ∨ ~ j ∨ j} (λ .p → A) λ p → idEquiv A

-- The round trip: ua undoes pathToEquiv.
uaη : {A B : Type ℓ} (p : A ≡ B) → ua (pathToEquiv p) ≡ p
uaη p = J (λ C q → ua (pathToEquiv q) ≡ q) base p
  where
    -- pathToEquiv refl is idEquiv, since isEquiv is a proposition and
    -- transport refl is id up to transportRefl.
    base = cong ua (Σ≡Prop isPropIsEquiv (funExt transportRefl)) ∙ uaIdEquiv

-- An equivalence between propositions is unique.
isPropPropEquiv : {P Q : Type ℓ} → isProp P → isProp Q → isProp (P ≃ Q)
isPropPropEquiv Pprop Qprop = isPropΣ (isPropΠ (λ _ → Qprop)) isPropIsEquiv

-- So is a path between propositions: it is a retract of the equivalences.
isPropPropPath : {P Q : Type ℓ} → isProp P → isProp Q → isProp (P ≡ Q)
isPropPropPath Pprop Qprop =
  isPropRetract pathToEquiv ua uaη (isPropPropEquiv Pprop Qprop)

-- The type of propositions at a fixed universe level.
hProp : (ℓ : Level) → Type (lsuc ℓ)
hProp ℓ = Σ (Type ℓ) isProp

-- hProp is a set: this needs univalence, and is what lets a quotient be mapped
-- into it (see effectiveness).
isSetHProp : {ℓ : Level} → isSet (hProp ℓ)
isSetHProp (A , Aprop) (B , Bprop) p q i j =
  c i j
  , isProp→PathP fam c (λ k → snd (p k)) (λ k → snd (q k)) i j
  where
    -- The first components of p and q agree, since paths between propositions are unique.
    c = isPropPropPath Aprop Bprop (cong fst p) (cong fst q)

    -- Dependent paths over r in the family isProp form a proposition.
    fam = λ r → isSet→isPropPathP (λ T → isProp→isSet isPropisProp) r Aprop Bprop
