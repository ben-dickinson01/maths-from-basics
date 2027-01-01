{-# OPTIONS --cubical --safe #-}

-- Equivalences. The Glue primitive only accepts Agda's own `_≃_` and `isEquiv`
-- (BUILTIN EQUIV), so these are imported, not defined here.
module Foundations.Equiv where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Agda.Builtin.Cubical.Glue public
  using (isEquiv; equiv-proof; _≃_; equivFun; primGlue)

idEquiv : (A : Type ℓ) → A ≃ A
idEquiv A = id , record
  { equiv-proof = λ y →
      (y , refl)
      -- The fibre of id over y is contractible: slide any (x , p) along p to (y , refl).
      , λ { (x , p) → λ i → (sym p i , λ j → p (~ i ∨ j)) }
  }

-- For propositions, a logical equivalence is an equivalence.
propBiimpl→Equiv : {A : Type ℓ} {B : Type ℓ'} → isProp A → isProp B
  → (A → B) → (B → A) → A ≃ B
propBiimpl→Equiv Aprop Bprop f g .fst = f
-- The centre is g y. Any other point of the fibre is equal to it because the
-- first components agree (A is a proposition) and f a ≡ y is a proposition.
propBiimpl→Equiv Aprop Bprop f g .snd .equiv-proof y =
  (g y , Bprop _ _)
  , λ x → Σ≡Prop (λ a → isProp→isSet Bprop _ _) (Aprop (g y) (fst x))

ua : {A B : Type ℓ} → A ≃ B → A ≡ B
ua {A = A} {B = B} e = λ i →
  primGlue B {φ = ~ i ∨ i}
    (λ { (i = i0) → A ; (i = i1) → B })
    (λ { (i = i0) → e ; (i = i1) → idEquiv B })

-- Transporting along ua e applies the equivalence.
uaβ : {A B : Type ℓ} (e : A ≃ B) (a : A) → transport (ua e) a ≡ equivFun e a
uaβ e a = transportRefl (equivFun e a)

-- Being an equivalence is a property of a function, not extra structure.
isPropIsEquiv : {A : Type ℓ} {B : Type ℓ'} (f : A → B) → isProp (isEquiv f)
isPropIsEquiv f p q i .equiv-proof y = isPropisContr (p .equiv-proof y) (q .equiv-proof y) i

-- Propositional extensionality: logically equivalent propositions are equal.
propExt : {P Q : Type ℓ} → isProp P → isProp Q → (P → Q) → (Q → P) → P ≡ Q
propExt Pprop Qprop f g = ua (propBiimpl→Equiv Pprop Qprop f g)

-- A path of types gives an equivalence, by transport. Along refl, transport is
-- only equal to id (transportRefl), so the base case transports isEquiv id.
pathToEquiv : {A B : Type ℓ} → A ≡ B → A ≃ B
pathToEquiv {A = A} p =
  transport p
  , J (λ C q → isEquiv (transport q))
      (subst isEquiv (sym (funExt transportRefl)) (snd (idEquiv A)))
      p
