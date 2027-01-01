{-# OPTIONS --cubical --safe #-}

-- Equivalences. The Glue primitive only accepts Agda's own `_≃_` and `isEquiv`
-- (BUILTIN EQUIV), so these are imported, not defined here.
module Foundations.Equiv where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Agda.Builtin.Cubical.Glue public
  using (isEquiv; equiv-proof; _≃_; equivFun)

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
