{-# OPTIONS --cubical --safe #-}

-- Effectiveness of set quotients: if [ a ] ≡ [ b ] then R a b, for a
-- proposition-valued equivalence relation R. This needs univalence.
module Foundations.Effective where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Foundations.Equiv
open import Foundations.Univalence
open import Foundations.SetQuotient

module _ {A : Type ℓ} {R : A → A → Type ℓ'}
         (Rprop : (a b : A) → isProp (R a b))
         (Rrefl : (a : A) → R a a)
         (Rsym : (a b : A) → R a b → R b a)
         (Rtrans : (a b c : A) → R a b → R b c → R a c) where

  -- R as a function into propositions.
  Rp : A → A → hProp ℓ'
  Rp a b = R a b , Rprop a b

  -- R a c and R b c are equal propositions when a and b are related.
  code-resp₁ : (a b c : A) → R a b → Rp a c ≡ Rp b c
  code-resp₁ a b c r = Σ≡Prop (λ _ → isPropisProp) (propExt (Rprop a c) (Rprop b c) (Rtrans b a c (Rsym a b r)) (Rtrans a b c r))

  code-resp₂ : (a b c : A) → R b c → Rp a b ≡ Rp a c
  code-resp₂ a b c r = Σ≡Prop (λ _ → isPropisProp) (propExt (Rprop a b) (Rprop a c) (λ z → Rtrans a b c z r) λ z → Rtrans a c b z (Rsym b c r))

  -- The relation, extended to a function on the quotient, valued in propositions.
  code : A / R → A / R → hProp ℓ'
  code = rec2 isSetHProp Rp code-resp₁ code-resp₂

  -- code x x holds for every x.
  code-refl : (x : A / R) → fst (code x x)
  code-refl x = elimProp {B = λ x → fst (code x x)} (λ a → snd (code a a)) (λ a → Rrefl a) x

  -- If two classes are equal, the representatives are related.
  effective : (a b : A) → [_] {R = R} a ≡ [_] {R = R} b → R a b
  effective a b p = transport (cong fst (cong (code [ a ]) p)) (Rrefl a)
