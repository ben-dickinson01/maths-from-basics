{-# OPTIONS --cubical --safe #-}

-- Groups: a set with an associative operation, a two-sided unit and inverses.
module Algebra.Group where

open import Prelude
open import Foundations.Interval
open import Foundations.Props

record Group : Type (lsuc ℓ) where
  field
    Carrier : Type ℓ
    CarrierIsSet : isSet Carrier
    _·_ : Carrier → Carrier → Carrier
    ε : Carrier
    assoc : (x y z : Carrier) → (x · y) · z ≡ x · (y · z)
    left-unit : (x : Carrier) → (ε · x) ≡ x
    right-unit : (x : Carrier) → (x · ε) ≡ x
    inv : Carrier → Carrier
    left-inv : (x : Carrier) → (inv x) · x ≡ ε
    right-inv : (x : Carrier) → x · (inv x) ≡ ε

module GroupLemmas (G : Group {ℓ}) where
  open Group G

  left-cancel : (a b c : Carrier) → a · b ≡ a · c → b ≡ c
  left-cancel a b c p =
    sym (cong (λ x → x · b) (left-inv a) ∙ left-unit b)
    ∙ assoc (inv a) a b
    ∙ cong (λ x → inv a · x) p
    ∙ sym (assoc (inv a) a c)
    ∙ cong (λ x → x · c) (left-inv a)
    ∙ left-unit c

  -- Mirror image of left-cancel: b ≡ b · ε ≡ b · (a · inv a) ≡ (b · a) · inv a
  -- ≡ (c · a) · inv a ≡ c · (a · inv a) ≡ c · ε ≡ c.
  right-cancel : (a b c : Carrier) → b · a ≡ c · a → b ≡ c
  right-cancel a b c p =
    sym (right-unit b)
    ∙ cong (λ x → b · x) (sym (right-inv a))
    ∙ sym (assoc b a (inv a))
    ∙ cong (λ x → x · inv a) p
    ∙ assoc c a (inv a)
    ∙ cong (λ x → c · x) (right-inv a)
    ∙ right-unit c
