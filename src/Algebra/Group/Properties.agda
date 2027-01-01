{-# OPTIONS --cubical --safe #-}

-- Basic consequences of the group axioms: cancellation, uniqueness of
-- inverses, and solving equations.
module Algebra.Group.Properties where

open import Prelude
open import Foundations.Interval
open import Algebra.Group.Base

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

  -- a · b ≡ ε ≡ a · inv a, so cancel a on the left.
  right-inv-unique : (a b : Carrier) → a · b ≡ ε → b ≡ inv a
  right-inv-unique a b p = left-cancel a b (inv a) (p ∙ sym (right-inv a))

  -- b · a ≡ ε ≡ inv a · a, so cancel a on the right.
  left-inv-unique : (a b : Carrier) → b · a ≡ ε → b ≡ inv a
  left-inv-unique a b p = right-cancel a b (inv a) (p ∙ sym (left-inv a))

  inv-inv : (a : Carrier) → inv (inv a) ≡ a
  inv-inv a =
    sym (right-unit _)
    ∙ cong (λ x → inv (inv a) · x) (sym (left-inv a))
    ∙ sym (assoc (inv (inv a)) (inv a) a)
    ∙ cong (λ x → x · a) (left-inv (inv a))
    ∙ left-unit a

  inv-comp : (a b : Carrier) → inv (a · b) ≡ inv b · inv a
  inv-comp a b = sym (right-inv-unique (a · b) (inv b · inv a) q)
    where
      -- (a · b) · (inv b · inv a) ≡ a · ((b · inv b) · inv a) ≡ a · inv a ≡ ε
      q : (a · b) · (inv b · inv a) ≡ ε
      q = assoc a b (inv b · inv a)
          ∙ cong (λ x → a · x) (sym (assoc b (inv b) (inv a)))
          ∙ cong (λ x → a · (x · inv a)) (right-inv b)
          ∙ cong (λ x → a · x) (left-unit (inv a))
          ∙ right-inv a

  inv-unit : inv ε ≡ ε
  inv-unit = sym (right-unit _) ∙ left-inv ε

  -- The equation a · x ≡ b has the solution x = inv a · b ...
  solve-left : (a b : Carrier) → a · (inv a · b) ≡ b
  solve-left a b =
    sym (assoc a (inv a) b)
    ∙ cong (λ x → x · b) (right-inv a)
    ∙ left-unit b

  -- ... and it is the only one: a · x ≡ b ≡ a · (inv a · b), so cancel a.
  solve-left-unique : (a b x : Carrier) → a · x ≡ b → x ≡ inv a · b
  solve-left-unique a b x p = left-cancel a x (inv a · b) (p ∙ sym (solve-left a b))

  -- Mirror image: x · a ≡ b has the unique solution x = b · inv a.
  solve-right : (a b : Carrier) → (b · inv a) · a ≡ b
  solve-right a b =
    assoc b (inv a) a
    ∙ cong (λ x → b · x) (left-inv a)
    ∙ right-unit b

  solve-right-unique : (a b x : Carrier) → x · a ≡ b → x ≡ b · inv a
  solve-right-unique a b x p = right-cancel a x (b · inv a) (p ∙ sym (solve-right a b))
