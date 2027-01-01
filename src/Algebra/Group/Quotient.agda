{-# OPTIONS --cubical --safe #-}

-- The quotient of a group by a normal subgroup.
module Algebra.Group.Quotient where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Foundations.SetQuotient
open import Foundations.Effective
open import Algebra.Group.Base
open import Algebra.Group.Properties
open import Algebra.Group.Subgroup
open import Algebra.Group.Normal
open import Algebra.Group.Homomorphism

module _ (G : Group {ℓ}) (N : Group.Carrier G → Type ℓ') (nN : IsNormal G N) where
  private
    module G = Group G
    module GL = GroupLemmas G
    module N = IsNormal nN

  -- a ~ b when a⁻¹ b lies in N: the two elements are in the same coset.
  QRel : G.Carrier → G.Carrier → Type ℓ'
  QRel a b = N (G.inv a G.· b)

  -- The operations respect QRel, so they descend to the quotient.
  resp-·₁ : (a b c : G.Carrier) → QRel a b → [ a G.· c ] ≡ [_] {R = QRel} (b G.· c)
  resp-·₁ a b c r = eq/ _ _ (subst N eqn known)
    where
      -- The conjugate of inv a · b by inv c, which is in N by normality ...
      known : N (G.inv c G.· (G.inv a G.· b) G.· G.inv (G.inv c))
      known = N.conj-closure (G.inv c) (G.inv a G.· b) r

      -- ... equals inv (a · c) · (b · c).
      eqn : G.inv c G.· (G.inv a G.· b) G.· G.inv (G.inv c) ≡ G.inv (a G.· c) G.· (b G.· c)
      eqn =
        cong (λ x → G.inv c G.· (G.inv a G.· b) G.· x) (GL.inv-inv c)
        ∙ cong (λ x → x G.· c) (sym (G.assoc _ _ _))
        ∙ cong (λ x → x G.· b G.· c) (sym (GL.inv-comp _ _))
        ∙ G.assoc _ _ _

  resp-·₂ : (a b c : G.Carrier) → QRel b c → [ a G.· b ] ≡ [_] {R = QRel} (a G.· c)
  resp-·₂ a b c r = eq/ _ _ (subst N (sym eqn) r)
    where
      -- No conjugation here: inv (a · b) · (a · c) is just inv b · c.
      eqn : G.inv (a G.· b) G.· (a G.· c) ≡ G.inv b G.· c
      eqn =
        cong (λ x → x G.· (a G.· c)) (GL.inv-comp a b)
        ∙ G.assoc _ _ _
        ∙ cong (λ x → G.inv b G.· x)
               (sym (G.assoc _ _ _) ∙ cong (λ x → x G.· c) (G.left-inv a) ∙ G.left-unit c)

  resp-inv : (a b : G.Carrier) → QRel a b → [ G.inv a ] ≡ [_] {R = QRel} (G.inv b)
  resp-inv a b r = eq/ _ _ (subst N eqn known)
    where
      -- The conjugate by b of (inv a · b)⁻¹, which is in N by normality ...
      known : N (b G.· G.inv (G.inv a G.· b) G.· G.inv b)
      known = N.conj-closure b (G.inv (G.inv a G.· b)) (N.inv-closure _ r)

      -- ... equals inv (inv a) · inv b.
      eqn : b G.· G.inv (G.inv a G.· b) G.· G.inv b ≡ G.inv (G.inv a) G.· G.inv b
      eqn =
        cong (λ x → b G.· x G.· G.inv b) (GL.inv-comp _ _)
        ∙ cong (λ x → x G.· G.inv b)
               (sym (G.assoc _ _ _)
                ∙ cong (λ x → x G.· G.inv (G.inv a)) (G.right-inv b)
                ∙ G.left-unit _)

  QuotientGroup : Group {ℓ ⊔ ℓ'}
  QuotientGroup .Group.Carrier = G.Carrier / QRel
  QuotientGroup .Group.CarrierIsSet = squash/
  QuotientGroup .Group._·_ = rec2 squash/ (λ a b → [ a G.· b ]) resp-·₁ resp-·₂
  QuotientGroup .Group.ε = [ G.ε ]
  QuotientGroup .Group.inv = rec squash/ (λ a → [ G.inv a ]) resp-inv
  QuotientGroup .Group.assoc =
    elimProp3 (λ x y z → squash/ _ _) (λ a b c → cong [_] (G.assoc _ _ _))
  QuotientGroup .Group.left-unit =
    elimProp (λ x → squash/ _ _) (λ a → cong [_] (G.left-unit a))
  QuotientGroup .Group.right-unit =
    elimProp (λ x → squash/ _ _) (λ a → cong [_] (G.right-unit a))
  QuotientGroup .Group.left-inv =
    elimProp (λ x → squash/ _ _) (λ a → cong [_] (G.left-inv a))
  QuotientGroup .Group.right-inv =
    elimProp (λ x → squash/ _ _) (λ a → cong [_] (G.right-inv a))

  -- The quotient map sends each element to its class.
  quotientHom : GroupHom G QuotientGroup
  quotientHom .GroupHom.fun = [_]
  quotientHom .GroupHom.isHom .IsGroupHom.pres-· a b = refl

  -- Elements of N are sent to the unit. The converse needs effectiveness of
  -- the quotient, which needs propositional extensionality.
  N⊆ker : (a : G.Carrier) → N a → [ a ] ≡ [_] {R = QRel} G.ε
  N⊆ker a n = eq/ _ _ (subst N (sym (G.right-unit _)) (N.inv-closure a n))

  -- QRel is a proposition-valued equivalence relation, so the quotient is effective.
  QRel-prop : (a b : G.Carrier) → isProp (QRel a b)
  QRel-prop a b = N.isPropH _

  QRel-refl : (a : G.Carrier) → QRel a a
  QRel-refl a = subst N (sym (G.left-inv a)) N.ε-closure

  QRel-sym : (a b : G.Carrier) → QRel a b → QRel b a
  QRel-sym a b r = subst N eqn (N.inv-closure _ r)
    where
      -- inv b · a is the inverse of inv a · b.
      eqn : G.inv (G.inv a G.· b) ≡ G.inv b G.· a
      eqn = GL.inv-comp _ _ ∙ cong (λ x → G.inv b G.· x) (GL.inv-inv a)

  QRel-trans : (a b c : G.Carrier) → QRel a b → QRel b c → QRel a c
  QRel-trans a b c r s = subst N eqn (N.·-closure (G.inv a G.· b) (G.inv b G.· c) r s)
    where
      -- (inv a · b) · (inv b · c) collapses to inv a · c.
      eqn : (G.inv a G.· b) G.· (G.inv b G.· c) ≡ G.inv a G.· c
      eqn =
        G.assoc _ _ _
        ∙ cong (λ x → G.inv a G.· x)
               (sym (G.assoc _ _ _)
                ∙ cong (λ x → x G.· c) (G.right-inv b)
                ∙ G.left-unit c)

  quotient-effective : (a b : G.Carrier) → [_] {R = QRel} a ≡ [_] {R = QRel} b → QRel a b
  quotient-effective = effective QRel-prop QRel-refl QRel-sym QRel-trans
