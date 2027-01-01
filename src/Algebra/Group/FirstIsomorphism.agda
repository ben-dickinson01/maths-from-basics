{-# OPTIONS --cubical --safe #-}

-- The First Isomorphism Theorem: G / ker φ is isomorphic to im φ.
module Algebra.Group.FirstIsomorphism where

open import Prelude
open import Foundations.Interval
open import Foundations.Props
open import Foundations.PropTrunc renaming (rec to recTrunc)
open import Foundations.SetQuotient
open import Foundations.Effective
open import Algebra.Group.Base
open import Algebra.Group.Properties
open import Algebra.Group.Subgroup
open import Algebra.Group.Homomorphism
open import Algebra.Group.Kernel
open import Algebra.Group.Normal
open import Algebra.Group.Image
open import Algebra.Group.Quotient
open import Algebra.Group.Isomorphism

module _ (G : Group {ℓ}) (H : Group {ℓ'}) (φ : Group.Carrier G → Group.Carrier H)
         (hom : IsGroupHom G H φ) where
  private
    module G = Group G
    module H = Group H
    module GL = GroupLemmas G
    module HL = GroupLemmas H
    Ker = ker G H φ hom
    nKer = ker-isNormal G H φ hom
    module K = IsNormal nKer
    Q = QuotientGroup G Ker nKer
  open IsGroupHom hom

  -- Related elements of G / ker φ have the same image under φ.
  induced-resp : (a b : G.Carrier) → QRel G Ker nKer a b → φ a ≡ φ b
  induced-resp a b r = sym
    ( sym (HL.solve-left (φ a) (φ b))
      ∙ cong (λ x → φ a H.· x)
             ( cong (λ x → x H.· φ b) (sym (pres-inv G H φ hom a))
               ∙ sym (pres-· _ _)
               ∙ r )
      ∙ H.right-unit _ )

  -- The induced map G / ker φ → H, sending [ a ] to φ a.
  induced : G.Carrier / QRel G Ker nKer → H.Carrier
  induced = rec H.CarrierIsSet φ induced-resp

  induced-isHom : IsGroupHom Q H induced
  induced-isHom .IsGroupHom.pres-· a b = elimProp2 {C = λ a b → induced (Group._·_ Q a b) ≡ induced a H.· induced b} (λ x y → H.CarrierIsSet (induced ((Q Group.· x) y)) (induced x H.· induced y)) (λ x y → pres-· x y) a b

  induced-injective : (x y : G.Carrier / QRel G Ker nKer) → induced x ≡ induced y → x ≡ y
  induced-injective x y =
    elimProp2 {C = λ a b → induced a ≡ induced b → a ≡ b}
      (λ a b → isPropΠ (λ _ → squash/ a b))
      (λ a b p → eq/ a b
        ( pres-· _ _
          ∙ cong (λ t → t H.· φ b) (pres-inv G H φ hom a ∙ cong H.inv p)
          ∙ H.left-inv _ ))
      x y
