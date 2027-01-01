{-# OPTIONS --cubical --safe #-}

-- Group isomorphisms: homomorphisms with a two-sided inverse homomorphism.
module Algebra.Group.Isomorphism where

open import Prelude
open import Foundations.Interval
open import Algebra.Group.Base
open import Algebra.Group.Homomorphism

record GroupIso (G : Group {ℓ}) (H : Group {ℓ'}) : Type (ℓ ⊔ ℓ') where
  field
    to : GroupHom G H
    from : GroupHom H G
    from-to : compHom from to ≡ idHom G
    to-from : compHom to from ≡ idHom H

idIso : (G : Group {ℓ}) → GroupIso G G
idIso G .GroupIso.to = idHom G
idIso G .GroupIso.from = idHom G
idIso G .GroupIso.from-to = GroupHom≡ refl
idIso G .GroupIso.to-from = GroupHom≡ refl

compIso : {G : Group {ℓ}} {H : Group {ℓ'}} {K : Group {ℓ''}}
  → GroupIso H K → GroupIso G H → GroupIso G K
compIso {G = G} {H = H} {K = K} ψ φ .GroupIso.to = compHom (ψ .GroupIso.to) (φ .GroupIso.to)
compIso {G = G} {H = H} {K = K} ψ φ .GroupIso.from = compHom (φ .GroupIso.from) (ψ .GroupIso.from)
compIso ψ φ .GroupIso.from-to = GroupHom≡ (funExt λ x →
  cong (GroupHom.fun (φ .GroupIso.from))
       (λ j → GroupHom.fun (ψ .GroupIso.from-to j) (GroupHom.fun (φ .GroupIso.to) x))
  ∙ (λ j → GroupHom.fun (φ .GroupIso.from-to j) x))
compIso ψ φ .GroupIso.to-from = GroupHom≡ (funExt λ y →
  cong (GroupHom.fun (ψ .GroupIso.to))
       (λ j → GroupHom.fun (φ .GroupIso.to-from j) (GroupHom.fun (ψ .GroupIso.from) y))
  ∙ (λ j → GroupHom.fun (ψ .GroupIso.to-from j) y))

symIso : {G : Group {ℓ}} {H : Group {ℓ'}} → GroupIso G H → GroupIso H G
symIso φ .GroupIso.to = φ .GroupIso.from
symIso φ .GroupIso.from = φ .GroupIso.to
symIso φ .GroupIso.from-to = φ .GroupIso.to-from
symIso φ .GroupIso.to-from = φ .GroupIso.from-to

-- Being abelian is invariant under isomorphism.
isAbelian-iso : {G : Group {ℓ}} {H : Group {ℓ'}} → GroupIso G H → isAbelian G → isAbelian H
isAbelian-iso {G = G} {H = H} φ ab g h =
  insert-to-from ∙ fold-to ∙ commute-in-G ∙ unfold-to ∙ remove-to-from
  where
    module G = Group G
    module H = Group H
    t = GroupHom.fun (φ .GroupIso.to)
    f = GroupHom.fun (φ .GroupIso.from)
    tf : (z : H.Carrier) → t (f z) ≡ z
    tf z = λ i → GroupHom.fun (φ .GroupIso.to-from i) z
    ft : (z : G.Carrier) → f (t z) ≡ z
    ft z = λ i → GroupHom.fun (φ .GroupIso.from-to i) z

    -- g · h ≡ t (f g) · t (f h) ≡ t (f g · f h) ≡ t (f h · f g) ≡ t (f h) · t (f g) ≡ h · g
    insert-to-from : g H.· h ≡ t (f g) H.· t (f h)
    insert-to-from = cong (λ x → x H.· h) (sym (tf g)) ∙ cong (λ x → t (f g) H.· x) (sym (tf h))

    fold-to : t (f g) H.· t (f h) ≡ t (f g G.· f h)
    fold-to = sym (IsGroupHom.pres-· ((GroupHom.isHom (φ .GroupIso.to))) (f g) (f h))

    commute-in-G : t (f g G.· f h) ≡ t (f h G.· f g)
    commute-in-G = cong t (ab (f g) (f h))

    unfold-to : t (f h G.· f g) ≡ t (f h) H.· t (f g)
    unfold-to = IsGroupHom.pres-· ((GroupHom.isHom (φ .GroupIso.to))) (f h) (f g)

    remove-to-from : t (f h) H.· t (f g) ≡ h H.· g
    remove-to-from =
      sym (cong (λ x → x H.· g) (sym (tf h)) ∙ cong (λ x → t (f h) H.· x) (sym (tf g)))
