{-# OPTIONS --cubical --safe #-}

-- The h-level hierarchy (the book's is-prop, is-set, is-contr).
module Foundations.Props where

open import Prelude
open import Foundations.Interval

isProp : Type ℓ → Type ℓ
isProp A = (x y : A) → x ≡ y

isSet : Type ℓ → Type ℓ
isSet A = (x y : A) → isProp (x ≡ y)

-- Agda's own isContr and fiber (centre on the left), which is what `isEquiv` uses.
open import Agda.Builtin.Cubical.Glue using (module Helpers)
open Helpers public using (isContr; fiber)

isContr→isProp : {A : Type ℓ} → isContr A → isProp A
isContr→isProp (a , p) = λ x y → sym (p x) ∙ p y

-- every proposition is a set
isProp→isSet : {A : Type ℓ} → isProp A → isSet A
isProp→isSet h = λ x y →
  isContr→isProp
    ( h x y
    , λ p → sym (λ i j →
        hcomp (λ k → λ { (i = i0) → h x (p j) k
                       ; (i = i1) → h x (h x y j) k
                       ; (j = i0) → h x x k
                       ; (j = i1) → h x y k })
              x) )

-- A retract of a proposition is a proposition.
isPropRetract : {A : Type ℓ} {B : Type ℓ'} (f : A → B) (g : B → A)
  → ((a : A) → g (f a) ≡ a) → isProp B → isProp A
isPropRetract f g retr Bprop a a' = sym (retr a) ∙ cong g (Bprop _ _) ∙ retr a'

-- closure properties
isPropΠ : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isProp (B x)) → isProp ((x : A) → B x)
isPropΠ h f g = funExt (λ x → h x (f x) (g x))

-- Over any path in the base, two points of a family of propositions are
-- connected by a dependent path. Move b along p to b₀ : B a' (the filler c),
-- then use propositionality of B a' to reach b'.
isProp→PathP : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isProp (B x))
  → {a a' : A} (p : a ≡ a') (b : B a) (b' : B a') → PathP (λ i → B (p i)) b b'
isProp→PathP {B = B} hB {a' = a'} p b b' = λ i →
  hcomp (λ j → λ { (i = i0) → b
                 ; (i = i1) → hB a' b₀ b' j })
        (c i)
  where
    b₀ : B a'
    b₀ = transport (cong B p) b
    c : PathP (λ i → B (p i)) b b₀
    c = λ i → transp (λ j → B (p (i ∧ j))) (~ i) b

-- Prop is closed under Σ
isPropΣ : {A : Type ℓ} {B : A → Type ℓ'} → isProp A → ((x : A) → isProp (B x)) → isProp (Σ A B)
isPropΣ hA hB x y = λ i → p i , isProp→PathP hB p (snd x) (snd y) i
  where
    p = hA (fst x) (fst y)

-- Two pairs whose second components are propositions are equal as soon as
-- their first components are.
Σ≡Prop : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isProp (B x))
  → {u v : Σ A B} → fst u ≡ fst v → u ≡ v
Σ≡Prop hB {u = u} {v = v} p = λ i → p i , isProp→PathP hB p (snd u) (snd v) i

isSetΠ : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isSet (B x)) → isSet ((x : A) → B x)
isSetΠ h f g p q = λ i j x → h x (f x) (g x) (λ k → p k x) (λ k → q k x) i j

isSet→isPropPathP : {A : Type ℓ} {B : A → Type ℓ'} → ((x : A) → isSet (B x))
  → {a a' : A} (r : a ≡ a') (b : B a) (b' : B a') → isProp (PathP (λ j → B (r j)) b b')
isSet→isPropPathP {B = B} Bset {a = a} r b =
  J (λ a₁ p → (b' : B a₁) → isProp (PathP (λ j → B (p j)) b b'))
    (λ b' → Bset a b b')
    r

isSetΣ : {A : Type ℓ} {B : A → Type ℓ'} → isSet A → ((x : A) → isSet (B x)) → isSet (Σ A B)
isSetΣ Aset Bset x y p q =
  λ i j → c i j
        , isProp→PathP (λ r → isSet→isPropPathP Bset r (snd x) (snd y))
                       c (λ k → snd (p k)) (λ k → snd (q k)) i j
  where
    c = Aset (fst x) (fst y) (λ k → fst (p k)) (λ k → fst (q k))

isPropisProp : {A : Type ℓ} → (isProp (isProp A))
isPropisProp {A = A} f g = λ i x y → isProp→isSet f x y (f x y) (g x y) i

isPropisContr : {A : Type ℓ} → isProp (isContr A)
isPropisContr {A = A} c = isPropΣ hA (λ a → isPropΠ λ x p q i j → isProp→isSet hA a x p q i j) c
  where
    hA : isProp A
    hA = isContr→isProp c

isPropisSet : {A : Type ℓ} → isProp (isSet A)
isPropisSet {A = A} = isPropΠ λ a → isPropΠ λ x → isPropisProp

isContrUnit : isContr (Unit {ℓ})
isContrUnit = tt , λ {tt → refl}

isPropUnit : isProp (Unit {ℓ})
isPropUnit = isContr→isProp isContrUnit

isSetUnit : isSet (Unit {ℓ})
isSetUnit = isProp→isSet isPropUnit
