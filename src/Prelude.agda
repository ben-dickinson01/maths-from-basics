{-# OPTIONS --cubical --safe #-}

-- Only Agda's built-in cubical primitives are used: no external library.
-- Everything else in the warm-up is built on top of these.
module Prelude where

open import Agda.Primitive public
  using (Level; lzero; lsuc; _⊔_) renaming (Set to Type; Setω to Typeω)
open import Agda.Primitive.Cubical public
  renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_
           ; primHComp to hcomp; primTransp to transp; primComp to comp)
open import Agda.Builtin.Cubical.Path public
open import Agda.Builtin.Cubical.Sub public
  renaming (primSubOut to outS)

variable
  ℓ ℓ' ℓ'' : Level

record Σ (A : Type ℓ) (B : A → Type ℓ') : Type (ℓ ⊔ ℓ') where
  constructor _,_
  field
    fst : A
    snd : B fst

open Σ public

data Unit {ℓ : Level} : Type ℓ where
  tt : Unit {ℓ}

-- The identity function and function composition.
id : {A : Type ℓ} → A → A
id x = x

infixr 9 _∘_
_∘_ : {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''} → (B → C) → (A → B) → A → C
(g ∘ f) x = g (f x)
