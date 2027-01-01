# maths-from-basics

[![Check](https://github.com/ben-dickinson01/maths-from-basics/actions/workflows/check.yml/badge.svg)](https://github.com/ben-dickinson01/maths-from-basics/actions/workflows/check.yml)

Formalising mathematics from the foundations up, in Cubical Agda, using only
Agda's built-in cubical primitives (no external library). The long-term aim is
to reach some real analysis.

This is a learning project: my first formalisation in Cubical Agda, following a
first course in group theory.

Check everything with `agda src/Everything.agda` (Agda 2.8.0). The same command
runs in CI (`.github/workflows/check.yml`) on every push to `main` and on pull
requests.

## Layout
- `src/Prelude.agda` — cubical primitives (renamed: `hcomp`, `transp`, `_∧_`, `~_`), levels, `Σ`, `Unit`, `id` and `_∘_`.
- `src/Foundations/Interval.agda` — path algebra: `sym`, `cong`, `funExt`, `_∙_`, `transport`, `subst`, `J`.
- `src/Foundations/Props.agda` — `isProp`, `isSet`, `isContr`, closure under `Σ` and `Π`, `Σ≡Prop`, and `isProp (isProp A)` and friends.
- `src/Foundations/PropTrunc.agda` — propositional truncation as a higher inductive type, and `∃`.
- `src/Algebra/Monoid.agda` — the `Monoid` record.
- `src/Algebra/Group/Base.agda` — the `Group` record and `isAbelian`.
- `src/Algebra/Group/Properties.agda` — cancellation, uniqueness of inverses, solving equations.
- `src/Algebra/Group/Examples.agda` — example groups (currently the trivial group).
- `src/Algebra/Group/Subgroup.agda` — `IsSubgroup` (a predicate with closure properties) and a subgroup as a group.
- `src/Algebra/Group/Homomorphism.agda` — group homomorphisms, bundled and unbundled, identity, composition, equality of homomorphisms.
- `src/Algebra/Group/Kernel.agda` — the kernel is a subgroup; injective iff trivial kernel.
- `src/Algebra/Group/Normal.agda` — normal subgroups; the kernel is normal.
- `src/Algebra/Group/Product.agda` — direct products, with projections, pairing and the universal property.
- `src/Algebra/Group/Isomorphism.agda` — group isomorphisms; being abelian is preserved.

## Plan
The first goal is a first course in group theory; real analysis is the
longer-term goal. The HoTT-specific material (univalence, synthetic homotopy
theory) lives in other repos, so here cubical Agda is a tool for ordinary
mathematics, mostly at the level of sets and propositions.

1. **Foundations.** Done: closure of h-levels under `Σ` and `Π`,
   `isProp (isProp A)`, `Σ`-paths and `PathP` manipulation. In progress:
   propositional truncation and `∃`.
2. **Set quotients.** A general `SetQuotient` (constructors `[_]`, `eq/`,
   `squash/`, eliminator into sets). Cosets, ℤ and ℚ all depend on it.
3. **Numbers.** ℕ and ℤ are sets, arithmetic and order, ℤ/n.
4. **Groups** (`src/Algebra/`). Done: `Monoid` and `Group` records with `isSet`
   on the carrier; cancellation and inverse lemmas; subgroups (as predicates),
   homomorphisms, kernels, normal subgroups, direct products, isomorphisms.
   Still to do: images (needs truncation) and the examples that need numbers.
5. **Quotient groups.** Cosets, the quotient by a normal subgroup, the First
   Isomorphism Theorem. Needs step 2, and step 1 for the image.
6. **Finite groups.** Finiteness and counting, Lagrange, cyclic groups.
   Group actions, orbit-stabiliser, Cayley, permutation groups; Sylow if the
   course reaches it.
7. **Rings and fields.** Reuse the algebraic hierarchy for ℤ, ℚ and ℝ.
8. **ℚ and analysis.** ℚ as a quotient, ordered-field structure, then Dedekind
   (or Cauchy) reals and completeness, and limits, continuity and the
   intermediate value theorem. Decide then whether to stay constructive.

Open decisions: how to represent finite sets (`Fin n` or a bijection with it);
constructive or classical analysis.

## Conventions
Names follow the `agda/cubical` library (`cong`, `subst`, `isProp`, `fst`/`snd`).
Path composition is `_∙_` (`\.`). `isContr A` has the centre on the right: `Σ a, ∀ x, x ≡ a`.
The group operation `_·_` is `infixl 7`. Predicates (subsets) are type families
`A → Type`, with `isProp` on membership, not bundled subtypes. Indentation is two spaces.
