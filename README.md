# maths-from-basics

Formalising mathematics from the foundations up, in Cubical Agda, using only
Agda's built-in cubical primitives (no external library). The long-term aim is
to reach some real analysis.

Check everything with `agda src/Everything.agda` (Agda 2.8.0).

## Layout
- `src/Prelude.agda` — cubical primitives (renamed: `hcomp`, `transp`, `_∧_`, `~_`), levels, `Σ`.
- `src/Foundations/Interval.agda` — path algebra: `sym`, `cong`, `funExt`, `_∙_`, `transport`, `subst`, `J`.
- `src/Foundations/Props.agda` — `isProp`, `isSet`, `isContr` and their basic closure properties.
- `src/Algebra/Monoid.agda` — the `Monoid` record.
- `src/Algebra/Group/Base.agda` — the `Group` record and `isAbelian`.
- `src/Algebra/Group/Properties.agda` — cancellation, uniqueness of inverses, solving equations.
- `src/Algebra/Group/Examples.agda` — example groups (currently the trivial group).

## Plan
The first goal is a first course in group theory; real analysis is the
longer-term goal. The HoTT-specific material (univalence, synthetic homotopy
theory) lives in other repos, so here cubical Agda is a tool for ordinary
mathematics, mostly at the level of sets and propositions.

1. **Foundations.** Closure of h-levels under `Σ` and `Π`, `isProp (isProp A)`,
   `Σ`-paths and `PathP` manipulation. Then propositional truncation and `∃`.
2. **Set quotients.** A general `SetQuotient` (constructors `[_]`, `eq/`,
   `squash/`, eliminator into sets). Cosets, ℤ and ℚ all depend on it.
3. **Numbers.** ℕ and ℤ are sets, arithmetic and order, ℤ/n.
4. **Groups** (`src/Algebra/`). `Monoid` and `Group` records with `isSet` on the
   carrier; unique identity and inverse, cancellation, axioms are propositions.
   Subgroups (as predicates), homomorphisms, kernels and images.
5. **Quotient groups.** Cosets, normal subgroups, the isomorphism theorems.
6. **Finite groups.** Finiteness and counting, Lagrange, cyclic groups.
   Group actions, orbit-stabiliser, Cayley, permutation groups; Sylow if the
   course reaches it.
7. **Rings and fields.** Reuse the algebraic hierarchy for ℤ, ℚ and ℝ.
8. **ℚ and analysis.** ℚ as a quotient, ordered-field structure, then Dedekind
   (or Cauchy) reals and completeness, and limits, continuity and the
   intermediate value theorem. Decide then whether to stay constructive.

Open decisions: subgroups as predicates or records; how to represent finite
sets (`Fin n` or a bijection with it); constructive or classical analysis.

## Conventions
Names follow the `agda/cubical` library (`cong`, `subst`, `isProp`, `fst`/`snd`).
Path composition is `_∙_` (`\.`). `isContr A` has the centre on the right: `Σ a, ∀ x, x ≡ a`.
