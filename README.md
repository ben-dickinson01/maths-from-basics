# maths-from-basics

Formalising mathematics from the foundations up, in Cubical Agda, using only
Agda's built-in cubical primitives (no external library). The long-term aim is
to reach some real analysis.

Check everything with `agda src/Everything.agda` (Agda 2.8.0).

## Layout
- `src/Prelude.agda` — cubical primitives (renamed: `hcomp`, `transp`, `_∧_`, `~_`), levels, `Σ`.
- `src/Foundations/Interval.agda` — path algebra: `sym`, `cong`, `funExt`, `_∙_`, `transport`, `subst`, `J`.
- `src/Foundations/Props.agda` — `isProp`, `isSet`, `isContr` and their basic closure properties.

## Plan
1. Foundations: closure of h-levels under Σ, propositional truncation, `∃`.
2. Numbers: ℕ and ℤ are sets, order and arithmetic.
3. ℚ, via reduced fractions or a set quotient.
4. Dedekind (or Cauchy) reals, then completeness.

## Conventions
Names follow the `agda/cubical` library (`cong`, `subst`, `isProp`, `fst`/`snd`).
Path composition is `_∙_` (`\.`). `isContr A` has the centre on the right: `Σ a, ∀ x, x ≡ a`.
