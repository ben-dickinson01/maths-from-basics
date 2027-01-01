# maths-from-basics

[![Check](https://github.com/ben-dickinson01/maths-from-basics/actions/workflows/check.yml/badge.svg)](https://github.com/ben-dickinson01/maths-from-basics/actions/workflows/check.yml)

I'm formalising mathematics in Cubical Agda, starting from Agda's built-in
cubical primitives and nothing else (no `agda/cubical`), and working through a
first course in group theory. The longer-term aim is some real analysis.

This is a learning project. Before it I had only worked through part of Rijke's
*Introduction to Homotopy Type Theory*, so it is my first time with cubical type
theory and my first attempt at formalising a real chunk of mathematics. Some of
it re-proves things the library already has, on purpose.

I work on it in my spare time, alongside other commitments, so progress is
irregular and the roadmap is a direction, not a schedule.

To check everything, run `agda src/Everything.agda` (Agda 2.8.0). CI runs the
same command on every push to `main` and on pull requests.

## Layout

- `Prelude.agda`: the cubical primitives, levels, `Σ`, `Unit`, `id` and `_∘_`.
- `Foundations/Interval.agda`: path algebra (`sym`, `cong`, `funExt`, `_∙_`,
  `transport`, `J`).
- `Foundations/Props.agda`: `isProp`, `isSet`, `isContr`, and how they behave
  under `Σ` and `Π`.
- `Foundations/PropTrunc.agda`: propositional truncation as a higher inductive
  type, and `∃`.
- `Algebra/Monoid.agda`: the `Monoid` record.
- `Algebra/Group/`: groups and what follows from the axioms (`Base`,
  `Properties`), subgroups (`Subgroup`), homomorphisms and their kernels
  (`Homomorphism`, `Kernel`), normal subgroups (`Normal`), direct products
  (`Product`), isomorphisms (`Isomorphism`), and example groups (`Examples`).

## Where it's going

The group theory so far goes up to normal subgroups, products and isomorphisms.
Next are quotient groups and the First Isomorphism Theorem. For those I need set
quotients, and propositional truncation to define the image of a homomorphism.
After that come the natural numbers and integers (for cyclic groups and `ℤ/n`),
then finite groups (Lagrange, actions, and Sylow if it goes well), then rings
and fields, and finally ℚ and the reals. A more distant possibility is the
structure theorem for finitely presented abelian groups, which is the
constructive form of the classification of finitely generated abelian groups.

This plan roughly follows the content of courses from my undergraduate studies
at Durham University, but translated into Cubical Agda and working in
constructive mathematics. A longer list, topic by topic, is in
[ROADMAP.md](ROADMAP.md).

## Conventions

- Names follow `agda/cubical` so its source stays easy to read alongside.
- A subset of `A` is a type family `A → Type` whose values are propositions, not
  a bundled subtype.
- `_∙_` is path composition (`\.`), and `isContr A` has its centre on the right.
- The group operation `_·_` is `infixl 7`. Indentation is two spaces.
- Everything here is constructive: no excluded middle and no choice. If a
  result needs a classical principle, it does not go in this repo (or at least
  not outside a clearly separate `Classical/` part that takes the principle as
  an explicit hypothesis).
