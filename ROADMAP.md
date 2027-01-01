# Roadmap

A rough order for formalising the pure mathematics I studied as an
undergraduate, working from my own notes for each topic. It will change as I
learn what is easy and what is not. The short version is in the
[README](README.md); this is the longer list, by topic.

Everything stays constructive: no excluded middle and no choice. Where a
classical theorem needs more, it either changes form or is left out.

## Shared infrastructure

Most topics sit on the same few layers, so the order matters more than the
choice of topic.

1. Foundations: h-levels (done), propositional truncation (in progress), set
   quotients.
2. Numbers: ℕ, ℤ and ℚ.
3. Finite sets and counting.
4. The algebraic hierarchy: groups (in progress), then rings, fields and
   modules.
5. The reals: the Cauchy reals, then ℂ.

Groups, rings and fields need 1 to 3. Linear algebra, Galois theory and most of
number theory need 4. Analysis needs 5.

## Milestones

One main theorem for each topic, chosen because it forces the right
infrastructure to exist.

- Groups: the First Isomorphism Theorem, then Lagrange, the orbit-stabiliser
  theorem, and Sylow if it goes well.
- Discrete mathematics: counting, binomial coefficients and the pigeonhole
  principle, then some basic graph theory.
- Logic: syntax and natural deduction for first-order logic, and soundness.
- Rings, fields and polynomials: ideals, quotient rings, and polynomial
  division over a field.
- Elementary number theory: Bézout, the Chinese remainder theorem, Fermat's
  little theorem, and quadratic reciprocity.
- Linear algebra: vector spaces over ℚ or `ℤ/p`, bases, rank-nullity, and
  determinants.
- Galois theory: splitting fields and the fundamental theorem.
- Real analysis and calculus: sequences, series and continuity on the Cauchy
  reals, an approximate intermediate value theorem, differentiation, and the
  fundamental theorem of calculus.
- Numerical analysis: Newton's method and the error bounds for it. Constructive
  analysis is close to this already.
- Complex analysis: holomorphic functions as power series, and Cauchy's theorem
  if it goes well. The residue theorem is a long way off.
- Persistent homology: the isometry theorem, for modules indexed by ℤ over ℚ or
  `ℤ/p`, so that everything is discrete. This needs linear algebra and a graded
  version of the classification of finitely presented abelian groups.

Later, and less certain: chain complexes and homology as algebra,
representation theory of finite groups, and algebraic number theory.

A separate long-term direction is synthetic homotopy theory, in its own
directory. It needs univalence first, which I would build from the cubical
`Glue` primitive. The first milestone would be the fundamental group of the
circle, `π₁(S¹) ≃ ℤ`. The fundamental group of other spaces, classification of
surfaces and cohomology would come after that, if at all.

## Not planned

Measure theory, probability beyond finite sample spaces, functional analysis,
Lie groups, and the applied and physics topics (dynamics, electromagnetism,
fluid mechanics).
