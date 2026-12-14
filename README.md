# A planar unit-distance exponent of 1.04482417

How many pairs of points in a plane can lie exactly one unit apart? Write
$u(n)$ for the largest possible number among sets of $n$ distinct points.
The theorem `PlanarUnitDistance84.sequence` gives sets $U_j$ with
$n_j=|U_j|$ tending to infinity such that

$$
\frac{\#\{\{x,y\}\subset U_j : \|x-y\|=1\}}{n_j^{104482417/100000000}}\longrightarrow\infty.
$$

In particular, $u(n_j)$ eventually exceeds $n_j^{1.04482417}$. Taking
logarithms and the limsup gives a lower bound of **1.04482417** for the
[Erdős unit distance exponent](https://teorth.github.io/optimizationproblems/constants/84a.html).
No conclusion about every sufficiently large size follows here.

## What the files prove

[Challenge.lean](Challenge.lean) gives the statement using Mathlib alone.
The placeholder in that file marks the goal for Comparator.
[Solution.lean](Solution.lean) supplies its proof from the second conjunct of
[MixedTower.improves](UnitDistance/MixedTower/Main.lean). The first conjunct
compares the exponent to the one in Chen and Wang's Corollary 1.5. The
comparison is extra information and is omitted from the registered goal.

The complex numbers carry their ordinary Euclidean metric. A finite set
has no repeated points. A distance-one pair consists of distinct points
and occurs in both orders in the product, which explains the division by two.
The exponent is an exact rational coerced to a real. Both limits use the
same sequence. There is no numerical or number-theoretic hypothesis.
The only permitted axioms are propext, Classical.choice and Quot.sound.

## Construction and sources

The proof extends [Naslund's tower construction](https://hexagonmath.org/2610.00016v2)
and uses geometric estimates from [Chen and Wang](https://hexagonmath.org/2611.00452v1).
It builds on [Naslund's Lean development](https://github.com/enaslund/unit-distance-bound-0.0427),
including its number theory and planar counting infrastructure. The
[previous registered statement](https://palomar-registry.org/entry?id=PALOMAR-2026-10-01-000018&version=2)
at 1.04315 assumed an explicit zeta inequality.

Here an octic base field has two dyadic places with quaternionic local
groups and two with abelian local groups. The proof selects intermediate
fields so that some places ramify less while sufficient real and complex
embeddings remain available. The resulting discriminant saving improves
the exponent. The [sequence construction](UnitDistance/MixedTower/Selective/Sequence.lean)
and [infinite quotient](UnitDistance/MixedTower/Selective/Groups/Infinite.lean)
supply the arithmetic inputs. Finite sieve tables carry proofs checked
by the Lean kernel. The [analytic reduction](UnitDistance/MixedTower/Reduction.lean)
uses a port of the [OpenAI critical-line proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
to control the zeta contribution, then transfers the estimates to planar sets.
The external parameter searches and table generators are unnecessary for checking
the theorem.

## Checking the statement

Use the pinned Lean toolchain and Mathlib revision. From the project root run

```sh
lake exe cache get
lake build Challenge Solution
lake env leanchecker -v Solution
```

For a full kernel replay of the import graph, use
`lake env leanchecker --fresh -v Solution`. The separate Palomar workflow
uses [comparator.json](comparator.json) to compare the two declarations.
A local build does not establish registration.

## Authorship

This proof is a human–AI collaboration between spiderduckpig and OpenAI Codex.
spiderduckpig reviewed the proof.

[Project metadata](formalization.yaml) · [Credits](NOTICE) · [Third-party licences](third-party) · [Apache-2.0](LICENSE)
