# Critical-line theorem for Dedekind zeta functions

The 1,016 files under `lean/OAI` are the transitive OAI imports used
to instantiate the comparison theorem in
[openai/math, ExtendedRiemannHypothesis/Main.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean),
revision `0a7d702ba75db81ba09de7600adeefcd637588c1`. The original
[Lean license](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/LICENSE)
is included here. [sources.tsv](sources.tsv) gives the original Git blob
ID, the local Git blob ID and the path relative to `lean/`, with LF
line endings.

The upstream version used Lean 4.34.1. The copy here uses the project's
Lean 4.35.0-rc2 and pinned mathlib. Four files under
`OAI/NumberTheory/Transcendence` have small porting changes.

- `Arith/Place/Defs.lean` removes two obsolete local instances of
  `AddMonoid.FG`.
- `Arith/Place/Value.lean` drops an explicit unfolding of `WithZero.exp`.
- `Schanuel/TensorHeight/FiniteGeneration.lean` and
  `Schanuel/TensorHeight/Weights.lean` use `Submonoid.isMulFG_iff`
  when introducing or eliminating finite generation.

The instantiation is in `UnitDistance/MixedTower/Reduction.lean`.
The separate bridge in `UnitDistance/MixedTower/Zeta` supplies the
boundary-line argument and identifies the completed function used by
the explicit formula. Rebuild and inspect the theorem from the repo root.

~~~powershell
./lakew.ps1 build +UnitDistance.MixedTower.Reduction +UnitDistance.Research.Audit
./lakew.ps1 env lean verification/MixedArithmeticAudit.lean
~~~
