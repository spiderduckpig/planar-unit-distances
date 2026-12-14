module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import UnitDistance.MixedTower.Main

@[expose] public section

/-!
# A planar unit-distance exponent of 1.04482417

There is a sequence of finite sets in the Euclidean plane whose sizes tend to
infinity and for which the number of unordered unit-distance pairs, divided
by the size raised to 1.04482417, tends to infinity. We identify the plane
with the complex numbers. Each pair occurs twice in the filtered product and
a point has distance zero from itself, so dividing by two counts each pair once.

This implies a lower bound of 1.04482417 for the limsup of log u(n) / log n,
where u(n) is the maximum count over sets of n points. It gives no guarantee
at intervening sizes. There are no additional mathematical hypotheses.
-/

open Filter
open scoped Classical

theorem PlanarUnitDistance84.sequence :
    ∃ U : ℕ → Finset ℂ,
      Tendsto (fun j => (U j).card) atTop atTop ∧
      Tendsto (fun j =>
        ((((U j ×ˢ U j).filter (fun e => dist e.1 e.2 = 1)).card : ℝ) / 2) /
          ((U j).card : ℝ) ^ ((104482417 / 100000000 : ℚ) : ℝ)) atTop atTop :=
  UnitDistance.MixedTower.improves.2
