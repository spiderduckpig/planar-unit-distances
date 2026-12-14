module

public import UnitDistance.MixedTower.Selective.Sequence
public import UnitDistance.MixedTower.Selective.Groups.Infinite
public import UnitDistance.MixedTower.Reduction

@[expose] public section
set_option backward.privateInPublic true

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-!
# A planar unit-distance sequence at exponent 1.04482417

The pairs are unordered. The ratio of their count to the indicated
power tends to infinity along a single sequence of finite subsets
of the complex plane with cardinality tending to infinity.
-/

namespace UnitDistance.MixedTower

theorem improves : Research.ImprovesChenWang (104482417 / 100000000) := by
  obtain ⟨s⟩ := Selective.sequence_of_infinite Selective.infinite
  exact improves_of_arithmetic s.K s.φ s.c s.growth s.layer

end UnitDistance.MixedTower
