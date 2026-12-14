-- Adapted from UnitDistance.Sqrt241.Numerics.Compact (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Witness
public import UnitDistance.MixedTower.Geometry.GaussianProfiles

@[expose] public section
set_option backward.privateInPublic true


/-!
# Flatter compact Gaussian

The edge weight is exp(-2c‖z‖²) with c = 1/200. Its mass exponent is
2/(1+δ). The two parameters play different roles in the formula below.
-/

open MeasureTheory

namespace UnitDistance.MixedTower.Witness.Bounds

theorem JCompact_eq : JCompact =
    -compactDelta + Real.log (Real.pi / (4 * compactDelta)) -
      (1 + increment) * Real.log (Real.pi / (2 * compactDelta * p)) := by
  rw [JCompact, compactMass_eq, compactOverlap_eq,
    Real.log_mul (Real.exp_ne_zero _) (ne_of_gt (by positivity [compactDelta_pos, Real.pi_pos])),
    Real.log_exp]

/-- Closed form of the compact functional in three logarithms. -/
theorem JCompact_log_eq : JCompact =
    -compactDelta - increment * Real.log Real.pi + increment * Real.log (4 * compactDelta) -
      (1 + increment) * Real.log (1 + increment) := by
  have hd := increment_pos
  have hc := compactDelta_pos
  have h2 : Real.log (2 * compactDelta * p) =
      Real.log (4 * compactDelta) - Real.log (1 + increment) := by
    rw [show 2 * compactDelta * p = 4 * compactDelta / (1 + increment) by unfold p; ring,
      Real.log_div (by positivity) (by positivity)]
  rw [JCompact_eq, Real.log_div Real.pi_ne_zero (by positivity),
    Real.log_div Real.pi_ne_zero (by positivity [witness_basic.2.2.1]), h2]
  ring

end UnitDistance.MixedTower.Witness.Bounds
