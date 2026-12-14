module

public import UnitDistance.MixedTower.Numerics.PairMassNormalization
public import UnitDistance.MixedTower.Geometry.StudentMoments
public import UnitDistance.PairOverlapCoarseLower
public import UnitDistance.Sqrt241.Numerics.RatLog

@[expose] public section
set_option autoImplicit false

/-!
# Rescaling the coupled Bernstein profile

The power coefficients and the common gamma constant only depend on the
polynomial and the parameter s. The subsequent modules re-evaluate the
integrals that depend on the radial scale a. See lean/NOTICE.
-/

namespace UnitDistance.MixedTower.Witness

export UnitDistance.MixedTower.Witness.Bounds (studentCoordinate pairArchScale pairArchScale_pos
  pairOverlapNormalizedLower)
export UnitDistance.Witness (pairOverlapPowerCoefficient pairOverlapSQ
  pairOverlapEtaQ pairOverlapShiftSum pairOverlapK0 pairOverlapR0 pairOverlapB0 pairOverlapV0
  pairOverlapB0_exact pairOverlapV0_exact pairOverlapB0_pos pairOverlapStudentConstant
  pairOverlapStudentConstant_lower)

theorem polynomial_eq_pairOverlapPowerBasis (t u : ℝ) :
    polynomial t u =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (pairOverlapPowerCoefficient i j : ℝ) * t ^ (i : ℕ) * u ^ (j : ℕ) := by
  rw [Bounds.polynomial_eq_manuscript]
  exact UnitDistance.Witness.polynomial_eq_pairOverlapPowerBasis t u

end UnitDistance.MixedTower.Witness
