-- Adapted from UnitDistance.Sqrt241.Numerics.PairTransfer (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Witness
public import UnitDistance.PairOverlapCoarseLower
public import UnitDistance.MixedTower.Geometry.StudentOverlap

@[expose] public section
set_option backward.privateInPublic true


/-! The polynomial and exponent are unchanged. The shorter tower uses
a new radial scale. The overlap is proved again at that scale. -/

noncomputable section
open MeasureTheory

namespace UnitDistance.MixedTower.Witness.Bounds

theorem s_eq_manuscript : s = _root_.UnitDistance.Witness.s := rfl


theorem bernsteinCoefficients_eq_manuscript :
    bernsteinCoefficients = _root_.UnitDistance.Witness.bernsteinCoefficients := rfl

theorem bernstein3_eq_manuscript : bernstein3 = _root_.UnitDistance.Witness.bernstein3 := rfl

theorem polynomial_eq_manuscript : polynomial = _root_.UnitDistance.Witness.polynomial := by
  funext t u
  simp only [polynomial, _root_.UnitDistance.Witness.polynomial, bernstein3_eq_manuscript,
    bernsteinCoefficients_eq_manuscript]

def pairArchScale : ℝ := Real.pi ^ 2 / a ^ 2

theorem pairArchScale_pos : 0 < pairArchScale := by
  unfold pairArchScale
  positivity [witness_basic.2.1, Real.pi_pos]

def pairOverlapNormalizedLower : ℝ := 32516084 / 10 ^ 5

end UnitDistance.MixedTower.Witness.Bounds
