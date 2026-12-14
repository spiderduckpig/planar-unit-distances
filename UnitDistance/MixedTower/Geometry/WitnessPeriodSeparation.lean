-- Adapted from UnitDistance.Sqrt241.Geometry.WitnessPeriodSeparation (see lean/NOTICE).
module

public import UnitDistance.WitnessPeriodSeparation
public import UnitDistance.NumericalReduction
public import Mathlib.Analysis.Complex.ExponentialBounds
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.WitnessPeriodSeparation` for the witness `UnitDistance.MixedTower.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.MixedTower`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! The actual finite witness period satisfies the uniform Fourier separation
criterion. Only crude proved logarithm bounds are needed for its large margin. -/

noncomputable section
open scoped BigOperators
namespace UnitDistance.MixedTower.Witness

/-- Normalized logarithmic volume of the actual published finite periods. -/
def periodLogDensity : ℝ :=
  ∑ v : Fin 4, (periodPower v : ℝ)*Real.log (primes v)/(effectiveIndex v : ℝ)

/-- Lower bound for a logarithm ratio from an integer power comparison. -/
private theorem log_mul_le_of_pow_le {x y : ℝ} (hx : 0 < x) (a b : ℕ) (h : x^a ≤ y^b) :
    (a : ℝ)*Real.log x ≤ (b : ℝ)*Real.log y := by
  rw [← Real.log_pow, ← Real.log_pow]
  exact Real.log_le_log (by positivity) h


/-- The periods 4, 6, 2 and 3 give a lower bound in units of log 2. -/
theorem periodLogDensity_lower : (805/100 : ℝ)*Real.log 2 ≤ periodLogDensity := by
  have h3 := log_mul_le_of_pow_le (x := 2) (y := 3) (by norm_num) 19 12 (by norm_num)
  have h5 := log_mul_le_of_pow_le (x := 2) (y := 5) (by norm_num) 23 10 (by norm_num)
  have h7 := log_mul_le_of_pow_le (x := 2) (y := 7) (by norm_num) 14 5 (by norm_num)
  push_cast at h3 h5 h7
  norm_num [periodLogDensity, Fin.sum_univ_succ, periodPower, primes, effectiveIndex]
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

theorem logRD_le : logRD ≤ (661/100 : ℝ)*Real.log 2 := by
  have h := log_mul_le_of_pow_le (x := 2916000000) (y := 2) (by norm_num) 2 63 (by norm_num)
  have h' := log_mul_le_of_pow_le (x := 15) (y := 2) (by norm_num) 1 4 (by norm_num)
  push_cast at h h'
  unfold logRD ambientLog
  linarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]

private theorem log2_upper : Real.log 2 ≤ 347/500 := by
  have h2 := log_two_precise.2
  norm_num only [div_one] at h2
  linarith

theorem logRD_le_seven : logRD ≤ 7 := by
  linarith [logRD_le, log2_upper]

/-- The shorter octic periods require the stronger Fourier rate 20. -/
theorem period_fourier_separation :
    Real.log 2+2*Real.log 5+2 ≤ 20*(2*Real.exp (periodLogDensity/2-logRD)) := by
  have h5 := log_mul_le_of_pow_le (x := 5) (y := 2) (by norm_num) 3 7 (by norm_num)
  push_cast at h5
  have harg : -9/5 ≤ periodLogDensity/2-logRD := by
    linarith [periodLogDensity_lower, logRD_le, log2_upper]
  have hbase : (2:ℝ)/15 ≤ Real.exp (-2) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _),
      show (2:ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hstep : (4:ℝ)/25 ≤ Real.exp (-9/5) := by
    rw [show (-9:ℝ)/5 = -2 + 1/5 by norm_num, Real.exp_add]
    nlinarith [Real.add_one_le_exp (1/5), Real.exp_pos (-2)]
  linarith [log2_upper, hstep.trans (Real.exp_le_exp.mpr harg)]

end UnitDistance.MixedTower.Witness
