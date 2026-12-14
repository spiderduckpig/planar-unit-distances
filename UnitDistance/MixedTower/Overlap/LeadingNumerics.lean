-- Adapted from UnitDistance.PairOverlapLeadingNumerics (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Overlap.LeadingCollection


@[expose] public section
set_option backward.privateInPublic true


/-! A rational lower bound for the averaged leading overlap term. -/
noncomputable section
namespace UnitDistance.MixedTower.Witness

theorem log_inverse_a_lower :
    (1046310334047155 : ℝ) / 10^14 ≤ Real.log (1/a) := by
  have h := UnitDistance.Sqrt241.Numerics.log_ge_of_le_logLo
    (y := 35000) (lo := 1046310334047155 / 10^14) (by norm_num) (by decide +kernel)
  norm_num [a] at h ⊢
  exact h

theorem pairOverlapLeadingNumerical_lower :
    (325160845 : ℝ) / 10^6 ≤
      (pairOverlapB0 : ℝ) * (Real.log (1/a) + pairOverlapStudentConstant) +
        (pairOverlapV0 : ℝ) := by
  have hsum := add_le_add log_inverse_a_lower pairOverlapStudentConstant_lower
  have hb : 0 ≤ (pairOverlapB0 : ℝ) := by exact_mod_cast pairOverlapB0_pos.le
  have hm := mul_le_mul_of_nonneg_left hsum hb
  have hh := add_le_add_right hm (pairOverlapV0 : ℝ)
  refine le_trans ?_ (by simpa only [add_comm] using hh)
  rw [pairOverlapB0_exact, pairOverlapV0_exact]
  norm_num

end UnitDistance.MixedTower.Witness
