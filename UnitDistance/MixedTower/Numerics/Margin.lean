-- Adapted from UnitDistance.Sqrt241.Numerics.Margin (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Numerics.PairFunctional
public import UnitDistance.MixedTower.Numerics.Compact
public import UnitDistance.MixedTower.FiniteFunctionalCertificate

@[expose] public section
set_option backward.privateInPublic true


/-!
# Uniform positive margin of the octic construction

This proof uses four local types and a 16 by 16 beta-integral certificate.
The residue threshold is 0.00304972. All profile bounds are proved in Lean.
-/

namespace UnitDistance.MixedTower.Witness.Bounds

/-- Enclosure of the compact functional `JCompact ≈ −0.2774788418114472`. -/
theorem JCompact_bounds :
    (-2774788418114490 / 10 ^ 16 : ℝ) ≤ JCompact ∧ JCompact ≤ (-2774788418114450 / 10 ^ 16 : ℝ) := by
  have hπ := log_pi_bounds
  have h4 := log_four_delta_bounds
  have h1 := log_one_add_increment_bounds
  rw [JCompact_log_eq]
  norm_num [increment, compactDelta] at hπ h4 h1 ⊢
  constructor <;> nlinarith [hπ.1, hπ.2, h4.1, h4.2, h1.1, h1.2]

/-- The coefficient of `θ` in `margin θ` is positive. -/
theorem signature_slope_pos : 0 < -Real.log Real.pi - 2 * JCompact + JPair := by
  have hπ := log_pi_bounds
  have hC := JCompact_bounds
  have hD := JPair_lower
  linarith [hπ.2, hC.2]

/-- Explicit lower bound for the θ-slope. -/
theorem signature_slope_lower :
    (62 / 100 : ℝ) < -Real.log Real.pi - 2 * JCompact + JPair := by
  have hπ := log_pi_bounds
  have hC := JCompact_bounds
  have hD := JPair_lower
  linarith [hπ.2, hC.2]

theorem margin_mono : Monotone margin := by
  intro θ θ' hθ
  have hs := signature_slope_pos
  have hx := mul_nonneg (sub_nonneg.mpr hθ) hs.le
  dsimp [margin]
  nlinarith

/-- The margin at the minimal signature ratio, with the analytic ceiling kept
symbolic: every ceiling below the geometric threshold `0.00304975` leaves a
positive margin. The proof does not unfold `ceiling`. -/
theorem margin_at_min_threshold :
    (304975 / 10 ^ 8 : ℝ) - ceiling < margin thetaMin - 4 * epsilon := by
  have hF := finiteProfit_lower
  have hℓ := logRD_bounds
  have h2 := log_two_bounds
  have hπ := log_pi_bounds
  have hC := JCompact_bounds
  have hD := JPair_lower
  norm_num [margin, thetaMin, epsilon, increment] at hF hℓ h2 hπ hC hD ⊢
  linarith [hℓ.2, h2.1, hπ.1, hC.1]

/-- The threshold form for every signature ratio `θ ≥ thetaMin`. -/
theorem uniform_threshold (θ : ℝ) (hθ : thetaMin ≤ θ) :
    (304975 / 10 ^ 8 : ℝ) - ceiling < margin θ - 4 * epsilon := by
  have hm := margin_mono hθ
  have hb := margin_at_min_threshold
  linarith

/-- The margin at the minimal signature ratio and `ceiling = 0.00304972`. -/
theorem margin_at_min : (3 / 10 ^ 8 : ℝ) < margin thetaMin - 4 * epsilon := by
  have h := margin_at_min_threshold
  norm_num [ceiling] at h ⊢
  linarith

/-- **Uniform margin.** For every signature ratio `θ ≥ thetaMin`, the margin of
the octic witness after the concentration loss `4ε` exceeds `κ = 0.00000003`. -/
theorem uniform_margin (θ : ℝ) (hθ : thetaMin ≤ θ) :
    (3 / 10 ^ 8 : ℝ) < margin θ - 4 * epsilon := by
  have hm := margin_mono hθ
  have hb := margin_at_min
  linarith

end UnitDistance.MixedTower.Witness.Bounds
