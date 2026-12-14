-- Adapted from UnitDistance.Sqrt241.Geometry.StudentComplexTubeCertificate (see lean/NOTICE).
module

public import UnitDistance.StudentComplexTubeCertificate
public import UnitDistance.StudentComplexBernstein
public import Mathlib.Data.NNRat.Defs
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.StudentComplexTubeCertificate` for the witness `UnitDistance.MixedTower.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.MixedTower`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-!
# The exact Bernstein tube certificate of the published witness

The finite mixed differences, their maxima and the tube loss are defined
directly from the original rational coefficient array. The strict bound is
verified by kernel rational arithmetic, not by floating-point computation.
-/

open scoped BigOperators

namespace UnitDistance.MixedTower.Witness

/-- Zero extension of the actual finite coefficient array. In all differences
used below, the indexing ranges keep the arguments within the original array. -/
def bernsteinCoefficientNat (i j : ℕ) : ℚ :=
  if hi : i < 4 then if hj : j < 4 then bernsteinCoefficients ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

noncomputable def bernsteinDifferenceAbs (r s i j : ℕ) : ℚ≥0 :=
  ⟨|BernsteinTube.difference bernsteinCoefficientNat r s i j|, abs_nonneg _⟩

noncomputable def bernsteinDifferenceBound (r s : ℕ) : ℚ≥0 :=
  ((Finset.range (4-r)) ×ˢ (Finset.range (4-s))).sup
    (fun ij => bernsteinDifferenceAbs r s ij.1 ij.2)

noncomputable def bernsteinTaylorBound (r s : ℕ) : ℚ≥0 :=
  (Nat.choose 3 r : ℚ≥0)*(Nat.choose 3 s : ℚ≥0)*bernsteinDifferenceBound r s


def fourierTubeWidth : ℚ := 1/54

def fourierTubeOmega : ℚ :=
  (fourierTubeWidth+fourierTubeWidth^2)/(1-fourierTubeWidth^2)

theorem fourierTubeOmega_eq : fourierTubeOmega = 1/53 := by
  norm_num [fourierTubeOmega, fourierTubeWidth]

/-- Relative perturbation bound at radius 1/54. The minimum coefficient is one. -/
noncomputable def fourierTubeLoss : ℚ :=
  ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
    if r+s=0 then 0 else (bernsteinTaylorBound r s : ℚ)*Witness.fourierTubeOmega^(r+s)


theorem bernsteinDifferenceBound_le_ceiling {r s : ℕ} (hr : r < 4) (hs : s < 4) :
    bernsteinDifferenceBound r s ≤ Witness.bernsteinDifferenceCeiling r s := by
  exact UnitDistance.Witness.bernsteinDifferenceBound_le_ceiling hr hs

/-- The certified perturbation sum is strictly smaller than 0.6. Every
quantity on the left is independently defined from the original coefficients. -/
theorem fourierTubeLoss_lt : fourierTubeLoss < 3/5 := by
  let upper : ℚ := ∑ r ∈ Finset.range 4, ∑ s ∈ Finset.range 4,
    if r+s=0 then 0 else
      (Nat.choose 3 r : ℚ)*(Nat.choose 3 s : ℚ)*
        (Witness.bernsteinDifferenceCeiling r s : ℚ)*Witness.fourierTubeOmega^(r+s)
  have hle : fourierTubeLoss ≤ upper := by
    apply Finset.sum_le_sum
    intro r hr
    apply Finset.sum_le_sum
    intro s hs
    split_ifs
    · exact le_rfl
    · apply mul_le_mul_of_nonneg_right _ (by rw [Witness.fourierTubeOmega_eq]; positivity)
      change (Nat.choose 3 r : ℚ)*(Nat.choose 3 s : ℚ)*(bernsteinDifferenceBound r s : ℚ) ≤ _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact_mod_cast bernsteinDifferenceBound_le_ceiling (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)
  have hupper : upper < 3/5 := by
    norm_num only [upper, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Witness.bernsteinDifferenceCeiling, Witness.fourierTubeOmega_eq, Nat.choose]
  exact hle.trans_lt hupper

end UnitDistance.MixedTower.Witness
