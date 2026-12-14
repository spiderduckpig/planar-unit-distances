module

public import UnitDistance.MixedTower.Analytic.Limits
public import UnitDistance.RelativeResiduePrimeBudget

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# The relative residue bound along a growing family

The only input involving analytic continuation of the quotient is
monotonicity of the completed real factor. This is supplied later by
the imaginary quadratic construction.
-/

noncomputable section
open NumberField Filter Topology
namespace UnitDistance.MixedTower.Analytic
open NumberFieldAnalysis Octic.Critical

theorem residue
    (Ks Fs : ℕ → Type)
    [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    [∀ j, Field (Fs j)] [∀ j, NumberField (Fs j)]
    [∀ j, Algebra (Fs j) (Ks j)]
    (hquad : ∀ n, Module.finrank (Fs n) (Ks n) = 2)
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (hcomplex : ∀ j, InfinitePlace.nrRealPlaces (Ks j) = 0)
    (hdisc : ∀ j, Real.log (rootDiscriminant (Ks j)) ≤ Witness.logRD)
    (hlocal : ∀ j, UpperCounts (Ks j))
    (hsparse : ∀ j, GapSparse (Ks j))
    (hz : ∀ j, OnLine (Ks j))
    (hcomp : ∀ eta : ℝ, 0 < eta → ∀ᶠ j in atTop,
      relativeCompletedReal (Ks j) (Fs j) Witness.logRD 1 ≤
        relativeCompletedReal (Ks j) (Fs j) Witness.logRD (1+eta)) :
    ∀ᶠ j in atTop, Real.log (relativeResidue (Ks j) (Fs j)) /
      (Module.finrank ℚ (Fs j) : ℝ) < 304971/100000000 := by
  have hs : (1:ℝ) < 1 + 1/1000000000 := by norm_num
  have ht := eventual_log_small Ks hdegree hcomplex hdisc hlocal hsparse hz hs
  apply eventual_normalized_log_relativeResidue_lt_of_prime_budget Ks Fs
    hquad hdegree (.of_forall hcomplex) (by norm_num : (0:ℝ) < 1/1000000000)
    (.of_forall hdisc) hcomp (Y := 304970/100000000) (R := 1/100)
  · filter_upwards [ht] with j hj
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hj.le
  · intro J
    filter_upwards [ht] with j hj
    have h := (finite_normalizedPrimeDebit_le (Ks j) J).trans
      (Octic.normalizedDebit_le_log (Ks j) hs (by norm_num))
    have h' := h.trans (show _ ≤ (1:ℝ)/100 by linarith)
    simpa only [primeDebitWeight, Nat.cast_add, Nat.cast_ofNat] using h'
  · have hfour : Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi := by
      rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Real.pi_pos.ne',
        show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith [Witness.Bounds.logRD_bounds.2, Witness.Bounds.log_two_bounds.1,
      Witness.Bounds.log_pi_bounds.1, Octic.gamma_lower]

end UnitDistance.MixedTower.Analytic
