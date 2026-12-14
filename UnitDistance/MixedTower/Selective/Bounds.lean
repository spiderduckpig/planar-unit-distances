module

public import UnitDistance.MixedTower.Analytic.Limits
public import UnitDistance.MixedTower.Arithmetic.Conjugation
public import UnitDistance.MixedTower.Selective.Depth.Trim

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# Arithmetic inputs for the transfer

The observed density at 256 determines both the root discriminant
saving and the available finite blocks. Use its lower bound to select
pairs and its upper bound to control the Euler sum.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberField UnitDistance.NumberFieldAnalysis
open scoped Classical

structure Output (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (c : Gal(K/ℚ)) : Prop where
  conj : ComplexEmbedding.IsConj φ c
  roots : ∃ x i r b : K, x^2 = -2 ∧ i^2 = -1 ∧ r^2 = 3 ∧ b^2 = -15
  sig : 67108863/134217728 ≤ RelativeUnits.signatureRatio (GaloisConjugation.fixedField K c)
  dvd : 2^22 ∣ Module.finrank ℚ K
  sparse : GapSparse K
  estimates : ∃ ρ : ℝ, 1/64 ≤ ρ ∧ ρ ≤ 1 ∧
    Real.log (rootDiscriminant K) ≤ Witness.ambientLog - ρ * 5 * Real.log 2 / 2048 ∧
    normalizedPrimeNormCount K 81 = 1/32 ∧
    normalizedPrimeNormCount K 25 = 1/16 ∧
    normalizedPrimeNormCount K 2401 = 1/4 ∧
    normalizedPrimeNormCount K 256 = (5 + ρ)/32768

namespace Output
variable {K : Type} [Field K] [NumberField K] {φ : K →+* ℂ} {c : Gal(K/ℚ)} (h : Output K φ c)
include h

theorem disc : Real.log (rootDiscriminant K) ≤ Witness.logRD := by
  obtain ⟨ρ,hρ,_,hd,_⟩ := h.estimates
  have hm := mul_le_mul_of_nonneg_right hρ (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  unfold Witness.logRD
  linarith

theorem upper : UpperCounts K := by
  obtain ⟨ρ,_,hρ,_,h3,h5,h7,h2⟩ := h.estimates
  exact ⟨h3,h5,h7,by rw [h2]; linarith⟩

theorem lower (i : Fin 4) :
    (![1/32,1/16,1/4,321/2097152] : Fin 4 → ℝ) i ≤ normalizedPrimeNormCount K (Witness.primeNorm i) := by
  obtain ⟨ρ,hρ,_,_,h3,h5,h7,h2⟩ := h.estimates
  fin_cases i
  · exact h3.ge
  · exact h5.ge
  · exact h7.ge
  · change 321/2097152 ≤ normalizedPrimeNormCount K 256
    rw [h2]
    linarith

theorem fixed_dvd (F : Type) [Field F] [NumberField F] [Algebra F K] (hf : Module.finrank F K = 2) :
    2^21 ∣ Module.finrank ℚ F := by
  have hd := h.dvd
  rw [← Module.finrank_mul_finrank ℚ F K,hf,show 22 = 21 + 1 by decide,pow_succ] at hd
  exact (Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 2) hd)

end Output
end UnitDistance.MixedTower.Selective
