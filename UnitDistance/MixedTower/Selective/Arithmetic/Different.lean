module

public import UnitDistance.MixedTower.Selective.Arithmetic.Counts

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Saving in the root discriminant of the selected layer
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

variable {s : Splitting B E}
open Real

def factor (K : Type) [Field K] [Algebra K E] (s : Splitting B E) : Ideal (𝓞 E) :=
  ∏ i, ∏ P ∈ ramified K s i, P.1.asIdeal ^ 10

theorem coprime_powers {P Q : Place E} (h : P ≠ Q) :
    IsCoprime (P.asIdeal ^ 10) (Q.asIdeal ^ 10) := by
  have := P.isMaximal
  have := Q.isMaximal
  exact (Ideal.isCoprime_of_isMaximal (fun e => h (HeightOneSpectrum.ext e))).pow

omit [NumberField K] [Algebra B K] [IsScalarTower B K E] in
theorem factor_norm :
    Ideal.absNorm (factor K s) = (2^8)^(10 * number K s) := by
  have he (i : Fin 4) (P : PrimeFiber B E (s.dy i)) : P.1.asIdeal.absNorm = 2^8 := by
    rw [norm_fiber P,(s.two i P).2,s.norm]
  rw [factor,map_prod,number,Finset.mul_sum,Finset.prod_congr rfl
    (g := fun i => (2^8)^ (10 * (ramified K s i).card)),← Finset.prod_pow_eq_pow_sum]
  intro i _
  rw [map_prod]
  simp_rw [map_pow, he]
  rw [Finset.prod_const,pow_mul]

theorem log_discr_tower :
    log (rootDiscriminant E) = log (rootDiscriminant K) +
      log (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℝ) / Module.finrank ℚ E := by
  have hK : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hE : 0 < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h0 : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr differentIdeal_ne_bot)
  rw [rootDiscriminant,rootDiscriminant,log_rpow (absoluteDiscriminant_pos E),
    log_rpow (absoluteDiscriminant_pos K),absoluteDiscriminant,
    natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) E (𝓞 E),
    Nat.cast_mul,Nat.cast_pow,← Module.finrank_mul_finrank ℚ K E,Nat.cast_mul]
  change _ * log (_ * absoluteDiscriminant K ^ Module.finrank K E) = _
  rw [log_mul h0 (pow_ne_zero _ (absoluteDiscriminant_pos K).ne'),Real.log_pow]
  field_simp
  ring

namespace Profile

variable (h : Profile K s)
include h

theorem factor_dvd : factor K s ∣ differentIdeal (𝓞 K) (𝓞 E) := by
  apply Finset.prod_dvd_of_coprime
  · intro i _ j _ hij
    apply IsCoprime.prod_left
    intro P _
    apply IsCoprime.prod_right
    intro Q _
    apply coprime_powers
    intro he
    apply hij
    exact s.injective (P.2.symm.trans ((congrArg (fun x : Place E => x.under (𝓞 B)) he).trans Q.2))
  intro i _
  apply Finset.prod_dvd_of_coprime
  · intro P _ Q _ hp
    exact coprime_powers (fun e => hp (Subtype.ext e))
  intro P hp
  have he := (Finset.mem_filter.mp hp).2
  rcases (h.two i P).2 with h|⟨_,_,h⟩
  · rw [h] at he
    exact absurd he (by decide)
  · exact h

theorem log_rd {ℓ : ℝ} (hℓ : log (rootDiscriminant E) ≤ ℓ) :
    log (rootDiscriminant K) ≤ ℓ - rho K s * 5 * log 2 / 2048 := by
  rw [log_discr_tower (K := K)] at hℓ
  have he : (2^8)^(10 * number K s) ≤ Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 E)) := by
    rw [← factor_norm]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
      differentIdeal_ne_bot)) (map_dvd Ideal.absNorm h.factor_dvd)
  have hlog := log_le_log (by positivity : 0 < (((2^8)^(10 * number K s) : ℕ) : ℝ))
    (Nat.cast_le.mpr he)
  rw [Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow] at hlog
  push_cast at hlog
  apply le_sub_iff_add_le.mpr
  refine le_trans (add_le_add le_rfl ?_) hℓ
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hlog (Nat.cast_nonneg _))
  unfold rho
  ring

end Profile
end UnitDistance.MixedTower.Selective.Arithmetic
