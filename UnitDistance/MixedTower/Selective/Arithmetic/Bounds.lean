module

public import UnitDistance.MixedTower.Selective.Arithmetic.Different

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# The simultaneous density and discriminant bounds
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

variable {s : Splitting B E}

private theorem count_descent {q : ℕ}
    (he : primeNormCount K q * Module.finrank K E = primeNormCount E q) :
    (primeNormCount K q : ℝ) / Module.finrank ℚ K =
      (primeNormCount E q : ℝ) / Module.finrank ℚ E := by
  have hK : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hE : 0 < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← he,← Module.finrank_mul_finrank ℚ K E,Nat.cast_mul,Nat.cast_mul]
  field_simp

namespace Profile
variable (D : Base.Data B) (h : Profile K s)
include D h

theorem rho_bounds : 1/64 ≤ rho K s ∧ rho K s ≤ 1 := by
  have hE : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨ha,hb⟩ := h.number_bounds D
  rw [rho,le_div_iff₀ hE,div_le_iff₀ hE,one_mul]
  constructor
  · rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by norm_num),mul_comm _ (64:ℝ)]
    exact_mod_cast hb
  · exact_mod_cast ha

theorem density_81 :
    (primeNormCount K 81 : ℝ) / Module.finrank ℚ K = 1/32 := by
  have hd := h.odd_count D (by decide) D.type_three (by decide) D.count_nine (by decide)
  have hE : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [count_descent (E := E) (q := 81) hd,div_eq_div_iff hE.ne' (by norm_num),one_mul,
    ← Module.finrank_mul_finrank ℚ B E,D.degree]
  exact_mod_cast (show primeNormCount E 81 * 32 = 8 * Module.finrank B E by
    linarith only [s.count_81 D])

theorem density_25 :
    (primeNormCount K 25 : ℝ) / Module.finrank ℚ K = 1/16 := by
  have hd := h.odd_count D (by decide) D.type_five (by decide) D.count_five (by decide)
  have hE : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [count_descent (E := E) (q := 25) hd,div_eq_div_iff hE.ne' (by norm_num),one_mul,
    ← Module.finrank_mul_finrank ℚ B E,D.degree]
  exact_mod_cast (show primeNormCount E 25 * 16 = 8 * Module.finrank B E by
    linarith only [s.count_25 D])

theorem density_2401 :
    (primeNormCount K 2401 : ℝ) / Module.finrank ℚ K = 1/4 := by
  have hd := h.odd_count D (by decide) D.type_seven (by decide) (count_seven D) (by decide)
  have hE : 0 < (Module.finrank ℚ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [count_descent (E := E) (q := 2401) hd,div_eq_div_iff hE.ne' (by norm_num),one_mul,
    ← Module.finrank_mul_finrank ℚ B E,D.degree]
  exact_mod_cast (show primeNormCount E 2401 * 4 = 8 * Module.finrank B E by
    linarith only [s.count_2401 D])

theorem density_256 :
    (primeNormCount K 256 : ℝ) / Module.finrank ℚ K = (5 + rho K s)/32768 := by
  have hK : 0 < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hE : 0 < (Module.finrank K E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have he : (primeNormCount K 256 : ℝ) * Module.finrank K E * 32768 =
      5 * (Module.finrank ℚ E : ℝ) + (number K s : ℝ)*32768 := by
    suffices primeNormCount K 256 * Module.finrank K E * 32768 =
        5 * Module.finrank ℚ E + number K s * 32768 by exact_mod_cast this
    rw [h.dyadic_count D,← Module.finrank_mul_finrank ℚ B E,D.degree]
    linarith only [s.count_256 D]
  rw [← Module.finrank_mul_finrank ℚ K E,Nat.cast_mul] at he
  rw [rho,← Module.finrank_mul_finrank ℚ K E,Nat.cast_mul]
  field_simp
  linarith only [he]

theorem bounds {ℓ : ℝ} (hℓ : Real.log (rootDiscriminant E) ≤ ℓ) :
    ∃ ρ : ℝ, 1/64 ≤ ρ ∧ ρ ≤ 1 ∧
      Real.log (rootDiscriminant K) ≤ ℓ - ρ * 5 * Real.log 2 / 2048 ∧
      (primeNormCount K 81 : ℝ) / Module.finrank ℚ K = 1/32 ∧
      (primeNormCount K 25 : ℝ) / Module.finrank ℚ K = 1/16 ∧
      (primeNormCount K 2401 : ℝ) / Module.finrank ℚ K = 1/4 ∧
      (primeNormCount K 256 : ℝ) / Module.finrank ℚ K = (5 + ρ)/32768 :=
  ⟨rho K s,(h.rho_bounds D).1,(h.rho_bounds D).2,h.log_rd hℓ,
    h.density_81 D,h.density_25 D,h.density_2401 D,h.density_256 D⟩

end Profile
end UnitDistance.MixedTower.Selective.Arithmetic
