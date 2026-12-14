module

public import UnitDistance.MixedTower.Local.Descent
public import UnitDistance.MixedTower.Local.QuaternionNorm

@[expose] public section

/-!
# Primitive descent for the quaternion extension

The single element y generates the pair since x(y²−y−1)=π⁻¹.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local.Quaternion
open Polynomial IntermediateField Module

variable {K L E : Type} [Field K] [Field L] [Field E] [Algebra L E]
    {π : L} (p : Pair L E π) (hπ : π ≠ 0)

theorem Pair.product : p.x * (p.y^2 - p.y - 1) = algebraMap L E π⁻¹ := by
  rw [p.eqs.second, mul_sub, mul_one, ← pow_succ', p.eqs.first, map_inv₀]

include hπ in
theorem Pair.primitive : adjoin L ({p.y} : Set E) = ⊤ := by
  let F := adjoin L ({p.y} : Set E)
  have hy : p.y ∈ F := subset_adjoin _ _ (by simp)
  have hh : p.y^2 - p.y - 1 ≠ 0 := by
    intro h
    have hp := p.product
    rw [h, mul_zero] at hp
    exact ((_root_.map_ne_zero (algebraMap L E)).mpr (inv_ne_zero hπ)) hp.symm
  have hx : p.x ∈ F := by
    rw [(eq_div_iff hh).mpr p.product]
    exact F.div_mem (F.algebraMap_mem _) (F.sub_mem (F.sub_mem (by rw [pow_two]; exact F.mul_mem hy hy) hy) F.one_mem)
  apply top_unique
  rw [← p.gen]
  exact adjoin_le_iff.mpr (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))

variable [FiniteDimensional L E]

def Pair.power (hπ : π ≠ 0) : PowerBasis L E :=
  (adjoin.powerBasis (IsIntegral.of_finite L p.y)).map
    ((IntermediateField.equivOfEq (p.primitive hπ)).trans IntermediateField.topEquiv)

theorem Pair.power_gen : (p.power hπ).gen = p.y := rfl

theorem Pair.minpoly_y (hd : finrank L E = 8) (hπ : π ≠ 0) :
    minpoly L p.y = (X^2-X)*(X^2-X-1)^3 - C ((π⁻¹)^3) := by
  have hm : (X^2-X : L[X]).Monic := Monic.sub_of_left (monic_X_pow _) (by simp)
  have hdeg : (X^2-X : L[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
  have hm' : (X^2-X-1 : L[X]).Monic :=
    Monic.sub_of_left hm (by rw [degree_one, degree_sub_eq_left_of_degree_lt (by simp)]; simp)
  have hdeg' : (X^2-X-1 : L[X]).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg]; simp), hdeg]
  have hd' : ((X^2-X)*(X^2-X-1)^3 : L[X]).natDegree = 8 := by
    rw [natDegree_mul hm.ne_zero (pow_ne_zero _ hm'.ne_zero), natDegree_pow, hdeg, hdeg']
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ _))
  · apply Monic.sub_of_left (hm.mul (hm'.pow 3))
    apply lt_of_le_of_lt degree_C_le
    rw [degree_eq_natDegree (hm.mul (hm'.pow 3)).ne_zero, hd']
    decide
  · apply minpoly.dvd L p.y
    simp only [map_sub, map_mul, map_pow, aeval_X, map_one, aeval_C]
    rw [p.eqs.second, ← mul_pow, ← p.eqs.second, p.product, sub_self]
  · rw [natDegree_sub_C, hd',
      (Field.primitive_element_iff_minpoly_natDegree_eq L p.y).mp (p.primitive hπ), hd]

variable [Algebra K L]

theorem Pair.power_fixed (hd : finrank L E = 8) (hπ : π ≠ 0)
    (σ : Gal(L/K)) (h : σ π = π) :
    (minpoly L (p.power hπ).gen).map σ.toRingHom = minpoly L (p.power hπ).gen := by
  rw [p.power_gen, p.minpoly_y hd hπ]
  simp [h]

end UnitDistance.MixedTower.Local.Quaternion

