module

public import UnitDistance.MixedTower.Local.QuaternionGroup
public import UnitDistance.MixedTower.Local.Different
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NormUnits
public import Mathlib.RingTheory.Norm.Transitivity

@[expose] public section

/-!
# Norms from the quartic quotient

For a root of `X⁴-X = π⁻¹`, the norm of `(b+x)/x` is
`1-π(b⁴+b)`. A simple root lift gives every second principal unit.
In particular minus one is itself a norm, so the uniformizer is too.
This gives the needed containment without using a conductor theorem.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local.Quaternion

open Polynomial IntermediateField Module
open scoped ValuativeRel
open LocalFieldTheory

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The degree-four translation field of a quaternion pair. -/
structure Quartic (K F : Type) [Field K] [Field F] [Algebra K F] (π : K) where
  x : F
  first : x^4-x = algebraMap K F (π⁻¹)
  gen : adjoin K ({x} : Set F) = ⊤
  degree : finrank K F = 4

variable {π : K}

theorem Pair.quartic [FiniteDimensional K F] (p : Pair K F π) (h : finrank K F = 8) :
    Nonempty (Quartic K (adjoin K ({p.x} : Set F)) π) := by
  let E := adjoin K ({p.x} : Set F)
  let x : E := ⟨p.x, subset_adjoin _ _ (by simp)⟩
  have hd : finrank K E = 4 := by
    have hle := p.degree_bounds
    rw [← finrank_mul_finrank K E F] at h
    change finrank K E ≤ 4 ∧ finrank E F ≤ 2 at hle
    by_contra hn
    have hh := Nat.mul_le_mul (show finrank K E ≤ 3 by omega) hle.2
    omega
  refine ⟨x, ?_, ?_, hd⟩
  · exact Subtype.ext (p.eqs.first.trans (map_inv₀ _ _).symm)
  · apply IntermediateField.lift_injective E
    rw [lift_top, lift, adjoin_map, Set.image_singleton]
    rfl

variable [FiniteDimensional K F] [IsGalois K F] (q : Quartic K F π)

include q in
theorem Quartic.abelian : IsAbelianGalois K F := by
  have he : Nat.card Gal(F/K) = 2^2 := (IsGalois.card_aut_eq_finrank K F).trans q.degree
  let : IsMulCommutative Gal(F/K) := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) he
  exact {}

omit [IsGalois K F] in
theorem Quartic.minpoly_eq : minpoly K q.x = X^4-X-C (π⁻¹) := by
  have hg := (Field.primitive_element_iff_minpoly_natDegree_eq K q.x).mp q.gen
  apply Eq.symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (IsIntegral.of_finite _ _))
  · apply Monic.sub_of_left
    · exact Monic.sub_of_left (monic_X_pow _) (by simp)
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_sub_eq_left_of_degree_lt (by simp)]; simp)
  · exact minpoly.dvd K q.x (by simp [q.first])
  · rw [natDegree_sub_C, natDegree_sub_eq_left_of_natDegree_lt (by simp), natDegree_X_pow,
      hg, q.degree]

theorem Quartic.norm_sub (c : K) :
    Algebra.norm K (algebraMap K F c - q.x) = c^4-c-π⁻¹ := by
  have hi : Function.Injective (fun σ : Gal(F/K) => σ q.x) := by
    intro σ τ he
    have hs : σ⁻¹ * τ ∈ (adjoin K ({q.x} : Set F)).fixingSubgroup := by
      apply fixes_adjoin
      change σ q.x = τ q.x at he
      simp [← he]
    rwa [q.gen, fixingSubgroup_top, Subgroup.mem_bot, inv_mul_eq_one] at hs
  have hh := (orbit_minpoly q.x hi).2
  rw [q.minpoly_eq] at hh
  have hv := congrArg (Polynomial.eval (algebraMap K F c)) hh
  apply (algebraMap K F).injective
  rw [Algebra.norm_eq_prod_automorphisms]
  simpa [eval_prod] using hv.symm

theorem Quartic.norm_ratio (c : K) (hπ : π ≠ 0) :
    Algebra.norm K ((algebraMap K F (-c)-q.x) / (algebraMap K F 0 - q.x)) =
      1-π*(c^4+c) := by
  rw [div_eq_mul_inv, map_mul, Algebra.norm_inv, q.norm_sub, q.norm_sub]
  field_simp
  ring

theorem in_norm_of_eq {z : F} {a : Kˣ} (h : Algebra.norm K z = (a:K)) :
    a ∈ (normUnits K F).range := by
  have hn : z ≠ 0 := by
    intro hz
    apply a.ne_zero
    rw [← h, hz, Algebra.norm_zero]
  exact ⟨Units.mk0 z hn, Units.ext h⟩

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
local notation "B" => localCompleteDVF K
local notation "ν" => ValuationTheory.DiscreteValuationField.CompleteDVF.valuation (localCompleteDVF K)

omit [FiniteDimensional K F] [IsGalois K F] in
theorem lift_four_add (z : K) (h : ν z < 1) : ∃ b : K, b^4+b = z := by
  let c : (B).valuationSubring := ⟨z,h.le⟩
  let f := (X^4 + X - C c : (B).valuationSubring[X])
  have hm : f.Monic := by
    apply Monic.sub_of_left
    · apply Monic.add_of_left (monic_X_pow _)
      simp
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_add_eq_left_of_degree_lt (by simp)]; simp)
  have hr : f.eval 0 ∈ (B).maximalIdeal := by
    have hc : c ∈ (B).maximalIdeal := ((B).mem_maximalIdeal_iff _).mpr h
    simpa [f] using hc
  have hs : IsUnit (Ideal.Quotient.mk (B).maximalIdeal (f.derivative.eval 0)) := by simp [f]
  obtain ⟨a,ha,_⟩ := (B).toHenselianDVF.exists_lift_root_simple f hm 0 hr hs
  have he : a^4+a = c := by simpa [f, IsRoot.def, sub_eq_zero] using ha
  exact ⟨a, congrArg Subtype.val he⟩

include q

theorem Quartic.near_norm (hπ : (ν).IsUniformizer π)
    (a : Kˣ) (ha : ν ((a:K)-1) < ν π) : a ∈ (normUnits K F).range := by
  obtain ⟨c, hc⟩ := lift_four_add ((1-(a:K))/π) (by
    rw [map_div₀, (ν).map_sub_swap, div_lt_one₀ hπ.val_pos]
    exact ha)
  refine in_norm_of_eq (z := ((algebraMap K F (-c)-q.x) / (algebraMap K F 0 - q.x))) ?_
  rw [q.norm_ratio c hπ.ne_zero, hc, mul_div_cancel₀ _ hπ.ne_zero, sub_sub_cancel]

theorem Quartic.uniformizer_norm (u : Kˣ) (hu : (u:K) = π)
    (hπ : (ν).IsUniformizer π) (h₂ : ν 2 = ν π ^ 2) :
    u ∈ (normUnits K F).range := by
  have hn : -(1:Kˣ) ∈ (normUnits K F).range := by
    apply q.near_norm hπ
    change ν (-(1:K)-1) < ν π
    rw [show -(1:K)-1 = -2 by ring, (ν).map_neg, h₂, pow_two]
    exact mul_lt_of_lt_one_right hπ.val_pos hπ.val_lt_one
  have hm : -(1:Kˣ) * u⁻¹ ∈ (normUnits K F).range := by
    refine in_norm_of_eq (z := algebraMap K F 0 - q.x) ?_
    rw [q.norm_sub]
    simp [hu, Units.val_inv_eq_inv_val]
  have he := (normUnits K F).range.inv_mem ((normUnits K F).range.mul_mem ((normUnits K F).range.inv_mem hn) hm)
  simpa using he

open LocalFieldTheory.IsNonarchimedeanLocalField

theorem Quartic.principal_norm {π' : (B).valuationSubring}
    (hπ : (ν).IsUniformizer (π' : K)) (he : (π' : K) = π) :
    fieldPrincipalUnits K 2 ≤ (normUnits K F).range := by
  rintro _ ⟨u, hu, rfl⟩
  apply q.near_norm (he ▸ hπ)
  have hh := (mem_principalUnits_iff K u 2).mp hu
  have hl : ν (↑(integerUnitsToFieldUnits K u) - (1:K)) ≤ ν (π' : K)^2 := by
    rw [← map_pow]
    exact (ValuationTheory.DiscreteValuationField.Valuation.mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
      (ν) (pi := π') (x := ((u : 𝒪[K]) - 1 : 𝒪[K])) hπ 2).mp hh
  rw [← he]
  exact hl.trans_lt (by rw [pow_two]; exact mul_lt_of_lt_one_right hπ.val_pos hπ.val_lt_one)

end UnitDistance.MixedTower.Local.Quaternion

