module

public import UnitDistance.MixedTower.Local.DyadicGrades
public import UnitDistance.MixedTower.Local.LubinTate
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.Unramified.Norm
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.LocalField.Unramified
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

/-!
# The input to the two ramified layers over the octic field
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open LocalClassFieldTheory RamificationTheory.LocalField

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] {π : K}
  (L : Type) [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

structure OcticData (D : Dyadic K π) where
  degree : Module.finrank K L = 8
  residue : Nat.card 𝓀[L] = 256
  unram : localUpperRamificationGroup K L 0 = ⊥
  uniformizer : (ValuativeRel.valuation L).IsUniformizer (algebraMap K L π)
  two : ValuativeRel.valuation L 2 = ValuativeRel.valuation L (algebraMap K L π)^2
  gen : ∀ x : Gal(L/K), ∃ n : ℕ, abelianLocalArtinMonoidHom K L D.uf ^ n = x
  a : 𝒪[L]ˣ
  b : 𝒪[L]ˣ
  c : 𝒪[L]ˣ
  a1 : a ∈ principalUnits L 1
  b3 : b ∈ principalUnits L 3
  c4 : c ∈ principalUnits L 4
  na : normUnits K L (integerUnitsToFieldUnits L a) = D.ua
  nb : normUnits K L (integerUnitsToFieldUnits L b) = D.ub
  nc : normUnits K L (integerUnitsToFieldUnits L c) = D.uc

variable [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [LocalFieldTheory.ValuativeExtension K L] [IsIntegralClosure 𝒪[L] 𝒪[K] L]
  [Module.Finite 𝒪[K] 𝒪[L]] [IsUnramifiedValuedExtension K L]
  (D : Dyadic K π)

omit [CharZero K] in
theorem lift_principal {n : ℕ} (hn : 1 ≤ n) (u : Kˣ)
    (h : ValuativeRel.valuation K ((u:K)-1) ≤ ValuativeRel.valuation K π^n)
    (hπ : (ValuativeRel.valuation K).IsUniformizer π) :
    ∃ x ∈ principalUnits L n, normUnits K L (integerUnitsToFieldUnits L x) = u := by
  obtain ⟨y,hy,rfl⟩ := in_grade hπ u hn h
  obtain ⟨x,hx⟩ := principalUnitsNormOfUnramifiedValuationOfIsIntegralClosure_surjective
    K L n hn ⟨y,hy⟩
  refine ⟨x.val,x.property,?_⟩
  rw [← normIntegerUnits_to_fieldUnits]
  exact congrArg (integerUnitsToFieldUnits K) (congrArg Subtype.val hx)

omit [CharZero K] in
theorem unramified_artin_generator (p : Kˣ)
    (hp : (ValuativeRel.valuation K).IsUniformizer (p:K)) (x : Gal(L/K)) :
    ∃ n : ℕ, abelianLocalArtinMonoidHom K L p ^ n = x := by
  classical
  have hm : x ∈ Subgroup.zpowers (abelianLocalArtinMonoidHom K L p) := by
    obtain ⟨y,rfl⟩ := abelianLocalArtinMonoidHom_surjective K L x
    let a : 𝒪[K] := ⟨p,hp.val_lt_one.le⟩
    have hval : valuationMap K (Additive.ofMul p⁻¹) = 1 := by
      change valuationMap K (-Additive.ofMul p) = 1
      have he : valuationMap K (Additive.ofMul p) = -1 :=
        valuationMap_uniformizerFieldUnit K a hp
      rw [map_neg,he,neg_neg]
    obtain ⟨u,hu⟩ := exists_integerUnit_mul_uniformizer_zpow K p⁻¹ hval y
    have hz : abelianLocalArtinMonoidHom K L (integerUnitsToFieldUnits K u) = 1 := by
      rw [← MonoidHom.mem_ker, abelianLocalArtinMonoidHom_ker]
      obtain ⟨v,rfl⟩ := normIntegerUnits_surjective_unramified_of_isIntegralClosure K L u
      exact ⟨integerUnitsToFieldUnits L v,(normIntegerUnits_to_fieldUnits K L v).symm⟩
    rw [← hu, map_mul, hz, one_mul, map_zpow, map_inv]
    exact (Subgroup.zpowers _).zpow_mem
      ((Subgroup.zpowers _).inv_mem (Subgroup.mem_zpowers _)) _
  have hh := (isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf.mp hm
  obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hh
  exact ⟨n,hn⟩

theorem octicData_of_unramified (hd : Module.finrank K L = 8)
    (hr : Nat.card 𝓀[L] = 256) : Nonempty (OcticData L D) := by
  let ν := ValuativeRel.valuation K
  have ha : ν ((D.ua:K)-1) ≤ ν π ^ 1 := by
    rw [D.coe_ua,add_sub_cancel_left,pow_one]
  have hb : ν ((D.ub:K)-1) ≤ ν π ^ 3 := by
    rw [D.coe_ub,add_sub_cancel_left,map_pow]
  have hc : ν ((D.uc:K)-1) ≤ ν π ^ 4 := by
    rw [D.coe_uc,show (5:K)-1 = 4 by norm_num]
    exact D.four_val.le
  obtain ⟨a,a1,na⟩ := lift_principal L (by decide : 1 ≤ 1) D.ua ha D.uniformizer
  obtain ⟨b,b3,nb⟩ := lift_principal L (by decide : 1 ≤ 3) D.ub hb D.uniformizer
  obtain ⟨c,c4,nc⟩ := lift_principal L (by decide : 1 ≤ 4) D.uc hc D.uniformizer
  exact ⟨⟨hd,hr,localUpperRamificationGroup_eq_bot_of_unramifiedValuation K L 0 le_rfl,
    uniformizer_map L D.uniformizer, two_map L D.two,
    unramified_artin_generator L D.uf D.uniformizer,
    a,b,c,a1,b3,c4,na,nb,nc⟩⟩

end UnitDistance.MixedTower.Local

