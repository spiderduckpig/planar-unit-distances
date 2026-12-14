module

public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.LubinTateApplication.StandardNormSubgroupExact
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidue

@[expose] public section

/-!
# Reciprocity on finite Lubin–Tate levels

The choice of uniformizer matters for descent. We work over a local field with
an arbitrary specified uniformizer, and identify reciprocity on the integer
units by using the degree of the level.
-/

noncomputable section
open scoped ValuativeRel
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate

namespace UnitDistance.MixedTower.Local

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  (E : Type) [Field E] [Algebra K E] [FiniteDimensional K E] [IsAbelianGalois K E]

/-- Reciprocity on integer units in an abelian extension. -/
def unitArtin : 𝒪[K]ˣ →* Gal(E/K) :=
  (abelianLocalArtinMonoidHom K E).comp (integerUnitsToFieldUnits K)

theorem unitArtin_surjective {π : 𝒪[K]}
    (hπ : (ValuativeRel.valuation K).IsUniformizer (π : K))
    (h : uniformizerFieldUnit K π hπ ∈ localNormSubgroup K E) :
    Function.Surjective (unitArtin K E) := by
  let p := uniformizerFieldUnit K π hπ
  have hp : valuationMap K (Additive.ofMul p⁻¹) = 1 := by
    change valuationMap K (-Additive.ofMul p) = 1
    rw [map_neg, valuationMap_uniformizerFieldUnit, neg_neg]
  rw [← abelianLocalArtinMonoidHom_ker, MonoidHom.mem_ker] at h
  intro σ
  obtain ⟨x, rfl⟩ := abelianLocalArtinMonoidHom_surjective K E σ
  refine ⟨uniformizerUnitFactor K p⁻¹ hp x, ?_⟩
  unfold unitArtin
  rw [MonoidHom.comp_apply, integerUnitsToFieldUnits_uniformizerUnitFactor]
  simp [p, h]

theorem principalUnits_index (n : ℕ) :
    (principalUnits K (n + 1)).index =
      (Nat.card 𝓀[K] - 1) * Nat.card 𝓀[K] ^ n := by
  rw [Subgroup.index_eq_card]
  change Nat.card (IntegerUnitsPrincipalQuot K (n+1)) = _
  rw [← Nat.card_congr (standardLubinTateUnitParameterEquivIntegerUnitsPrincipalQuotient K n).toEquiv]
  simpa only [standardLocalField_residueField_natCard] using
    standardLubinTateUnitParameter_natCard (standardLocalField K) n

variable {K} {π : (standardLocalField K).valuationSubring}
  (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer (π : K))

/-- Identifying the kernel of integer-unit reciprocity on a Lubin–Tate level. -/
theorem level_unitArtin (n : ℕ) :
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ n
    Function.Surjective (unitArtin K L) ∧
      (unitArtin K L).ker = principalUnits K (n+1) := by
  let L := standardLubinTateLevelField hπ n
  let : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
    (standardLocalField K) hπ n
  have hs : Function.Surjective (unitArtin K L) :=
    unitArtin_surjective K L (π := ⟨π.val, π.property⟩) hπ
      (standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup hπ n
        (Subgroup.mem_zpowers _))
  refine ⟨hs, Eq.symm (subgroup_eq_of_le_of_index_eq_of_ne_zero ?_ ?_ ?_)⟩
  · intro x hx
    change abelianLocalArtinMonoidHom K L (integerUnitsToFieldUnits K x) = 1
    rw [← MonoidHom.mem_ker, abelianLocalArtinMonoidHom_ker]
    exact standardLubinTateFieldPrincipalUnits_le_normSubgroup K hπ n ⟨x, hx, rfl⟩
  · rw [principalUnits_index, Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv,
      IsGalois.card_aut_eq_finrank]
    simpa only [L, standardLocalField_residueField_natCard] using
      (standardLubinTateLevelField_finrank (F := standardLocalField K) hπ n).symm
  · rw [principalUnits_index]
    have h : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end UnitDistance.MixedTower.Local

