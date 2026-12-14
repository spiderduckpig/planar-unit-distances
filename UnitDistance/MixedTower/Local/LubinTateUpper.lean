module

public import UnitDistance.MixedTower.Local.LubinTate
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LubinTate.FiniteLevel.LocalUpperRamification
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.GeneralTowerNaturality

@[expose] public section

/-!
# Unit filtration and ramification on a finite Lubin–Tate level
-/

noncomputable section
open scoped ValuativeRel
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open LubinTate RamificationTheory RamificationTheory.LocalField

namespace UnitDistance.MixedTower.Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {π : (standardLocalField K).valuationSubring}
  (hπ : (standardLocalField K).toCompleteDVF.valuation.IsUniformizer (π : K))

theorem level_unitArtin_graded (n m : ℕ) (hm : m ≤ n) :
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ n
    localUpperRamificationGroup K L (↑(m+1 : ℕ)) =
      (principalUnits K (m+1)).map (unitArtin K L) := by
  intro L
  let E := standardLubinTateLevelField hπ m
  let : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
    (standardLocalField K) hπ n
  let : FiniteDimensional K E := standardLubinTateLevelField_finiteDimensional hπ m
  let : IsAbelianGalois K E := standardLubinTateLevelField_isAbelianGalois
    (standardLocalField K) hπ m
  have hEL : E ≤ L := standardLubinTateLevelField_mono hπ hm
  let : Algebra E L := RingHom.toAlgebra (IntermediateField.inclusion hEL).toRingHom
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  have hker : localUpperRamificationGroup K L (↑(m+1 : ℕ)) =
      (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K)).ker :=
    (standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup
      K hπ n _).symm.trans
      (standardLubinTateRealUpperRamificationGroup_eq_restrictKer K hπ n (m+1)
        (by omega) (by omega))
  rw [hker]
  have hmem (u : 𝒪[K]ˣ) : unitArtin K L u ∈
      (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K)).ker ↔
      u ∈ principalUnits K (m+1) := by
    rw [← (level_unitArtin hπ m).2, MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact iff_of_eq (congrArg (· = (1 : Gal(E/K))) (DFunLike.congr_fun
      (abelianLocalArtinMonoidHom_restrict_tower K E L) (integerUnitsToFieldUnits K u)))
  apply le_antisymm
  · intro g hg
    obtain ⟨u, rfl⟩ := (level_unitArtin hπ n).1 g
    exact ⟨u, (hmem u).mp hg, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact (hmem u).mpr hu

/-- Upper groups immediately after each integer are represented by
principal units of the next grade. -/
theorem level_unitArtin_upper (n m : ℕ) (hm : m ≤ n) {t : ℝ} (ht : (m : ℝ) < t) :
    let L := standardLubinTateLevelField hπ n
    letI : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
    letI : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
      (standardLocalField K) hπ n
    localUpperRamificationGroup K L t ≤
      (principalUnits K (m+1)).map (unitArtin K L) := by
  intro L
  let : FiniteDimensional K L := standardLubinTateLevelField_finiteDimensional hπ n
  let : IsAbelianGalois K L := standardLubinTateLevelField_isAbelianGalois
    (standardLocalField K) hπ n
  rw [← level_unitArtin_graded hπ n m hm]
  by_cases h : (↑(m+1 : ℕ) : ℝ) ≤ t
  · exact localUpperRamificationGroup_antitone K L h
  · have hc : ⌈t⌉₊ = m+1 := (Nat.ceil_eq_iff (by omega : m+1 ≠ 0)).mpr
      ⟨by simpa using ht, le_of_not_ge h⟩
    apply le_of_eq
    have e := standardLubinTateRealUpperRamificationGroup_eq_natCeil
      (standardLocalField K) hπ n t (by omega) (by omega)
    rw [hc] at e
    rw [← standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup K hπ n,
      ← standardLubinTateRealUpperRamificationGroup_eq_localUpperRamificationGroup K hπ n]
    exact e

end UnitDistance.MixedTower.Local

