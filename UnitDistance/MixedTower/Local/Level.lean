module

public import UnitDistance.MixedTower.Local.LubinTateUpper
public import UnitDistance.MixedTower.Local.LubinTateDescent
public import UnitDistance.MixedTower.Local.OcticData
public import UnitDistance.MixedTower.Local.UpperTower

@[expose] public section

/-!
# A finite abelian layer with exact reciprocity grades
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open LocalClassFieldTheory RamificationTheory.LocalField LubinTate

variable (K L T : Type) [Field K] [Field L] [Field T] [Algebra K L] [Algebra L T]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional L T] [IsAbelianGalois L T]

/-- The Lubin–Tate level over L used to build both inertia modules.
The primitive element provides a splitting over K. -/
structure Level (p : Lˣ) : Prop where
  primitive : ∃ P : PowerBasis L T, ∀ σ : Gal(L/K),
    (minpoly L P.gen).map σ.toRingHom = minpoly L P.gen
  uniformizer : abelianLocalArtinMonoidHom L T p = 1
  surj : Function.Surjective (unitArtin L T)
  ker : (unitArtin L T).ker = principalUnits L 5
  grades : ∀ n : ℕ, n ≤ 4 → localUpperRamificationGroup L T (↑(n+1 : ℕ)) =
    (principalUnits L (n+1)).map (unitArtin L T)
  upper : ∀ n : ℕ, n ≤ 4 → ∀ r : ℝ, (n : ℝ) < r →
    localUpperRamificationGroup L T r ≤ (principalUnits L (n+1)).map (unitArtin L T)

variable {K L T}

theorem level_exists (π : Kˣ)
    (hp : (ValuativeRel.valuation L).IsUniformizer (algebraMap K L (π:K))) :
    ∃ (E : IntermediateField L (SeparableClosure L)) (_ : FiniteDimensional L E)
      (_ : IsAbelianGalois L E), Level K L E (Units.map (algebraMap K L) π) := by
  let F := standardLocalField L
  let p : F.valuationSubring := ⟨algebraMap K L π,hp.val_lt_one.le⟩
  have h : F.valuation.IsUniformizer (p:L) := hp
  let E := standardLubinTateLevelField h 4
  let : FiniteDimensional L E := standardLubinTateLevelField_finiteDimensional h 4
  let : IsAbelianGalois L E := standardLubinTateLevelField_isAbelianGalois F h 4
  refine ⟨E,inferInstance,inferInstance,⟨⟨standardLubinTateLevelPowerBasis h 4,?_⟩,
    ?_,(level_unitArtin h 4).1,(level_unitArtin h 4).2,
    fun n hn => level_unitArtin_graded h 4 n hn,
    fun n hn _ hr => level_unitArtin_upper h 4 n hn hr⟩⟩
  · intro σ
    exact level_minpoly_fixed h σ (σ.commutes _) 4
  · rw [← MonoidHom.mem_ker,abelianLocalArtinMonoidHom_ker]
    have e : Units.map (algebraMap K L) π = standardLubinTateBaseUniformizerUnit h :=
      Units.ext rfl
    rw [e]
    exact standardLubinTateBaseUniformizerUnit_zpowers_le_normSubgroup h 4
      (Subgroup.mem_zpowers _)

theorem Level.kernel {p : Lˣ} (d : Level K L T p)
    (hp : (ValuativeRel.valuation L).IsUniformizer (p:L))
    {X : Type} [Group X] (χ : Lˣ →* X) (hz : χ p = 1)
    (hu : ∀ x ∈ principalUnits L 2, χ (integerUnitsToFieldUnits L x) = 1)
    {u : Lˣ} (h : abelianLocalArtinMonoidHom L T u = 1) : χ u = 1 := by
  let a : 𝒪[L] := ⟨p,hp.val_lt_one.le⟩
  have hval : valuationMap L (Additive.ofMul p⁻¹) = 1 := by
    change valuationMap L (-Additive.ofMul p) = 1
    have he : valuationMap L (Additive.ofMul p) = -1 :=
      valuationMap_uniformizerFieldUnit L a hp
    rw [map_neg,he,neg_neg]
  obtain ⟨x,hx⟩ := exists_integerUnit_mul_uniformizer_zpow L p⁻¹ hval u
  rw [← hx,map_mul,map_zpow,map_inv,d.uniformizer,inv_one,one_zpow,mul_one] at h
  have hm : x ∈ principalUnits L 5 := by rw [← d.ker]; exact h
  rw [← hx,map_mul,map_zpow,map_inv,hz,inv_one,one_zpow,mul_one]
  exact hu x (principalUnits_antitone L (by decide : 2 ≤ 5) hm)

variable [Algebra K T] [IsScalarTower K L T] [FiniteDimensional K L]
    [FiniteDimensional K T] [IsGalois K L] {p : Lˣ} (d : Level K L T p)
include d

theorem Level.galois : IsGalois K T := by
  obtain ⟨P,hP⟩ := d.primitive
  exact galois_of_minpoly_fixed P hP

omit [FiniteDimensional K L] in
theorem Level.split (σ : Gal(L/K)) (hσ : σ^8 = 1) :
    ∃ f : Gal(T/K), res K L T f = σ ∧ f^8 = 1 := by
  obtain ⟨P,hP⟩ := d.primitive
  obtain ⟨τ,hτ,hx⟩ := lift_of_minpoly_fixed P σ (hP σ)
  exact ⟨τ,hτ,power_lift P hτ hx hσ⟩

end UnitDistance.MixedTower.Local

