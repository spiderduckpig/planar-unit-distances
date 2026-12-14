module

public import UnitDistance.MixedTower.Local.FiniteSymbol
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.FixedFieldIntrinsicReciprocity.NormRestriction

@[expose] public section

/-!
# Norm naturality of lifts in a nonabelian tower
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory IntermediateField

variable (K : Type) {L E : Type} [Field K] [Field L] [Field E]
    [Algebra K L] [Algebra L E] [Algebra K E] [IsScalarTower K L E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional K L] [FiniteDimensional L E] [FiniteDimensional K E]
    [IsAbelianGalois K L] [IsGalois K E] [IsGalois L E]

theorem IsSymbol.norm {σ : Gal(E/L)} {u : Lˣ} (h : IsSymbol L E σ u) :
    IsSymbol K E (inc K L E σ) (normUnits K L u) := by
  let T := abField K E
  let j : L →+* T := (algebraMap L E).codRestrict T (abField_algebra K E L)
  let : Algebra L T := j.toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq fun x =>
    Subtype.ext (IsScalarTower.algebraMap_apply K L E x)
  let : IsScalarTower L T E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional L T := FiniteDimensional.left L T E
  let : IsAbelianGalois L T := IsAbelianGalois.tower_top K L T
  rw [isSymbol_iff_abField, res_inc K L E T, (h.restrict T).abelian]
  have hh := DFunLike.congr_fun (abelianLocalArtinMonoidHom_norm_restriction K L T T) u
  refine Eq.trans ?_ hh
  exact (show ∀ g : Gal(T/K), g = res K T T g from fun g => by
    ext x
    simpa using (g.restrictNormal_commutes T x).symm) _

end UnitDistance.MixedTower.Local

