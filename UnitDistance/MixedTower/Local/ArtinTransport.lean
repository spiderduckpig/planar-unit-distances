module

public import UnitDistance.MixedTower.Local.FiniteSymbol
public import UnitDistance.MixedTower.Local.Artin
public import UnitDistance.MixedTower.Local.Bounds
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality

@[expose] public section

/-!
# Transport of absolute Artin lifts to conjugate dyadic places
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory IntermediateField

variable {K L : Type} [Field K] [Field L] [ValuativeRel K] [ValuativeRel L]
  [TopologicalSpace K] [TopologicalSpace L]
  [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L]
  {α : Gal(AlgebraicClosure K/K)} {u : Kˣ}

theorem HasArtin.abelian_transport (ha : HasArtin K α u) (σ : K ≃+* L)
    (hv : ∀ x, ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1)
    (T : Type) [Field T] [Algebra L T] [FiniteDimensional L T] [IsAbelianGalois L T]
    (j : T →+* AlgebraicClosure K)
    (hj : ∀ x : K, j (algebraMap L T (σ x)) = algebraMap K (AlgebraicClosure K) x)
    (g : Gal(T/L)) (hg : ∀ x, j (g x) = α (j x)) :
    g = abelianLocalArtinMonoidHom L T (Units.map σ.toMonoidHom u) := by
  let : Algebra K L := σ.toRingHom.toAlgebra
  let : Algebra K T := ((algebraMap L T).comp σ.toRingHom).toAlgebra
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_eq' rfl
  let e0 : K ≃ₐ[K] L := { σ with commutes' := fun _ => rfl }
  let : FiniteDimensional K L := Module.Finite.equiv e0.toLinearEquiv
  let : FiniteDimensional K T := FiniteDimensional.trans K L T
  let i : T →ₐ[K] AlgebraicClosure K := { j with commutes' := hj }
  let E := i.fieldRange
  let e : T ≃ₐ[K] E := i.equivFieldRange
  let : FiniteDimensional K E := Module.Finite.equiv e.toLinearEquiv
  have he (x : K) : e.symm (algebraMap K E x) = algebraMap L T (σ x) := e.symm.commutes x
  let : IsGalois K E := IsGalois.of_equiv_equiv (f := σ.symm) (g := e.toRingEquiv)
    (by
      apply RingHom.ext
      intro x
      change algebraMap K E (σ.symm x) = e (algebraMap L T x)
      rw [← e.symm_apply_eq, he, σ.apply_symm_apply])
  let ρ := semilinearGaloisGroupCongr K L E T σ e.symm.toRingEquiv he
  let : IsAbelianGalois K E := { is_comm.comm x y := ρ.injective (by rw [map_mul,map_mul,mul_comm]) }
  have hρ : ρ (AlgEquiv.restrictNormalHom E α) = g := by
    ext x
    apply j.injective
    rw [hg]
    change j (e.symm (AlgEquiv.restrictNormalHom E α (e x))) = α (j x)
    have he' (a : E) : j (e.symm a) = a.val :=
      congrArg Subtype.val (e.apply_symm_apply a)
    rw [he']
    exact AlgEquiv.restrictNormalHom_apply E α (e x)
  have hcompat : SemilinearValuationCompatible K L σ :=
    ⟨_root_.Valuation.isEquiv_iff_val_le_one.mpr (fun {x} => hv x)⟩
  have hres : IsSymbol K E (AlgEquiv.restrictNormalHom E α) u := ha E
  rw [← hρ,hres.abelian]
  exact abelianLocalArtinMonoidHom_semilinear_conjugation_apply K L E T σ
    e.symm.toRingEquiv he hcompat u

theorem HasArtin.transport (ha : HasArtin K α u)
    (σ : K ≃+* L) (τ : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (he : ∀ x, τ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (σ x))
    (hv : ∀ x, ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1)
    (β : Gal(AlgebraicClosure L/L)) (hβ : ∀ x, β (τ x) = τ (α x)) :
    HasArtin L β (Units.map σ.toMonoidHom u) := by
  intro F _ _
  let T := abField L F
  let j := τ.symm.toRingHom.comp
    ((algebraMap F (AlgebraicClosure L)).comp (algebraMap T F))
  apply isSymbol_iff_abField.mpr
  apply ha.abelian_transport σ hv T j
  · intro x
    change τ.symm (algebraMap F (AlgebraicClosure L) (algebraMap L F (σ x))) = _
    rw [← IsScalarTower.algebraMap_apply, ← he, τ.symm_apply_apply]
  · intro x
    let γ := res L F (AlgebraicClosure L) β
    change τ.symm (algebraMap F (AlgebraicClosure L) (algebraMap T F
      (γ.restrictNormal T x))) = α (τ.symm (algebraMap F (AlgebraicClosure L)
        (algebraMap T F x)))
    rw [γ.restrictNormal_commutes]
    change τ.symm (algebraMap F (AlgebraicClosure L) (β.restrictNormal F _)) = _
    rw [β.restrictNormal_commutes, τ.symm_apply_eq, ← hβ, τ.apply_symm_apply]

theorem HasArtin.transport_continuous (ha : HasArtin K α u)
    (σ : K ≃+* L) (τ : AlgebraicClosure K ≃+* AlgebraicClosure L)
    (he : ∀ x, τ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap L (AlgebraicClosure L) (σ x))
    (hc : Continuous σ) (hs : Continuous σ.symm)
    (β : Gal(AlgebraicClosure L/L)) (hβ : ∀ x, β (τ x) = τ (α x)) :
    HasArtin L β (Units.map σ.toMonoidHom u) :=
  ha.transport σ τ he (valuation_le_one_iff_of_continuous σ hc hs) β hβ

end UnitDistance.MixedTower.Local

