module

public import UnitDistance.MixedTower.Local.Conjugation
public import UnitDistance.LocalArtinRestriction
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.NormResidue

@[expose] public section

/-!
# Finite lifts of reciprocity classes

Restriction and reduction to the maximal abelian subextension.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory IntermediateField

variable (K E : Type) [Field K] [Field E] [Algebra K E]

abbrev abField := fixedField (commutator Gal(E/K))

section
variable [FiniteDimensional K E] [IsGalois K E]

def abEquiv : Abelianization Gal(E/K) ≃* Gal(abField K E/K) :=
  IsGalois.normalAutEquivQuotient (commutator Gal(E/K))

instance abField_abelian : IsAbelianGalois K (abField K E) where
  is_comm.comm x y := (abEquiv K E).symm.injective (by rw [map_mul,map_mul,mul_comm])

omit [FiniteDimensional K E] [IsGalois K E] in
theorem abField_algebra (L : Type) [Field L] [Algebra K L] [Algebra L E]
    [IsScalarTower K L E] [IsAbelianGalois K L] (x : L) :
    algebraMap L E x ∈ abField K E := by
  intro σ
  have he : res K L E σ.val = 1 := Abelianization.commutator_subset_ker (res K L E) σ.property
  exact (σ.val.restrictNormal_commutes L x).symm.trans
    (congrArg (algebraMap L E) (DFunLike.congr_fun he x))

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

def IsSymbol (σ : Gal(E/K)) (u : Kˣ) : Prop :=
  Abelianization.of σ = localArtinMonoidHom K E u

theorem exists_symbol (u : Kˣ) : ∃ σ, IsSymbol K E σ u :=
  QuotientGroup.mk'_surjective (commutator Gal(E/K)) (localArtinMonoidHom K E u)

variable {K E} {σ : Gal(E/K)} {u : Kˣ}

theorem IsSymbol.restrict (h : IsSymbol K E σ u) (T : Type) [Field T]
    [Algebra K T] [Algebra T E] [IsScalarTower K T E] [FiniteDimensional K T]
    [IsGalois K T] : IsSymbol K T (res K T E σ) u := by
  unfold IsSymbol
  rw [← ArithmeticProP.localArtinMonoidHom_abelianized_restrict_tower K T E, ← h]
  rfl

end

section
variable {K E} [FiniteDimensional K E] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {σ : Gal(E/K)} {u : Kˣ}

theorem isSymbol_abelian [IsAbelianGalois K E] :
    IsSymbol K E σ u ↔ σ = abelianLocalArtinMonoidHom K E u := by
  let e := Abelianization.equivOfComm (H := Gal(E/K))
  change e σ = localArtinMonoidHom K E u ↔ σ = e.symm (localArtinMonoidHom K E u)
  exact e.eq_symm_apply.symm

theorem IsSymbol.abelian [IsAbelianGalois K E] (h : IsSymbol K E σ u) :
    σ = abelianLocalArtinMonoidHom K E u := isSymbol_abelian.mp h

end

variable {K E} [FiniteDimensional K E] [IsGalois K E] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {σ : Gal(E/K)} {u : Kˣ}

theorem isSymbol_iff_abField :
    IsSymbol K E σ u ↔
      res K (abField K E) E σ = abelianLocalArtinMonoidHom K (abField K E) u := by
  constructor
  · exact fun h => (h.restrict _).abelian
  · intro h
    obtain ⟨τ,hτ⟩ := exists_symbol K E u
    unfold IsSymbol
    rw [← hτ]
    apply (abEquiv K E).injective
    exact h.trans (hτ.restrict _).abelian.symm

end UnitDistance.MixedTower.Local

