module

public import UnitDistance.MixedTower.Local.Assembly
public import UnitDistance.MixedTower.Local.OcticField

@[expose] public section

/-!
# The compositum over the canonical octic field
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory IntermediateField RamificationTheory.LocalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] [UniformSpace L] [IsNonarchimedeanLocalField L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {π : K} {D : Dyadic K π} (d : OcticData L D)

include d

set_option maxHeartbeats 800000 in
theorem OcticData.compositum_with_depth {Ω : Type} [Field Ω] [Algebra L Ω]
    (T R : IntermediateField L Ω) [FiniteDimensional L T] [FiniteDimensional L R]
    [IsAbelianGalois L T] [IsGalois L R]
    (l : Level K L T (Units.map (algebraMap K L) D.uf))
    (h : QLayer K L R (Units.map (algebraMap K L) D.uf)) (Q : Bool) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)),
      LocalBounds K E Q ∧
        ((∀ σ : Gal(R/L), σ^2 ∈ localUpperRamificationGroup L R (3/2)) → Deep K E Q P.a P.f) ∧ Letters D P.a P.b P.c P.f := by
  let : Algebra K Ω := ((algebraMap L Ω).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K T := FiniteDimensional.trans K L T
  let : FiniteDimensional K R := FiniteDimensional.trans K L R
  let : IsGalois K T := l.galois
  let : IsGalois K R := h.galois
  let N := T ⊔ R
  let : Algebra T N := (inclusion (show T ≤ N from le_sup_left)).toRingHom.toAlgebra
  let : Algebra R N := (inclusion (show R ≤ N from le_sup_right)).toRingHom.toAlgebra
  let : IsScalarTower L T N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K T N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower L R N := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K R N := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional L N := by unfold N; infer_instance
  let : FiniteDimensional K N := FiniteDimensional.trans K L N
  let : Normal K (T.restrictScalars K) := inferInstanceAs (Normal K T)
  let : Normal K (R.restrictScalars K) := inferInstanceAs (Normal K R)
  let : Normal K N := by
    change Normal K (N.restrictScalars K)
    unfold N
    rw [← restrictScalars_sup]
    infer_instance
  let : IsGalois K N := ⟨⟩
  let : IsGalois L N := IsGalois.tower_top_of_isGalois K L N
  obtain ⟨E,hf,hg,P,hb,hd,hs⟩ := d.assemble_with_depth (N := N) l h Q
  exact ⟨E,inferInstance,inferInstance,hf,hg,P,hb,hd,hs⟩

theorem OcticData.compositum {Ω : Type} [Field Ω] [Algebra L Ω]
    (T R : IntermediateField L Ω) [FiniteDimensional L T] [FiniteDimensional L R]
    [IsAbelianGalois L T] [IsGalois L R]
    (l : Level K L T (Units.map (algebraMap K L) D.uf))
    (h : QLayer K L R (Units.map (algebraMap K L) D.uf)) (Q : Bool) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)),
      LocalBounds K E Q ∧ Letters D P.a P.b P.c P.f := by
  obtain ⟨E,H,A,hf,hg,P,hb,_,hs⟩ := d.compositum_with_depth T R l h Q
  exact ⟨E,H,A,hf,hg,P,hb,hs⟩

theorem OcticData.realize_with_depth (Q : Bool) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)),
      LocalBounds K E Q ∧ Deep K E Q P.a P.f ∧ Letters D P.a P.b P.c P.f := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨T,ht,htg,l⟩ := level_exists D.uf d.uniformizer
  obtain ⟨R,hr,hrg,⟨h⟩,hR⟩ := qLayer_exists_with_depth D.uf d.uniformizer d.two d.residue
  obtain ⟨E,H,A,hf,hg,P,hb,hd,hs⟩ := d.compositum_with_depth T R l h Q
  exact ⟨E,H,A,hf,hg,P,hb,hd hR,hs⟩

theorem OcticData.realize (Q : Bool) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra K E) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)),
      LocalBounds K E Q ∧ Letters D P.a P.b P.c P.f := by
  obtain ⟨E,H,A,hf,hg,P,hb,_,hs⟩ := d.realize_with_depth Q
  exact ⟨E,H,A,hf,hg,P,hb,hs⟩

end UnitDistance.MixedTower.Local

