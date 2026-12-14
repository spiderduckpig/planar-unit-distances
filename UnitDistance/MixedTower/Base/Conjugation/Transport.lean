module

public import UnitDistance.MixedTower.Base.Conjugation.Completion
public import UnitDistance.MixedTower.Interface.Restriction
public import UnitDistance.MixedTower.Local.ArtinTransport

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-!
# Conjugation and the chosen decomposition homomorphisms

The embeddings into the two local closures may have been selected
independently. Their discrepancy is a single global Galois element
for the entire paired local group.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open NumberField UnitDistance.MixedTower.Interface
open scoped Pointwise

variable {B : Type} [Field B] [NumberField B]

structure Transport (D : Data B) (v w : Place B) where
  localMap : completion v ≃+* completion w
  localMap_base : ∀ x : B, localMap (algebraMap B _ x) = algebraMap B _ (D.j x)
  continuous : Continuous localMap
  continuous_symm : Continuous localMap.symm
  extend : AlgebraicClosure (completion v) ≃+* AlgebraicClosure (completion w)
  extend_base : ∀ x : completion v, extend (algebraMap (completion v) _ x) =
    algebraMap (completion w) _ (localMap x)
  aut : Abs v ≃ₜ* Abs w
  aut_apply : ∀ (g : Abs v) x, aut g (extend x) = extend (g x)
  adjust : Γ B
  embed_apply : ∀ x : Omega B,
    extend (embed v x) = embed w (adjust⁻¹ (D.JΩ x))

namespace Transport
variable {D : Data B} {v w : Place B} (T : Transport D v w)

theorem restrict (g : Abs v) :
    D.σ (Interface.restrict v g) = T.adjust * Interface.restrict w (T.aut g) * T.adjust⁻¹ := by
  apply AlgEquiv.ext
  intro x
  obtain ⟨y,rfl⟩ := D.JΩ.surjective x
  rw [D.σ_JΩ,AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  apply T.adjust.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply Subtype.ext
  apply (embed w).injective
  change embed w (T.adjust⁻¹ (D.JΩ _)) = _
  rw [← T.embed_apply,← restrict_action w (T.aut g),← T.embed_apply,T.aut_apply,restrict_action]

theorem artin {g : Abs v} {u : (completion v)ˣ} (h : Local.HasArtin _ g u) :
    Local.HasArtin _ (T.aut g) (Units.map T.localMap.toMonoidHom u) :=
  h.transport_continuous T.localMap T.extend T.extend_base
    T.continuous T.continuous_symm (T.aut g) (T.aut_apply g)

end Transport

namespace Conjugation

theorem compare {K E L : Type} [Field K] [Field E] [Field L] [Algebra K E]
    [Normal K E] (f g : E →+* L)
    (h : ∀ x : K, f (algebraMap K E x) = g (algebraMap K E x)) :
    ∃ γ : Gal(E/K), ∀ x : E, f (γ x) = g x := by
  let : Algebra K L := (f.comp (algebraMap K E)).toAlgebra
  let : Algebra E L := f.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let g' : E →ₐ[K] L := { g with commutes' := fun r => (h r).symm }
  exact ⟨AlgHom.restrictNormal' g' E,fun x => AlgHom.restrictNormal_commutes g' E x⟩

end Conjugation

namespace Data
variable (D : Data B) (v w : Place B) (hw : D.j • v.asIdeal = w.asIdeal)

theorem exists_adjust :
    ∃ γ : Γ B, ∀ x : Omega B,
      D.localClosureJ v w hw (embed v x) = embed w (γ⁻¹ (D.JΩ x)) := by
  let f := (embed w).comp (Omega B).val.toRingHom
  let g := (D.localClosureJ v w hw).toRingHom.comp
    ((embed v).comp ((Omega B).val.toRingHom.comp D.JΩ.toRingHom))
  have h (x : B) : f (algebraMap B _ x) = g (algebraMap B _ x) := by
    change embed w (algebraMap B (AlgebraicClosure B) x) =
      D.localClosureJ v w hw (embed v (D.J (algebraMap B _ x)))
    rw [embed_base,D.J_base,embed_base,D.localClosureJ_base,D.localJ_base]
    have hj : D.j (D.j x) = x := by
      change (D.j * D.j) x = x
      rw [← sq,D.j_sq]
      rfl
    rw [hj]
  obtain ⟨γ,hγ⟩ := Conjugation.compare f g h
  refine ⟨γ⁻¹,fun x => ?_⟩
  rw [inv_inv]
  have ha := hγ (D.JΩ x)
  change embed w (γ (D.JΩ x)) =
    D.localClosureJ v w hw (embed v (D.JΩ (D.JΩ x))) at ha
  rw [D.JΩ_sq] at ha
  exact ha.symm

def transport : Transport D v w where
  localMap := D.localJ v w hw
  localMap_base := D.localJ_base v w hw
  continuous := D.localJ_continuous v w hw
  continuous_symm := D.localJ_symm_continuous v w hw
  extend := D.localClosureJ v w hw
  extend_base := D.localClosureJ_base v w hw
  aut := semilinearEquiv _ _ (D.localClosureJ_base v w hw)
  aut_apply g x := LocalClassFieldTheory.semilinearGaloisGroupCongr_apply_equiv
    _ _ _ _ _ _ (D.localClosureJ_base v w hw) g x
  adjust := (D.exists_adjust v w hw).choose
  embed_apply := (D.exists_adjust v w hw).choose_spec

end Data
end UnitDistance.MixedTower.Base
