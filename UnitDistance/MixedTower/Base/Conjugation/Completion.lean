module

public import UnitDistance.MixedTower.Base.Labels.Completion
public import UnitDistance.MixedTower.Base.Conjugation.Absolute
public import UnitDistance.RelativeCompletionContinuity
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.SUnit.GaloisAction

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# Extending conjugation between paired completions

The uniform extension follows `RelativeCompletionExtension`. The valuation
identity holds for arbitrary base automorphisms using the Galois action
on finite places.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Data
open WithZero NumberField IsDedekindDomain UnitDistance.RelativeCompletion
open scoped Pointwise

variable {B : Type} [Field B] [NumberField B] (D : Data B) (v w : Place B)
  (hw : D.j • v.asIdeal = w.asIdeal)

include hw in
theorem j_valuation (x : B) : w.valuation B (D.j x) = v.valuation B x := by
  have h : finitePlaceEquiv ℚ B D.j v = w := by
    apply HeightOneSpectrum.ext
    rw [finitePlaceEquiv_asIdeal,← hw,Ideal.pointwise_smul_def]
    rfl
  rw [← h]
  exact valuation_finitePlaceEquiv ℚ B D.j v x

def valuedJ : WithVal (v.valuation B) ≃+* WithVal (w.valuation B) :=
  WithVal.congr (v.valuation B) (w.valuation B) D.j.toRingEquiv

include hw

theorem valuedJ_continuous : Continuous (D.valuedJ v w) := by
  apply continuous_of_valuation_preserving (D.valuedJ v w).toRingHom
  · exact (v.valuation_surjective B).comp (WithVal.equiv (v.valuation B)).surjective
  · exact fun x => D.j_valuation v w hw (WithVal.equiv _ x)

theorem valuedJ_symm_continuous : Continuous (D.valuedJ v w).symm := by
  apply continuous_of_valuation_preserving (D.valuedJ v w).symm.toRingHom
  · exact (w.valuation_surjective B).comp (WithVal.equiv (w.valuation B)).surjective
  · intro x
    change v.valuation B (D.j.symm (WithVal.equiv _ x)) = w.valuation B (WithVal.equiv _ x)
    simpa only [AlgEquiv.apply_symm_apply] using
      (D.j_valuation v w hw (D.j.symm (WithVal.equiv _ x))).symm

local instance valuedCopyTopologicalRing (q : Place B) :
    IsTopologicalRing (WithVal (q.valuation B)) :=
  Valued.instIsTopologicalRing (Γ₀ := ℤᵐ⁰)

local instance completedCopyTopologicalRing (q : Place B) :
    IsTopologicalRing (UniformSpace.Completion (WithVal (q.valuation B))) :=
  UniformSpace.Completion.topologicalRing

def localJ : completion v ≃+* completion w :=
  (HeightOneSpectrum.adicCompletion.equiv B v).trans
    ((UniformSpace.Completion.mapRingEquiv (D.valuedJ v w)
      (D.valuedJ_continuous v w hw) (D.valuedJ_symm_continuous v w hw)).trans
      (HeightOneSpectrum.adicCompletion.equiv B w).symm)

theorem localJ_base (x : B) :
    D.localJ v w hw (algebraMap B _ x) = algebraMap B _ (D.j x) := by
  let y := (WithVal.equiv (v.valuation B)).symm x
  exact congrArg (HeightOneSpectrum.adicCompletion.ofCompletion (K:=B) (v:=w))
    (UniformSpace.Completion.mapRingHom_coe (D.valuedJ_continuous v w hw) y)

theorem localJ_continuous : Continuous (D.localJ v w hw) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion B w).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion B v))

theorem localJ_symm_continuous : Continuous (D.localJ v w hw).symm :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion B v).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion B w))

def localClosureJ : AlgebraicClosure (completion v) ≃+* AlgebraicClosure (completion w) :=
  IsAlgClosure.equivOfEquiv _ _ (D.localJ v w hw)

theorem localClosureJ_base (x : completion v) :
    D.localClosureJ v w hw (algebraMap (completion v) _ x) =
      algebraMap (completion w) _ (D.localJ v w hw x) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ _

end UnitDistance.MixedTower.Base.Data
