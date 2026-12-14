module

public import UnitDistance.MixedTower.Interface.Restriction
public import UnitDistance.MixedTower.Base.Labels.Interpretation
public import UnitDistance.Sqrt241.ProP.AbsoluteProPUnramified
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.FinitePlaceInertiaTransport
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Local.LocalUnramifiedH2Vanishing
public import UnitDistance.Upstream.Yamaguchi.SawinTotallyRealTowers.UnramifiedProPRelationRank.Global.ProfiniteIntegerFree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-!
# Actual Frobenius elements and topological generation outside S

Pass from the chosen absolute decomposition group to its quotient by
inertia, and use the dense integers in the profinite completion of ℤ.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Seven

open NumberField IsDedekindDomain ClassFieldTower.Martinet.Shafarevich
open ClassFormation LocalClassFieldTheory LocalFieldTheory
open ClassFieldTower.Cohomology.ProfiniteInteger
open UnitDistance.Sqrt241.ProP UnitDistance.MixedTower.Interface
open scoped NNReal ValuativeRel

variable {B : Type} [Field B] [NumberField B] (v : Place B)

def unramifiedEquiv :
    (finitePlaceAbsoluteDecompositionGroup B v ⧸ finitePlaceAbsoluteInertiaSubgroup B v) ≃ₜ*
      ZHatMul := by
  let vB := NumberField.HeightOneSpectrum.adicAbv B v
  let hv := NumberField.HeightOneSpectrum.isNonarchimedean_adicAbv B v
  let : Valued vB.Completion NNReal := finitePlaceCompletionValued vB hv
  let : ValuativeRel vB.Completion := finitePlaceCompletionValuativeRel vB hv
  let : IsNonarchimedeanLocalField vB.Completion :=
    finitePlaceNormCompletionIsNonarchimedeanLocalField B v
  exact (finitePlaceUnramifiedQuotientContinuousMulEquiv B v).trans
    (localUnramifiedQuotientContinuousMulEquiv vB.Completion)

def degree (g : Interface.Abs v) : ZHatMul :=
  unramifiedEquiv v (QuotientGroup.mk' _ (decomp v g))

theorem degree_surjective : Function.Surjective (degree v) :=
  (unramifiedEquiv v).surjective.comp
    ((QuotientGroup.mk'_surjective _).comp (decomp v).surjective)

def frob : Interface.Abs v := (degree_surjective v generator).choose

theorem degree_frob : degree v (frob v) = generator := (degree_surjective v generator).choose_spec

variable (hv : v ∉ S B)

def unramifiedQuot :
    (finitePlaceAbsoluteDecompositionGroup B v ⧸ finitePlaceAbsoluteInertiaSubgroup B v) →ₜ* Γ B := by
  let f := (absoluteToMaximalProPOutside B 2 (S B)).comp
    (finitePlaceAbsoluteDecompositionInclusion B v)
  have hker : finitePlaceAbsoluteInertiaSubgroup B v ≤ f.toMonoidHom.ker :=
    fun g hg => absoluteToMaximalProPOutside_inertia B 2 (S B) v hv ⟨g,hg⟩
  exact ProCGroups.QuotientGroup.liftₜ _ f hker

def unramifiedFactor : ZHatMul →ₜ* Γ B :=
  (unramifiedQuot v hv).comp
    ⟨(unramifiedEquiv v).symm.toMonoidHom,(unramifiedEquiv v).symm.continuous⟩

theorem unramifiedFactor_degree (g : Interface.Abs v) :
    unramifiedFactor v hv (degree v g) = Interface.restrict v g := by
  change unramifiedQuot v hv ((unramifiedEquiv v).symm
    (unramifiedEquiv v (QuotientGroup.mk' _ (decomp v g)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

theorem unramifiedFactor_generator :
    unramifiedFactor v hv generator = Interface.restrict v (frob v) := by
  rw [← degree_frob v,unramifiedFactor_degree]

include hv in
theorem frob_closure (g : Interface.Abs v) :
    Interface.restrict v g ∈ closure (Subgroup.zpowers (Interface.restrict v (frob v)) : Set (Γ B)) := by
  rw [← unramifiedFactor_degree v hv g,← unramifiedFactor_generator v hv]
  refine denseRange_integersMap.induction_on (degree v g) ?_ ?_
  · exact isClosed_closure.preimage (unramifiedFactor v hv).continuous
  · intro n
    apply subset_closure
    change unramifiedFactor v hv (integersMap (Multiplicative.ofAdd n.toAdd)) ∈
      Subgroup.zpowers _
    rw [integersMap_apply,map_zpow]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) _

end UnitDistance.MixedTower.Base.Seven
