module

public import UnitDistance.MixedTower.Layers.Transport
public import UnitDistance.MixedTower.Interface.Restriction
public import UnitDistance.MixedTower.Selective.Depth.Congruence
public import UnitDistance.MixedTower.Local.Deep

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Matching a finite completion with the chosen global embedding

Normality supplies a global change of embedding. Conjugating the
prime by that automorphism transports both its stabilizer and the
congruence on integers.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open Layers LocalFieldTheory RamificationTheory.LocalField
open HilbertRamification AlgebraicNumberTheory.Valuations
open scoped Pointwise commutatorElement
open scoped UnitDistance.MixedTower.Layers.Localization

theorem align {B K M : Type} [Field B] [Field K] [Field M] [Algebra B K] [Normal B K]
    (i j : K →+* M) (he : ∀ x, i (algebraMap B K x) = j (algebraMap B K x)) :
    ∃ c : Gal(K/B), ∀ x, i x = j (c x) := by
  let : Algebra B M := (i.comp (algebraMap B K)).toAlgebra
  let a : K →ₐ[B] M := ⟨i,fun _ => rfl⟩
  let b : K →ₐ[B] M := ⟨j,fun x => (he x).symm⟩
  have h : a.fieldRange = b.fieldRange :=
    SetLike.coe_injective (normal_range (k := B) i j he)
  let r := IntermediateField.equivOfEq h
  refine ⟨a.equivFieldRange.trans (r.trans b.equivFieldRange.symm),?_⟩
  intro x
  exact congrArg Subtype.val (b.equivFieldRange.apply_symm_apply (r (a.equivFieldRange x))).symm

theorem transport_aut {F E L A : Type} [Field F] [Field E] [Field L] [Field A]
    [Algebra F E] [Algebra L A] [FiniteDimensional F E] [FiniteDimensional L A]
    [IsGalois F E] [IsGalois L A] [ValuativeRel F] [ValuativeRel L]
    [TopologicalSpace F] [TopologicalSpace L]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField L]
    (σ : F ≃+* L) (τ : E ≃+* A)
    (he : ∀ x, τ (algebraMap F E x) = algebraMap L A (σ x))
    (hv : ∀ x, ValuativeRel.valuation F x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1) :
    ∃ p : Gal(A/L) ≃* Gal(E/F), (∀ g x, τ (p g x) = g (τ x)) ∧
      ∀ t, (localUpperRamificationGroup L A t).map p.toMonoidHom =
        localUpperRamificationGroup F E t := by
  let : Algebra F A := ((algebraMap L A).comp σ.toRingHom).toAlgebra
  let e : E ≃ₐ[F] A := { τ with commutes' := he }
  let : FiniteDimensional F A := Module.Finite.equiv e.toLinearEquiv
  let : IsGalois F A := IsGalois.of_algEquiv e
  let u := AlgEquiv.autCongr e
  let v := galoisGroupEquivOfBaseRingEquiv F L A σ (fun _ => rfl)
  let p := u.trans v
  refine ⟨p.symm,?_,?_⟩
  · intro g x
    change τ (τ.symm (g (τ x))) = _
    exact τ.apply_symm_apply _
  intro t
  have h : (localUpperRamificationGroup F E t).map p.toMonoidHom =
      localUpperRamificationGroup L A t := by
    change (localUpperRamificationGroup F E t).map (v.toMonoidHom.comp u.toMonoidHom) = _
    rw [← Subgroup.map_map, localUpperRamificationGroup_map_autCongr F E A e]
    exact localUpperRamificationGroup_map_baseRingEquiv F L A σ (fun _ => rfl) hv t
  rw [← h,Subgroup.map_map]
  have heq : p.symm.toMonoidHom.comp p.toMonoidHom = MonoidHom.id _ :=
    MonoidHom.ext fun x => p.symm_apply_apply x
  rw [heq,Subgroup.map_id]

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Algebra B K] [IsGalois B K] {v : Place B}

theorem conjugate_prime (P : PrimeFiber B K v) (c : Gal(K/B)) :
    ∃ Q : PrimeFiber B K v, Q.1.asIdeal = c • P.1.asIdeal := by
  let : P.1.asIdeal.IsPrime := P.1.isPrime
  let : P.1.asIdeal.LiesOver v.asIdeal := primeFiber_liesOver B K v P
  let J := c • P.1.asIdeal
  have h : J.LiesOver v.asIdeal := inferInstance
  exact ⟨⟨⟨J,inferInstance,Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot J⟩,
    HeightOneSpectrum.ext h.over.symm⟩,rfl⟩

omit [NumberField B] [NumberField K] [IsGalois B K] in
theorem conjugate_mem (I : Ideal (𝓞 K)) (c g : Gal(K/B)) (n : ℕ)
    (h : ∀ x : 𝓞 K, g • x - x ∈ I^n) (x : 𝓞 K) :
    (c*g*c⁻¹) • x - x ∈ (c • I)^n := by
  rw [Ideal.pointwise_smul_def,← Ideal.map_pow,← Ideal.pointwise_smul_def]
  have hh := (Ideal.smul_mem_pointwise_smul_iff (a := c)).mpr (h (c⁻¹ • x))
  rw [smul_sub,smul_inv_smul] at hh
  rw [mul_smul,mul_smul]
  exact hh

open ClassFieldTower.Martinet.Shafarevich
open Interface

variable (v : Base.Place B) (j : K →ₐ[B] Base.Omega B)

abbrev adjoined := Adjoined.field v ((Base.Omega B).val.comp j)

local notation "F" => ChosenFinitePlaceBaseCompletion v
local notation "L" => Base.completion v
local notation "A" => adjoined v j
local notation "Ω" => AlgebraicClosure (Base.completion v)

local instance fin : FiniteDimensional L A := Adjoined.finite v _
local instance gal : IsGalois L A := Adjoined.galois v _

section
variable (w : Above K v)
local notation "C" => Completed v w
local instance sepC : Algebra.IsSeparable F C := (Localization.galois v w).to_isSeparable

set_option quotPrecheck false
local notation "τ" => Adjoined.equiv v w (AlgHom.comp (Base.Omega B).val j)

set_option quotPrecheck true
theorem choose_embedding :
    ∃ c : Gal(K/B), ∀ x, (τ (Localization.embed v w x) : Ω) = Interface.embed v (j (c x)) := by
  let i : K →+* Ω := (A).val.toRingHom.comp
    ((τ).toRingHom.comp (Localization.embed v w))
  let t : K →+* Ω := (Interface.embed v).comp ((Base.Omega B).val.comp j).toRingHom
  apply align (B := B) i t
  intro x
  have hz : Localization.embed v w (algebraMap B K x) =
      algebraMap F C (algebraMap B F x) :=
    AbsoluteValue.toAlgebraicLocalization_algebraMap (HeightOneSpectrum.adicAbv B v) w.1 w.2 x
  change (τ (Localization.embed v w (algebraMap B K x)) : Ω) =
    Interface.embed v (j (algebraMap B K x))
  rw [hz,Adjoined.equiv_algebraMap,j.commutes]
  change algebraMap L Ω (relativeFinitePlaceCompletionAlgEquiv v (algebraMap B F x)) =
    Interface.embed v (algebraMap B _ x)
  rw [Interface.embed_base,(relativeFinitePlaceCompletionAlgEquiv v).commutes]

theorem choose_action (ρ : Abs v →* Gal(K/B))
    (hρ : ∀ g x, Interface.restrict v g (j x) = j (ρ g x)) :
    ∃ (c : Gal(K/B)) (p : Gal(A/L) ≃* Gal(C/F)),
      (∀ t, (localUpperRamificationGroup L A t).map p.toMonoidHom =
        localUpperRamificationGroup F C t) ∧
      ∀ g, ρ g = c * Localization.restrict v w (p (AlgEquiv.restrictNormalHom A g)) * c⁻¹ := by
  let : FiniteDimensional F C := Localization.finite v w
  let : IsGalois F C := Localization.galois v w
  obtain ⟨c,hc⟩ := choose_embedding v j w
  obtain ⟨p,hp,ht⟩ := transport_aut (relativeFinitePlaceCompletionRingEquiv v)
    (τ) (Adjoined.equiv_algebraMap v w _) (Adjoined.valuation_le v)
  refine ⟨c,p,ht,?_⟩
  intro g
  apply (eq_mul_inv_iff_mul_eq).mpr
  apply AlgEquiv.ext
  intro x
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply]
  apply j.injective
  apply Subtype.ext
  apply (Interface.embed v).injective
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← hρ,← Interface.restrict_action,← hc,← hc,Localization.restrict_commutes,hp]
  exact (g.restrictNormal_commutes A _).symm

end

theorem attach (ρ : Abs v →* Gal(K/B))
    (hρ : ∀ g x, Interface.restrict v g (j x) = j (ρ g x)) :
    ∃ P : PrimeFiber B K v, ρ.range = MulAction.stabilizer Gal(K/B) P.1.asIdeal ∧
      ∀ a f : Abs v, Local.LocalBounds L A true →
        Local.Deep L A true (AlgEquiv.restrictNormalHom A a) (AlgEquiv.restrictNormalHom A f) →
        ∀ x : 𝓞 K, ρ (⁅f,a⁆^2) • x - x ∈ P.1.asIdeal ^ 10 := by
  let w : Above K v := chosenFinitePlaceExtension v
  let : Algebra.IsSeparable F (Completed v w) := (Localization.galois v w).to_isSeparable
  let : FiniteDimensional F (Completed v w) := Localization.finite v w
  let : IsGalois F (Completed v w) := Localization.galois v w
  let r : Abs v →* Gal(A/L) := AlgEquiv.restrictNormalHom A
  have hr : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective Ω
  obtain ⟨c,p,hp,hc⟩ := choose_action v j w ρ hρ
  obtain ⟨P,hP⟩ := conjugate_prime (Localization.prime v w) c
  refine ⟨P,?_,?_⟩
  · rw [hP,MulAction.stabilizer_smul_eq_stabilizer_map_conj]
    ext g
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨Localization.restrict v w (p (r y)),?_,(hc y).symm⟩
      rw [show (Localization.prime v w).1 = finitePlaceExtensionCentre v w from rfl,
        ← Localization.stabilizer]
      exact ((decompositionGroupEquivAlgebraicLocalizationAut (HeightOneSpectrum.adicAbv B v)
        (RayClass.adicAbv_isNontrivial v) w).symm (p (r y))).property
    · rintro ⟨g,hg,rfl⟩
      obtain ⟨u,rfl⟩ := Localization.restrict_cover v w g hg
      obtain ⟨z,rfl⟩ := p.surjective u
      obtain ⟨y,rfl⟩ := hr z
      exact ⟨y,hc y⟩
  · intro a f b d x
    rw [hP,hc]
    apply conjugate_mem
    apply congruent
    change p (r (⁅f,a⁆ ^ 2)) ∈ _
    rw [map_pow,map_commutatorElement,map_pow,map_commutatorElement]
    exact (d.transfer p hp).lower (b.transfer p hp)

end UnitDistance.MixedTower.Selective.Depth

