module

public import UnitDistance.MixedTower.Layers.Transport
public import UnitDistance.MixedTower.Layers.Vier
public import UnitDistance.LocalAdicResidue
public import UnitDistance.MixedTower.Base.Elementary

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open UnitDistance.Sqrt241.ProP ClassFieldTower.Sawin
open HilbertRamification AlgebraicNumberTheory.Valuations
open ClassFieldTower.Martinet.Shafarevich
open RamificationTheory.LocalField
open scoped UnitDistance.MixedTower.Layers.Localization

namespace Adjoined

variable [IsGalois B K] (v : Place B) (j : K →ₐ[B] AlgebraicClosure B)

theorem outside (hj : ∀ x, j x ∈ Base.Omega B) :
    IsUnramifiedAtFinitePlacesOutside B K (Base.S B) := by
  let e := j.equivFieldRange
  let : FiniteDimensional B j.fieldRange := e.toLinearEquiv.finiteDimensional
  let : IsGalois B j.fieldRange := IsGalois.of_algEquiv e
  let : NumberField j.fieldRange := NumberField.of_module_finite B _
  let T : FiniteGaloisIntermediateField B (AlgebraicClosure B) :=
    { toIntermediateField := j.fieldRange }
  have h : T.toIntermediateField ≤ Base.Omega B := by
    rintro _ ⟨x,rfl⟩
    exact hj x
  exact IsUnramifiedAtFinitePlacesOutside.congrTop e.symm
    ((isAdmissibleFiniteLayer_iff_le_maximalProPOutside B 2 (Base.S B) T).mpr h).2

local notation "L" => v.adicCompletion B
local notation "A" => field v j
attribute [local instance] valuation nonarch fin gal

theorem unramified (hj : ∀ x, j x ∈ Base.Omega B) (hv : v ∉ Base.S B) :
    Nat.card (localLowerRamificationGroup L A 0) = 1 := by
  let w : Above K v := chosenFinitePlaceExtension v
  let P := Localization.prime v w
  have h : Algebra.IsUnramifiedAt (𝓞 B) P.1.asIdeal :=
    outside j hj P.1 (by change P.1.under (𝓞 B) ∉ Base.S B; rw [P.2]; exact hv)
  let := P.1.isPrime
  exact (orders v j w).2.symm.trans ((Localization.e v w P).trans
    (Ideal.ramificationIdx_eq_one_iff.mpr h))

theorem tame (ho : Odd v.asIdeal.absNorm) (hn : Nat.card Gal(A/L) = 4)
    (hs : ∀ g : Gal(A/L), g ^ 2 = 1) :
    ∃ w : Above K v, LocalType v w 2 2 := by
  have hr : Nat.card (LocalFieldTheory.localCompleteDVF L).residueField = v.asIdeal.absNorm :=
    UnitDistance.Local.AdicResidue.residueCard_eq_absNorm (𝓞 B) B v
  exact localType v j 2 2 (inertia_two L A hn hs (hr.symm ▸ ho)) hn

theorem away (hj : ∀ x, j x ∈ Base.Omega B) (hv : v ∉ Base.S B) :
    ∃ w : Above K v, LocalInertia v w 1 :=
  localInertia v j 1 (unramified v j hj hv)

theorem seven (D : Base.Data B) (hj : ∀ x, j x ∈ Base.Omega B)
    (hv : v.asIdeal.absNorm = 49) (hn : Nat.card Gal(A/L) = 2) :
    ∃ w : Above K v, LocalType v w 1 2 := by
  have h : v ∉ Base.S B := by rw [D.mem_S_iff, hv]; decide
  exact localType v j 1 2 (unramified v j hj h) hn

end Adjoined
end UnitDistance.MixedTower.Layers
