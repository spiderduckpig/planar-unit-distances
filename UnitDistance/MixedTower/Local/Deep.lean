module

public import UnitDistance.MixedTower.Local.Bounds
public import UnitDistance.MixedTower.Local.Presentation

@[expose] public section

/-!
# Depth of the selective involution

An upper depth of 3/2 forces lower depth at least nine in the full
type Q group. The involution therefore contributes at least ten to
Hilbert's different sum.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel commutatorElement
open LocalFieldTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open IsDiscreteValuationRing
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

variable (K E : Type) [Field K] [Field E] [Algebra K E] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [FiniteDimensional K E] [IsGalois K E]

def Deep (Q : Bool) (a f : Gal(E/K)) : Prop :=
  Q = true → ⁅f,a⁆^2 ∈ localUpperRamificationGroup K E (3/2)

variable {K E} {a f : Gal(E/K)}

local notation "H" => chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K E

theorem Deep.lower (d : Deep K E true a f) (b : LocalBounds K E true) :
    ⁅f,a⁆^2 ∈ localLowerRamificationGroup K E 9 := by
  let V := localCompleteDVF K
  let W := chosenLocalExtensionCompleteDVF K E
  let : Finite V.residueField := by change Finite 𝓀[K]; infer_instance
  let : FiniteDimensional V.residueField W.residueField := by
    let : Module.Finite V.valuationSubring W.valuationSubring :=
      target_valuationSubring_moduleFinite_of_uniqueExtension H
    exact residueField_finiteDimensional_of_moduleFinite V W
  let : Algebra.IsSeparable V.residueField W.residueField := inferInstance
  have hi := psi_increment H (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (1:ℝ) ≤ 3/2) b.after_one
  rw [b.inertia] at hi
  norm_num only [Nat.cast_ofNat, ite_true] at hi
  have he : 9 ≤ inverseHerbrandFunctionOfUniqueExtension H (3/2) := by
    linarith [psi_one_ge H]
  exact lowerRamificationGroup_antitone H he (d rfl)

theorem Deep.order (d : Deep K E true a f) (b : LocalBounds K E true)
    (x : (chosenLocalExtensionCompleteDVF K E).valuationSubring) :
    10 ≤ addVal _ (valuationSubringAutOfUniqueExtension H (⁅f,a⁆^2) x - x) := by
  have hs : ⁅f,a⁆^2 ∈ lowerRamificationGroup H ((9 : ℕ) : ℝ) := by
    rw [show ((9 : ℕ) : ℝ) = 9 by norm_num]
    exact d.lower b
  rw [mem_lowerRamificationGroup_nat_iff] at hs
  have hx := hs x
  rw [mem_maximalIdeal_pow_iff_addVal_ge] at hx
  exact hx

variable {L F : Type} [Field L] [Field F] [Algebra L F] [ValuativeRel L]
  [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [FiniteDimensional L F] [IsGalois L F] {Q : Bool}

theorem Deep.transfer (d : Deep K E Q a f)
    (e : Gal(E/K) ≃* Gal(F/L))
    (h : ∀ r, (localUpperRamificationGroup K E r).map e.toMonoidHom =
      localUpperRamificationGroup L F r) : Deep L F Q (e a) (e f) := by
  intro hq
  rw [← h]
  refine ⟨_, d hq, ?_⟩
  change e (⁅f,a⁆^2) = _
  rw [map_pow,map_commutatorElement]

theorem Deep.congr {M : Type} [Field M] [Algebra K M] [FiniteDimensional K M]
    [IsGalois K M] (d : Deep K E Q a f) (e : E ≃ₐ[K] M) :
    Deep K M Q (AlgEquiv.autCongr e a) (AlgEquiv.autCongr e f) :=
  d.transfer (AlgEquiv.autCongr e) (localUpperRamificationGroup_map_autCongr K E M e)

theorem Deep.transport (d : Deep K E Q a f)
    (σ : K ≃+* L) (τ : E ≃+* F)
    (he : ∀ x, τ (algebraMap K E x) = algebraMap L F (σ x))
    (hv : ∀ x, ValuativeRel.valuation K x ≤ 1 ↔ ValuativeRel.valuation L (σ x) ≤ 1)
    {a' f' : Gal(F/L)} (ha : ∀ x, τ (a x) = a' (τ x)) (hf : ∀ x, τ (f x) = f' (τ x)) :
    Deep L F Q a' f' := by
  let : Algebra K F := ((algebraMap L F).comp σ.toRingHom).toAlgebra
  let e : E ≃ₐ[K] F := { τ with commutes' := he }
  let : FiniteDimensional K F := Module.Finite.equiv e.toLinearEquiv
  let : IsGalois K F := IsGalois.of_algEquiv e
  let p := galoisGroupEquivOfBaseRingEquiv K L F σ (fun _ => rfl)
  have aux (g : Gal(E/K)) (v : Gal(F/L)) (h : ∀ x, τ (g x) = v (τ x)) :
      p (AlgEquiv.autCongr e g) = v := by
    ext x
    change τ (g (τ.symm x)) = _
    rw [h,τ.apply_symm_apply]
  rw [← aux a a' ha,← aux f f' hf]
  exact (d.congr e).transfer p
    (localUpperRamificationGroup_map_baseRingEquiv K L F σ (fun _ => rfl) hv)

end UnitDistance.MixedTower.Local

