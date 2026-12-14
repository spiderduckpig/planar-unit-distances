module

public import UnitDistance.MixedTower.Local.Bounds
public import UnitDistance.OddTameResidueGeneration

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

/-!
# The inertia of a biquadratic extension in odd residue characteristic

Tameness makes inertia cyclic, and the residue action has cyclic image. In
a group of order four and exponent two each cyclic factor has order two.
-/

namespace UnitDistance.MixedTower.Layers

open UnitDistance.OddTame
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory
open RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open scoped ValuativeRel

private theorem card_le_two {G : Type} [Group G] [Finite G] [IsCyclic G]
    (h : ∀ g : G, g^2 = 1) : Nat.card G ≤ 2 := by
  obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  rw [← hx]
  exact orderOf_le_of_pow_eq_one (by decide) (h x)

variable (K E : Type) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]

private theorem inertia_two_aux (v : CompleteDVF.{0,0} K) (w : CompleteDVF.{0,0} E)
    [v.valuation.HasExtension w.valuation]
    (hn : Nat.card Gal(E/K) = 4) (hs : ∀ g : Gal(E/K), g^2 = 1)
    (ho : Odd (Nat.card v.residueField)) :
    Nat.card (lowerRamificationGroup (base := v.toDVF) (target := w.toDVF)
      (completeUnique v w) ((0 : ℕ) : ℝ)) = 2 := by
  let : Finite v.residueField := Nat.finite_of_card_ne_zero (by have := Nat.odd_iff.mp ho; omega)
  let : Fintype v.residueField := Fintype.ofFinite _
  let : Module.Finite v.valuationSubring w.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable v w
  let : FiniteDimensional v.residueField w.residueField :=
    residueField_finiteDimensional_of_moduleFinite v w
  let : Finite w.residueField := Module.finite_of_finite v.residueField
  have hq : (Nat.card v.residueField : w.valuationSubring) ∈ w.maximalIdeal := by
    rw [← w.residue_eq_zero_iff,map_natCast,← map_natCast (algebraMap v.residueField w.residueField),
      Nat.card_eq_fintype_card,Nat.cast_card_eq_zero,map_zero]
  have hG : IsPGroup 2 Gal(E/K) := IsPGroup.of_card (n := 2) hn
  obtain ⟨π,hπ⟩ := w.exists_uniformizer
  let I := lowerRamificationGroup (base := v.toDVF) (target := w.toDVF)
    (completeUnique v w) ((0 : ℕ) : ℝ)
  have : IsCyclic I := inertia_isCyclic (completeUnique v w) 2 (Nat.card v.residueField)
    hG ho.coprime_two_left hq π hπ
  change Nat.card I = 2
  have hi : Nat.card I ≤ 2 := card_le_two fun g : I => Subtype.ext (hs g)
  have hp : 0 < Nat.card I := Nat.card_pos
  by_contra hn'
  have h1 : I = ⊥ := by rw [Subgroup.eq_bot_iff_card]; omega
  have hinj : Function.Injective (completeResidueAction v w) := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    rw [← inertia_eq_ker_completeResidueAction]
    exact h1
  obtain ⟨φ,_,hφ⟩ := exists_generating_frobenius v w
  have : IsCyclic Gal(E/K) := by
    refine ⟨φ,fun σ => ?_⟩
    obtain ⟨n,hn⟩ := hφ σ
    exact ⟨(n : ℤ),hinj (by
      change completeResidueAction v w (φ ^ (n : ℤ)) = _
      rw [zpow_natCast, map_pow (completeResidueAction v w), hn])⟩
  have := card_le_two hs
  omega

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem inertia_two (hn : Nat.card Gal(E/K) = 4) (hs : ∀ g : Gal(E/K), g^2 = 1)
    (ho : Odd (Nat.card (localCompleteDVF K).residueField)) :
    Nat.card (localLowerRamificationGroup K E 0) = 2 := by
  let := chosenLocalExtensionCompleteDVF_hasExtension K E
  have h := inertia_two_aux K E (localCompleteDVF K) (chosenLocalExtensionCompleteDVF K E)
    hn hs ho
  rw [Nat.cast_zero] at h
  exact h

end UnitDistance.MixedTower.Layers
