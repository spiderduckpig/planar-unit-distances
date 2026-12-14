module

public import UnitDistance.PadicOddGeneratingPair
public import UnitDistance.MixedTower.Local.Artin
public import UnitDistance.OddTameRadicalAction
public import UnitDistance.OddTameResidueGeneration

@[expose] public section
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Tame generators fixing a unit radical

General local-field version of the generating-pair argument from
Sqrt241.Local.TameLocal. Normalization of the second letter is done
later in the common elementary quotient.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame
open UnitDistance.OddTame
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open RamificationTheory.HilbertRamification.Higher
open scoped ValuativeRel

variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
  (v : CompleteDVF.{0,0} K) (w : CompleteDVF.{0,0} E)
  [v.valuation.HasExtension w.valuation]

theorem fixed_of_unit
    (h2 : (2 : w.residueField) ≠ 0)
    {a : K} (ha : v.valuation a = 1)
    (x : E) (hx : x^2 = algebraMap K E a)
    (τ : Gal(E/K)) (hτ : completeResidueAction v w τ = 1) :
    τ x = x := by
  have he : v.valuation.IsEquiv (w.valuation.comap (algebraMap K E)) :=
    Valuation.HasExtension.val_isEquiv_comap
  have hw : w.valuation x = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← map_pow,hx]
    exact (Valuation.isEquiv_iff_val_eq_one.mp he).mp ha
  let z : w.valuationSubring := ⟨x,hw.le⟩
  have hn : w.residueMap z ≠ 0 := by
    rw [Ne,w.residue_eq_zero_iff,w.mem_maximalIdeal_iff]
    exact not_lt.mpr hw.ge
  let b := valuationSubringAutOfUniqueExtension (completeUnique v w) τ z
  have hs : b^2 = z^2 := by
    apply Subtype.ext
    change (τ x)^2 = x^2
    rw [← map_pow,hx,τ.commutes]
  have hr : w.residueMap b = w.residueMap z := by
    rw [← residueAction_apply_residue v w τ z,hτ]
    rfl
  exact congrArg (fun t : w.valuationSubring => (t : E))
    (squareRoot_eq_of_residue_eq h2 z b hn hs hr)

include w in
theorem finite_pair
    (q : ℕ) (hq : Nat.card v.residueField = q) (ho : Odd q)
    (hG : IsPGroup 2 Gal(E/K)) {a : K} (ha : v.valuation a = 1)
    (x : E) (hx : x^2 = algebraMap K E a) :
    ∃ t f : Gal(E/K), t x = x ∧ f * t = t^q * f ∧
      Subgroup.closure ({t,f} : Set Gal(E/K)) = ⊤ := by
  classical
  let : Finite v.residueField := Nat.finite_of_card_ne_zero (by rw [hq]; have := Nat.odd_iff.mp ho; omega)
  let : Fintype v.residueField := Fintype.ofFinite _
  let : Module.Finite v.valuationSubring w.valuationSubring :=
    moduleFinite_target_valuationSubring_of_finite_separable v w
  let : FiniteDimensional v.residueField w.residueField :=
    residueField_finiteDimensional_of_moduleFinite v w
  let : Finite w.residueField := Module.finite_of_finite v.residueField
  have hc : (q : w.residueField) = 0 := by
    have hv : (q : v.residueField) = 0 := by
      rw [← hq,Nat.card_eq_fintype_card,Nat.cast_card_eq_zero]
    rw [← map_natCast (algebraMap v.residueField w.residueField),hv,map_zero]
  have hq' : (q : w.valuationSubring) ∈ w.maximalIdeal := by
    rw [← w.residue_eq_zero_iff,map_natCast]
    exact hc
  have h2 : (2 : w.residueField) ≠ 0 := by
    intro ht
    obtain ⟨k,hk⟩ := ho
    rw [hk,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,ht,zero_mul,zero_add] at hc
    exact one_ne_zero hc
  obtain ⟨pi,hpi⟩ := w.exists_uniformizer
  let I := lowerRamificationGroup (base:=v.toDVF) (target:=w.toDVF)
    (completeUnique v w) ((0 : ℕ) : ℝ)
  have : IsCyclic I := inertia_isCyclic (completeUnique v w) 2 q hG
    ho.coprime_two_left hq' pi hpi
  obtain ⟨t,ht⟩ := IsCyclic.exists_generator (α := I)
  have hgen : Subgroup.zpowers (t : Gal(E/K)) = I := by
    apply le_antisymm
    · exact Subgroup.zpowers_le.mpr t.property
    · intro σ hσ
      obtain ⟨n,hn⟩ := ht ⟨σ,hσ⟩
      exact ⟨n,congrArg Subtype.val hn⟩
  have hi : I = (completeResidueAction v w).ker := inertia_eq_ker_completeResidueAction v w
  have h0 : completeResidueAction v w t = 1 := by
    exact show (t : Gal(E/K)) ∈ (completeResidueAction v w).ker by rw [← hi]; exact t.2
  obtain ⟨f,hf,hff⟩ := exists_generating_frobenius v w
  rw [hq] at hf
  refine ⟨t,f,fixed_of_unit v w h2 ha x hx _ h0,?_,
    closure_pair_eq_top _ _ _ (hgen.trans hi) hff⟩
  exact mul_inv_eq_iff_eq_mul.mp (frobenius_conj_eq_pow (completeUnique v w) 2 q hG
    ho.coprime_two_left hq' pi hpi f hf t)

end UnitDistance.MixedTower.Tame
