module

public import UnitDistance.MixedTower.Layers.LocalData
public import UnitDistance.LocalValuedHaar

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Reading a lower group at the chosen global prime
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField IsDedekindDomain IsLocalRing HeightOneSpectrum
open UnitDistance.NumberFieldAnalysis Layers
open scoped Pointwise ValuativeRel

variable {B E : Type} [Field B] [NumberField B] [Field E] [NumberField E]

theorem mem_adic (P : Place E) (x : 𝓞 E) (n : ℕ)
    (h : algebraMap (𝓞 E) (P.adicCompletionIntegers E) x ∈
      maximalIdeal (P.adicCompletionIntegers E) ^ n) :
    x ∈ P.asIdeal ^ n := by
  let O := P.adicCompletionIntegers E
  obtain ⟨π,hπ⟩ := P.intValuation_exists_uniformizer
  have hm : maximalIdeal O ≤ Ideal.span {algebraMap (𝓞 E) O π} := by
    intro y hy
    change ¬ IsUnit y at hy
    rw [adicCompletionIntegers.isUnit_iff_valued_eq_one] at hy
    rw [← SetLike.mem_coe,
      (adicCompletionIntegers.integers E P).coe_span_singleton_eq_setOfPred_le_v_algebraMap]
    change Valued.v (y : P.adicCompletion E) ≤
      Valued.v (algebraMap (𝓞 E) (P.adicCompletion E) π)
    rw [SIntegerCRT.valued_integer,hπ,← UnitDistance.Local.ValuedHaar.lt_one_iff_le_exp_neg_one]
    exact lt_of_le_of_ne y.property hy
  have hv := pow_le_pow_left' hm n h
  rw [Ideal.span_singleton_pow,← map_pow,← SetLike.mem_coe,
    (adicCompletionIntegers.integers E P).coe_span_singleton_eq_setOfPred_le_v_algebraMap] at hv
  change Valued.v (algebraMap (𝓞 E) (P.adicCompletion E) x) ≤
    Valued.v (algebraMap (𝓞 E) (P.adicCompletion E) (π^n)) at hv
  rw [SIntegerCRT.valued_integer,SIntegerCRT.valued_integer,map_pow,hπ,
    ← WithZero.exp_nsmul,nsmul_eq_mul,mul_neg_one] at hv
  exact (P.intValuation_le_pow_iff_mem x n).mp hv

theorem mem_of_global {R : Type} [CommRing R] [IsLocalRing R]
    {P : Place E} (e : R ≃+* P.adicCompletionIntegers E) (x : 𝓞 E) (n : ℕ)
    (h : ofGlobal e x ∈ maximalIdeal R ^ n) : x ∈ P.asIdeal ^ n := by
  apply mem_adic
  have h' := map_power e h
  change e (e.symm _) ∈ _ at h'
  rwa [e.apply_symm_apply] at h'

open HilbertRamification AlgebraicNumberTheory.Valuations
open LocalFieldTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open scoped UnitDistance.MixedTower.Layers.Localization

variable [Algebra B E] [IsGalois B E] (v : Place B) (w : Above E v)

local notation "F" => ChosenFinitePlaceBaseCompletion v
local notation "L" => Completed v w
local instance sep : Algebra.IsSeparable F L := (Localization.galois v w).to_isSeparable

theorem congruent_at (σ : Gal(L/F)) {n : ℕ}
    (hs : σ ∈ localLowerRamificationGroup F L (n : ℝ)) (x : 𝓞 E) :
    Localization.restrict v w σ • x - x ∈ (Localization.prime v w).1.asIdeal ^ (n+1) := by
  let c := Localization.comparison v w
  apply mem_of_global (Localization.integerEquiv v w)
  change c.j (c.f σ • x - x) ∈ _
  rw [map_sub,c.compatible]
  unfold localLowerRamificationGroup at hs
  rw [mem_lowerRamificationGroup_nat_iff] at hs
  · exact hs (c.j x)
  · exact chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension F L

theorem congruent (σ : Gal(L/F))
    (hs : σ ∈ localLowerRamificationGroup F L 9) (x : 𝓞 E) :
    Localization.restrict v w σ • x - x ∈ (Localization.prime v w).1.asIdeal ^ 10 :=
  congruent_at v w σ (n := 9) (by rw [Nat.cast_ofNat]; exact hs) x

end UnitDistance.MixedTower.Selective.Depth

