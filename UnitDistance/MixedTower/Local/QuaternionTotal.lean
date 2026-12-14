module

public import UnitDistance.MixedTower.Local.QuaternionField
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationAddVal
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.DiscreteValuationField.RamificationInvariants

@[expose] public section

/-!
# Degree, inertia and the uniformizer

The common scale in the equations forces the ramification index to be
a multiple of eight. The elementary degree bound now forces equality.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local.Quaternion

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open LocalFieldTheory.DiscreteValuationField.ValuedExtension
open IsDiscreteValuationRing Module

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem addVal_of_val_eq (w : DVF.{0,0} F) {a b : w.valuationSubring}
    (h : w.valuation (a : F) = w.valuation (b : F)) :
    addVal w.valuationSubring a = addVal w.valuationSubring b := by
  rw [addVal_eq_iff_associated]
  apply associated_of_dvd_dvd
  · exact (Valuation.valuationSubring.integers (v := w.valuation)).dvd_of_le h.ge
  · exact (Valuation.valuationSubring.integers (v := w.valuation)).dvd_of_le h.le

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable (v : CompleteDVF.{0,0} K) (w : CompleteDVF.{0,0} F)
  [v.valuation.HasExtension w.valuation] [FiniteDimensional K F] [IsGalois K F]

theorem degree_of_eighth_power {π : v.valuationSubring}
    (hπ : v.valuation.IsUniformizer (π : K)) (a : w.valuationSubring)
    (ha : w.valuation (a : F) < 1)
    (hq : w.valuation (algebraMap K F (π : K)) = w.valuation (a : F)^8)
    (hd : finrank K F ≤ 8) :
    finrank K F = 8 ∧ ramificationIndex v.toDVF w.toDVF = 8 ∧
      residueDegree v.toDVF w.toDVF = 1 ∧ addVal w.valuationSubring a = 1 := by
  let e := ramificationIndex v.toDVF w.toDVF
  let f := residueDegree v.toDVF w.toDVF
  have hd' : e * f = finrank K F :=
    ramificationIndex_mul_residueDegree_eq_degree_of_finite_separable v w
  have he : e ≤ finrank K F := ramificationIndex_le_degree_of_finite_separable v w
  have hi : Irreducible π := (irreducible_iff_uniformizer _).mpr
    (v.maximalIdeal_eq_span_uniformizer hπ)
  have hval : addVal w.valuationSubring (a^8) = (e : ℕ∞) := by
    rw [← addVal_integerMap_eq_ramificationIndex_of_irreducible v w hi]
    apply addVal_of_val_eq w.toDVF
    change w.valuation ((a : F)^8) = w.valuation (algebraMap K F (π : K))
    rw [map_pow, hq]
  have hn : addVal w.valuationSubring a ≠ ⊤ := by
    intro hm
    rw [addVal_eq_top_iff] at hm
    rw [hm, zero_pow (by decide : (8:ℕ) ≠ 0), addVal_zero] at hval
    exact ENat.natCast_ne_top _ hval.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hn
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0, Nat.cast_zero, eq_comm, addVal_eq_zero_iff] at hm
    have hm' := (w.mem_maximalIdeal_iff a).mpr ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hm'
    exact hm' hm
  rw [addVal_pow, ← hm, nsmul_eq_mul] at hval
  have he' : 8 * m = e := by exact_mod_cast hval
  have he8 : e = 8 := by omega
  rw [he8] at hd'
  refine ⟨by omega, he8, show f = 1 by omega, ?_⟩
  rw [← hm, show m = 1 by omega, Nat.cast_one]

theorem Pair.total {π : v.valuationSubring}
    (p : Pair K F (π : K)) (b : Base v.valuation (π : K))
    (hπ : v.valuation.IsUniformizer (π : K)) :
    finrank K F = 8 ∧ ramificationIndex v.toDVF w.toDVF = 8 ∧
      residueDegree v.toDVF w.toDVF = 1 ∧
      ∃ a : w.valuationSubring, (a : F) = p.x / p.y ∧ addVal w.valuationSubring a = 1 := by
  have bw := b.extend (base := v.toDVF) w.toDVF
  obtain ⟨t, ht, _, _, hπt, hat⟩ := p.eqs.scale bw
  have ha : w.valuation (p.x / p.y) < 1 := by
    rw [hat]
    exact inv_lt_one_of_one_lt₀ ht
  let a : w.valuationSubring := ⟨p.x/p.y, ha.le⟩
  have hq : w.valuation (algebraMap K F (π : K)) = w.valuation (a : F)^8 := by
    change w.valuation (algebraMap K F (π : K)) = w.valuation (p.x / p.y)^8
    rw [hat, inv_pow]
    exact eq_inv_of_mul_eq_one_left hπt
  obtain ⟨hd,he,hf,hu⟩ := degree_of_eighth_power v w hπ a ha hq p.degree_le
  exact ⟨hd,he,hf,a,rfl,hu⟩

open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField.ResidueField

omit [FiniteDimensional K F] [IsGalois K F] in
theorem lower_zero_of_total
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      v.toDVF w.toDVF)
    (hf : residueDegree v.toDVF w.toDVF = 1) :
    lowerRamificationGroup h 0 = ⊤ := by
  have hr : finrank v.residueField w.residueField = 1 := by
    rw [residueDegree_eq_finrank_quotient v w] at hf
    exact hf
  refine top_unique ?_
  intro σ _
  rw [← Nat.cast_zero (R := ℝ), mem_lowerRamificationGroup_nat_iff]
  intro a
  rw [Nat.zero_add, pow_one]
  obtain ⟨u, hu⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 (w.residueMap a)
  obtain ⟨c, rfl⟩ := v.residue_surjective u
  let d := algebraMap v.valuationSubring w.valuationSubring c
  have hd : w.residueMap d = w.residueMap a := by
    rw [algebraMap_eq_map_algebraMap, IsLocalRing.ResidueField.map_residue] at hu
    exact hu
  have had : a-d ∈ w.maximalIdeal := by
    rw [← w.residue_eq_zero_iff, map_sub, hd, sub_self]
  have hm := (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_iff h σ _).mpr had
  let e := valuationSubringAutOfUniqueExtension h σ
  have he : e d = d := Subtype.ext (σ.commutes (c : K))
  change e (a-d) ∈ w.maximalIdeal at hm
  rw [map_sub, he] at hm
  have hv := w.maximalIdeal.sub_mem hm had
  rw [sub_sub_sub_cancel_right] at hv
  exact hv

end UnitDistance.MixedTower.Local.Quaternion

