module

public import UnitDistance.MixedTower.Local.QuaternionAction
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.Monogeneity
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# Trivial action on the four residue labels

The base residue field has order 256. Any fourth-power-fixed residue in
an extension is already represented in the base.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local.Quaternion

open Polynomial
open RamificationTheory.HilbertRamification.Higher
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ResidueField

theorem fixed_four_mem_range {k l : Type*} [Field k] [Field l] [Algebra k l]
    (hc : Nat.card k = 256) (z : l) (hz : z^4 = z) :
    z ∈ (algebraMap k l).range := by
  let : Finite k := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype k := Fintype.ofFinite k
  have hk : Fintype.card k = 256 := by rwa [← Nat.card_eq_fintype_card]
  have hs : (X^256-X : k[X]).Splits := by
    simpa [hk] using (FiniteField.isSplittingField_sub k k).splits
  apply hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero k (by decide))
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, IsRoot.def, eval_sub,
    eval_pow, eval_X, sub_eq_zero]
  rw [show 256 = 4 * 4 * 4 * 4 from rfl, pow_mul, pow_mul, pow_mul, hz, hz, hz, hz]

universe u v w x

variable {K : Type u} {L : Type w} [Field K] [Field L] [Algebra K L]
  {base : DVF.{u,v} K} {target : DVF.{w,x} L}
  [base.valuation.HasExtension target.valuation]
  (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{u,v,w,x,x}
    base target)

include h in
theorem fixFour_of_card (hc : Nat.card base.residueField = 256) (σ : Gal(L/K)) :
    FixFour target.valuation σ := by
  intro z hz hzz
  let a : target.valuationSubring := ⟨z, hz⟩
  have hr : (target.residueMap a)^4 = target.residueMap a := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, target.residue_eq_zero_iff, target.mem_maximalIdeal_iff]
    exact hzz
  obtain ⟨u, hu⟩ := fixed_four_mem_range hc _ hr
  obtain ⟨c, rfl⟩ := base.residue_surjective u
  let d := algebraMap base.valuationSubring target.valuationSubring c
  have hd : target.residueMap d = target.residueMap a := by
    rw [algebraMap_eq_map_algebraMap, IsLocalRing.ResidueField.map_residue] at hu
    exact hu
  have had : a-d ∈ target.maximalIdeal := by
    rw [← target.residue_eq_zero_iff, map_sub, hd, sub_self]
  have hm := (valuationSubringAutOfUniqueExtension_mem_maximalIdeal_iff h σ _).mpr had
  let e := valuationSubringAutOfUniqueExtension h σ
  have he : e d = d := Subtype.ext (σ.commutes (c : K))
  change e (a-d) ∈ target.maximalIdeal at hm
  rw [map_sub, he] at hm
  have hv := target.maximalIdeal.sub_mem hm had
  rw [sub_sub_sub_cancel_right, target.mem_maximalIdeal_iff] at hv
  exact hv

theorem Base.extend (target : DVF.{w,x} L) [base.valuation.HasExtension target.valuation]
    {π : K} (b : Base base.valuation π) :
    Base target.valuation (algebraMap K L π) where
  pos := by
    have hh := (Valuation.HasExtension.val_map_lt_iff base.valuation target.valuation 0 π).mpr
      (by rw [map_zero]; exact b.pos)
    simpa only [map_zero] using hh
  small := (Valuation.HasExtension.val_map_lt_one_iff base.valuation target.valuation _).mpr b.small
  two := by
    have hh := (Valuation.HasExtension.val_map_eq_iff base.valuation target.valuation 2 (π^2)).mpr
      (by rw [map_pow]; exact b.two)
    simpa only [map_ofNat, map_pow] using hh

include h in
theorem galois_of_pair [FiniteDimensional K L] [IsGalois K L]
    (hc : Nat.card base.residueField = 256) {π : K} (b : Base base.valuation π)
    {X Y : L} (p : Roots (algebraMap K L π) X Y) :
    IsGalois K (IntermediateField.adjoin K ({X,Y} : Set L)) :=
  p.galois (b.extend target) (fun σ => σ.commutes _) (fixFour_of_card h hc)

end UnitDistance.MixedTower.Local.Quaternion

