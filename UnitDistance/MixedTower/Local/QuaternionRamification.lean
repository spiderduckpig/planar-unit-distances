module

public import UnitDistance.MixedTower.Local.QuaternionTotal
public import UnitDistance.MixedTower.Local.Herbrand

@[expose] public section

/-!
# Upper groups of the quaternion field

Displacements of the integral element `x/y` give inclusion in the
two-element kernel above one and triviality above three in lower numbering.
The inverse Herbrand estimate gives the upper break bound 3/2.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local.Quaternion

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open IsDiscreteValuationRing Module
open RamificationTheory.HilbertRamification.Higher
open IntermediateField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem fixes_adjoin {S : Set F} {σ : Gal(F/K)} (hs : ∀ z ∈ S, σ z = z) :
    σ ∈ (adjoin K S).fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  induction hz using adjoin_induction with
  | mem x hx => exact hs x hx
  | algebraMap a => exact σ.commutes a
  | add _ _ _ _ h₁ h₂ => rw [map_add, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => rw [map_mul, h₁, h₂]
  | inv _ _ h₁ => rw [map_inv₀, h₁]

theorem Pair.ext_one {π : K} (p : Pair K F π) {σ : Gal(F/K)}
    (hx : σ p.x = p.x) (hy : σ p.y = p.y) : σ = 1 := by
  have hs : σ ∈ (adjoin K ({p.x,p.y} : Set F)).fixingSubgroup := by
    apply fixes_adjoin
    simp [hx,hy]
  rwa [p.gen, fixingSubgroup_top, Subgroup.mem_bot] at hs

variable {v : CompleteDVF.{0,0} K} {w : CompleteDVF.{0,0} F}
  [v.valuation.HasExtension w.valuation]
  (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
    v.toDVF w.toDVF)

theorem displacement_bound {a : w.valuationSubring}
    (ha : addVal w.valuationSubring a = 1) {σ : Gal(F/K)} {t : ℝ}
    (hs : σ ∈ lowerRamificationGroup h t) {n : ℕ}
    (hv : w.valuation (σ (a : F) - a) = w.valuation (a : F) ^ n) :
    t+1 ≤ (n:ℝ) := by
  let d := valuationSubringAutOfUniqueExtension h σ a - a
  have hd : addVal w.valuationSubring d = (n:ℕ∞) := by
    calc
      _ = addVal w.valuationSubring (a^n) := by
        apply addVal_of_val_eq w.toDVF
        change w.valuation (σ (a : F) - a) = w.valuation ((a : F)^n)
        rw [hv, map_pow]
      _ = _ := by rw [addVal_pow, ha, nsmul_eq_mul, mul_one]
  have hm : d ∈ w.maximalIdeal ^ realRamificationExponent t := hs a
  rw [mem_maximalIdeal_pow_iff_addVal_ge, hd] at hm
  have hr : ⌈t+1⌉ ≤ (n:ℤ) := by
    rw [ENat.natCast_le_natCast, realRamificationExponent] at hm
    omega
  exact_mod_cast Int.ceil_le.mp hr

variable [FiniteDimensional K F] [IsGalois K F] {π : v.valuationSubring}
    (p : Pair K F (π : K)) (b : Base v.valuation (π : K))
    (hπ : v.valuation.IsUniformizer (π : K))

include p b hπ

theorem Pair.fix_first_of_lower {σ : Gal(F/K)} {t : ℝ}
    (ht : 1 < t) (hs : σ ∈ lowerRamificationGroup h t) : σ p.x = p.x := by
  obtain ⟨_,_,_,a,ha,hu⟩ := p.total v w b hπ
  by_contra hn
  have hv := p.eqs.move_two (b.extend (base := v.toDVF) w.toDVF)
    (p.eqs.act σ (σ.commutes _)) hn
  have hl := displacement_bound (v := v) (w := w) h hu hs (n := 2)
    (by rw [ha, map_div₀ σ]; exact hv)
  norm_num at hl
  linarith

theorem Pair.lower_after_one {t : ℝ} (ht : 1 < t) :
    Nat.card (lowerRamificationGroup h t) ≤ 2 := by
  let E := adjoin K ({p.x} : Set F)
  have hh : lowerRamificationGroup h t ≤ E.fixingSubgroup := by
    intro σ hs
    apply fixes_adjoin
    simpa only [Set.mem_singleton_iff, forall_eq] using
      p.fix_first_of_lower (v := v) (w := w) h b hπ ht hs
  have he := IsGalois.card_fixingSubgroup_eq_finrank E
  exact (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hh)).trans
    (he.le.trans p.degree_bounds.2)

theorem Pair.lower_after_three {t : ℝ} (ht : 3 < t) :
    lowerRamificationGroup h t = ⊥ := by
  refine bot_unique ?_
  intro σ hs
  have hx := p.fix_first_of_lower (v := v) (w := w) h b hπ (by linarith) hs
  apply p.ext_one hx
  obtain ⟨_,_,_,a,ha,hu⟩ := p.total v w b hπ
  by_contra hn
  have hv := p.eqs.move_four (b.extend (base := v.toDVF) w.toDVF)
    (p.eqs.act σ (σ.commutes _)) hx hn
  have hl := displacement_bound (v := v) (w := w) h hu hs (n := 4)
    (by rw [ha, map_div₀ σ]; exact hv)
  norm_num at hl
  linarith

variable [Algebra.IsSeparable v.residueField w.residueField]

theorem Pair.upper_after_one {t : ℝ} (ht : 1 < t) :
    Nat.card (upperRamificationGroupOfUniqueExtension h t) ≤ 2 := by
  apply p.lower_after_one (v := v) (w := w) h b hπ
  exact lt_of_le_of_lt (psi_one_ge h)
    (inverseHerbrandFunctionOfUniqueExtension_strictMono h ht)

theorem Pair.upper_after_half {t : ℝ} (ht : 3/2 < t) :
    upperRamificationGroupOfUniqueExtension h t = ⊥ := by
  obtain ⟨hd,_,hf,_⟩ := p.total v w b hπ
  have hc : Nat.card (lowerRamificationGroup h 0) = 8 := by
    rw [lower_zero_of_total v w h hf, Subgroup.card_top, IsGalois.card_aut_eq_finrank, hd]
  have hi := psi_increment h (by norm_num : (0:ℝ) ≤ 1) (by linarith : 1 ≤ t)
    (fun _ hr => p.upper_after_one (v := v) (w := w) h b hπ hr)
  rw [hc, Nat.cast_ofNat, Nat.cast_ofNat] at hi
  apply p.lower_after_three (v := v) (w := w) h b hπ
  linarith [psi_one_ge h]

omit p b hπ

open scoped ValuativeRel

theorem upper_bounds
    (K F : Type) [Field K] [Field F] [Algebra K F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K F] [IsGalois K F]
    {π : (LocalFieldTheory.localCompleteDVF K).valuationSubring}
    (p : Pair K F (π : K))
    (b : Base (LocalFieldTheory.localCompleteDVF K).valuation (π : K))
    (hπ : (LocalFieldTheory.localCompleteDVF K).valuation.IsUniformizer (π : K))
    (hc : Nat.card (LocalFieldTheory.localCompleteDVF K).residueField = 256) :
    Nat.card Gal(F/K) = 8 ∧
    RamificationTheory.LocalField.localLowerRamificationGroup K F 0 = ⊤ ∧
    (∀ r > (1 : ℝ), Nat.card (RamificationTheory.LocalField.localUpperRamificationGroup K F r) ≤ 2) ∧
    (∀ r > (3/2 : ℝ), RamificationTheory.LocalField.localUpperRamificationGroup K F r = ⊥) := by
  let base := LocalFieldTheory.localCompleteDVF K
  let tgt := LocalFieldTheory.chosenLocalExtensionCompleteDVF K F
  have hh : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      base.toDVF tgt.toDVF := LocalFieldTheory.chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K F
  let : Finite base.residueField := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  let : FiniteDimensional base.residueField tgt.residueField := by
    let : Module.Finite base.valuationSubring tgt.valuationSubring :=
      target_valuationSubring_moduleFinite_of_uniqueExtension hh
    exact residueField_finiteDimensional_of_moduleFinite base tgt
  let : Algebra.IsSeparable base.residueField tgt.residueField := inferInstance
  obtain ⟨hd,_,hf,_⟩ := p.total base tgt b hπ
  exact ⟨(IsGalois.card_aut_eq_finrank K F).trans hd, lower_zero_of_total base tgt hh hf,
    fun _ ht => p.upper_after_one (v := base) (w := tgt) hh b hπ ht,
    fun _ ht => p.upper_after_half (v := base) (w := tgt) hh b hπ ht⟩

end UnitDistance.MixedTower.Local.Quaternion

