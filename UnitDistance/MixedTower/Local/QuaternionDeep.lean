module

public import UnitDistance.MixedTower.Local.QuaternionGroup

@[expose] public section

/-!
# Depth of squares in the quaternion layer
-/

noncomputable section
namespace UnitDistance.MixedTower.Local.Quaternion

open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension
open ValuationTheory.DiscreteValuationField.ResidueField
open IsDiscreteValuationRing Module
open RamificationTheory.HilbertRamification.Higher

variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {v : CompleteDVF.{0,0} K} {w : CompleteDVF.{0,0} F}
    [v.valuation.HasExtension w.valuation]
    (h : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      v.toDVF w.toDVF)

/-- With unchanged residue field the displacement of one uniformizer
controls the displacement of all integers by successive division. -/
theorem lower_of_displacement
    (hf : residueDegree v.toDVF w.toDVF = 1) {a : w.valuationSubring}
    (ha : addVal w.valuationSubring a = 1) {σ : Gal(F/K)} {n : ℕ}
    (hv : w.valuation (σ (a : F) - a) = w.valuation (a : F) ^ (n+1)) :
    σ ∈ lowerRamificationGroup h (n : ℝ) := by
  let e := valuationSubringAutOfUniqueExtension h σ
  have hd : a^(n+1) ∣ e a - a := by
    apply addVal_le_iff_dvd.mp
    apply le_of_eq
    apply addVal_of_val_eq w.toDVF
    change w.valuation ((a : F)^(n+1)) = w.valuation (σ (a : F) - a)
    rw [hv,map_pow]
  have hr : finrank v.residueField w.residueField = 1 := by
    rw [residueDegree_eq_finrank_quotient v w] at hf
    exact hf
  have aux (k : ℕ) (hk : k ≤ n+1) (x : w.valuationSubring) : a^k ∣ e x - x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, hu⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2 (w.residueMap x)
      obtain ⟨c,rfl⟩ := v.residue_surjective u
      let d := algebraMap v.valuationSubring w.valuationSubring c
      have he : e d = d := Subtype.ext (σ.commutes (c : K))
      have hdx : w.residueMap d = w.residueMap x := by
        rw [algebraMap_eq_map_algebraMap, IsLocalRing.ResidueField.map_residue] at hu
        exact hu
      have hm : x-d ∈ w.maximalIdeal^1 := by
        rw [pow_one,← w.residue_eq_zero_iff,map_sub,hdx,sub_self]
      have hdv : a ∣ x-d := by
        rw [← addVal_le_iff_dvd,ha]
        rw [mem_maximalIdeal_pow_iff_addVal_ge,Nat.cast_one] at hm
        exact hm
      obtain ⟨y,hy⟩ := hdv
      have hh : x = d+a*y := by rw [← hy,add_sub_cancel]
      rw [hh,map_add,map_mul,he,
        show d+e a*e y-(d+a*y) = (e a-a)*e y+a*(e y-y) by ring]
      apply dvd_add
      · exact dvd_mul_of_dvd_left ((pow_dvd_pow a hk).trans hd) _
      · rw [pow_succ']
        exact mul_dvd_mul_left _ (ih (by omega) y)
  rw [mem_lowerRamificationGroup_nat_iff]
  intro x
  rw [mem_maximalIdeal_pow_iff_addVal_ge]
  have hh := addVal_le_iff_dvd.mpr (aux (n+1) le_rfl x)
  rw [addVal_pow,ha,nsmul_eq_mul,mul_one] at hh
  exact hh

variable [FiniteDimensional K F] [IsGalois K F]
    [Algebra.IsSeparable v.residueField w.residueField]

local instance : Fintype Gal(F/K) := Fintype.ofFinite _

local notation "D" => lowerRamificationGroup h
local notation "i" => intrinsicRamificationNumberOfUniqueExtension h

theorem half_of_three (hc : Nat.card Gal(F/K) = 8) (h₀ : D 0 = ⊤)
    (h₁ : ∀ σ : Gal(F/K), σ ∈ D 1) {z : Gal(F/K)} (hne : z ≠ 1) (h₃ : z ∈ D 3) :
    z ∈ upperRamificationGroupOfUniqueExtension h (3/2) := by
  classical
  have hh : 3/2 ≤ herbrandFunctionOfUniqueExtension h 3 := by
    have aux (σ : Gal(F/K)) (n : ℕ) (hn : n ≤ 3) (hs : σ ∈ D (n : ℝ)) :
        (n:ℝ)+1 ≤ truncateENatAtDVF (i σ) (3+1) := by
      rw [mem_lowerRamificationGroup_nat_iff_intrinsicRamificationNumberOfUniqueExtension_ge] at hs
      have hne : (n:ℝ) ≤ 3 := by exact_mod_cast hn
      generalize i σ = x at hs ⊢
      induction x using ENat.recTopCoe with
      | top => simp [hne]
      | coe m =>
        rw [truncateENatAtDVF_coe]
        apply le_min _ (by linarith)
        exact_mod_cast hs
    have lb (σ : Gal(F/K)) :
        2 + (if σ = 1 then 2 else 0) + (if σ = z then 2 else 0) ≤
          truncateENatAtDVF (i σ) (3+1) := by
      by_cases he : σ = z
      · subst σ
        have ht := aux z 3 le_rfl (by rw [Nat.cast_ofNat]; exact h₃)
        norm_num [hne] at ht ⊢
        exact ht
      by_cases he' : σ = 1
      · subst σ
        norm_num [he]
      have ht := aux σ 1 (by decide) (by rw [Nat.cast_one]; exact h₁ σ)
      norm_num [he,he'] at ht ⊢
      exact ht
    have hl := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => lb σ)
    rw [herbrandFunctionOfUniqueExtension_eq_intrinsicRamificationNumber_sum h (by norm_num),
      lowerRamificationFiltrationOfUniqueExtension_lower,Nat.cast_zero,h₀,Subgroup.card_top,hc]
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      ← Nat.card_eq_fintype_card,hc] at hl
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at hl
    norm_num at hl ⊢
    linarith
  have hr := (inverseHerbrandFunctionOfUniqueExtension_strictMono h).monotone hh
  rw [inverseHerbrandFunctionOfUniqueExtension_eta] at hr
  exact lowerRamificationGroup_antitone h hr h₃

open LocalFieldTheory RamificationTheory.LocalField
open scoped ValuativeRel

theorem Pair.square_half [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {π : (localCompleteDVF K).valuationSubring}
    (p : Pair K F (π : K))
    (b : Base (localCompleteDVF K).valuation (π : K))
    (hπ : (localCompleteDVF K).valuation.IsUniformizer (π : K))
    (hc : Nat.card (localCompleteDVF K).residueField = 256) (σ : Gal(F/K)) :
    σ^2 ∈ localUpperRamificationGroup K F (3/2) := by
  let V := localCompleteDVF K
  let W := chosenLocalExtensionCompleteDVF K F
  have hh : RamificationTheory.DiscreteValuationField.DVF.HasUniqueValuationExtension.{0,0,0,0,0}
      V.toDVF W.toDVF := chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K F
  let : Finite V.residueField := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  let : FiniteDimensional V.residueField W.residueField := by
    let : Module.Finite V.valuationSubring W.valuationSubring :=
      target_valuationSubring_moduleFinite_of_uniqueExtension hh
    exact residueField_finiteDimensional_of_moduleFinite V W
  let : Algebra.IsSeparable V.residueField W.residueField := inferInstance
  obtain ⟨z,hz,hx,_⟩ := p.shape b hπ hc
  obtain ⟨_,_,hf,a,ha,hu⟩ := p.total V W b hπ
  have bw := b.extend (base := V.toDVF) W.toDVF
  have hl (τ : Gal(F/K)) (he : τ p.x = p.x) : τ ∈ lowerRamificationGroup hh 3 := by
    by_cases hy : τ p.y = p.y
    · rw [p.ext_one he hy]
      exact Subgroup.one_mem _
    have hd := p.eqs.move_four bw (p.eqs.act τ (τ.commutes _)) he hy
    rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num]
    apply lower_of_displacement (v := V) (w := W) hh hf hu
    rw [ha,map_div₀ τ]
    exact hd
  have h1 (τ : Gal(F/K)) : τ ∈ lowerRamificationGroup hh 1 := by
    by_cases he : τ p.x = p.x
    · exact lowerRamificationGroup_antitone hh (by norm_num : (1:ℝ) ≤ 3) (hl τ he)
    have hd := p.eqs.move_two bw (p.eqs.act τ (τ.commutes _)) he
    rw [show (1 : ℝ) = ↑(1 : ℕ) by norm_num]
    apply lower_of_displacement (v := V) (w := W) hh hf hu
    rw [ha,map_div₀ τ]
    exact hd
  rcases hz.sq_eq_one_iff.mp (show (σ^2)^2 = 1 by rw [← pow_mul]; exact hz.fourth σ)
    with hs|hs
  · rw [hs]
    exact Subgroup.one_mem _
  rw [hs]
  exact half_of_three (v := V) (w := W) hh hz.card (lower_zero_of_total V W hh hf)
    h1 hz.ne (hl z hx)

end UnitDistance.MixedTower.Local.Quaternion

