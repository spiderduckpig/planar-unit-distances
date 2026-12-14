module

public import UnitDistance.MixedTower.Base.Labels.Completion

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Residue tests and perturbation of quadratic classes

The lifting argument follows `Local.Dyadic.deep_square` and uses a
valuation bound valid at both dyadic and odd places.
-/

noncomputable section
open NumberField IsDedekindDomain WithZero LocalFieldTheory
open scoped ValuativeRel
namespace UnitDistance.MixedTower.Base

namespace Labels
open Polynomial

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  (v : Valuation K ℤᵐ⁰) [v.Compatible]

local notation "L" => localCompleteDVF K
local notation "ν" => ValuationTheory.DiscreteValuationField.CompleteDVF.valuation (localCompleteDVF K)

omit [CharZero K] in
theorem residue_test {u : K} (hu : v u = 1) (n : ℕ)
    (hc : Nat.card (L).residueField = 2*n+1) (hn : v (u^n - 1) = 1) :
    ResidueNonsquare v u := by
  have he : (ν).IsEquiv v := ValuativeRel.isEquiv (ValuativeRel.valuation K) v
  rw [← he.eq_one_iff_eq_one] at hu hn
  intro x hx
  rw [← he.le_one_iff_le_one] at hx
  rw [← he.eq_one_iff_eq_one]
  let X : (L).valuationSubring := ⟨x,hx⟩
  let U : (L).valuationSubring := ⟨u,hu.le⟩
  let k := (L).residueField
  let : Finite k := Nat.finite_of_card_ne_zero (hc.trans_ne (by omega))
  let : Fintype k := Fintype.ofFinite k
  have hc' : Fintype.card (L).residueField = 2*n+1 := by rw [← Nat.card_eq_fintype_card]; exact hc
  have hU : (L).residueMap U ≠ 0 := by
    rw [ne_eq,(L).residue_eq_zero_iff,(L).mem_maximalIdeal_iff]
    exact hu.not_lt
  apply le_antisymm (show ν ((X^2-U : (L).valuationSubring):K) ≤ 1 from (X^2-U).2)
  by_contra! h
  have heq : ((L).residueMap X)^2 = (L).residueMap U := by
    rw [← sub_eq_zero,← map_pow,← map_sub,(L).residue_eq_zero_iff,(L).mem_maximalIdeal_iff]
    exact h
  have hX : (L).residueMap X ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide)] at heq
    exact hU heq.symm
  have hu1 : ((L).residueMap U)^n = 1 := by
    rw [← heq,← pow_mul]
    have hpow := FiniteField.pow_card_sub_one_eq_one ((L).residueMap X) hX
    simpa [hc'] using hpow
  have hm : U^n - 1 ∈ (L).maximalIdeal := by
    rw [← (L).residue_eq_zero_iff,map_sub,map_pow,hu1,map_one,sub_self]
  exact hn.not_lt (((L).mem_maximalIdeal_iff _).mp hm)

theorem deep_square {x : K} (h : v (x-1) < v 4) : IsSquare x := by
  have he : (ν).IsEquiv v := ValuativeRel.isEquiv (ValuativeRel.valuation K) v
  let z := (x-1)/4
  have h4 : (4:K) ≠ 0 := by norm_num
  have hz : ν z < 1 := by
    unfold z
    rw [he.lt_one_iff_lt_one,map_div₀]
    exact (div_lt_one₀ (show 0 < v 4 from zero_lt_iff.mpr ((_root_.map_ne_zero v).mpr h4))).mpr h
  let c : (L).valuationSubring := ⟨z,hz.le⟩
  let f := (X^2 + X - C c : (L).valuationSubring[X])
  have hm : f.Monic := by
    apply Monic.sub_of_left
    · apply Monic.add_of_left (monic_X_pow _)
      simp
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_add_eq_left_of_degree_lt (by simp)]; simp)
  have hr : f.eval 0 ∈ (L).maximalIdeal := by
    have hc : c ∈ (L).maximalIdeal := ((L).mem_maximalIdeal_iff _).mpr hz
    simpa [f] using hc
  have hs : IsUnit (Ideal.Quotient.mk (L).maximalIdeal (f.derivative.eval 0)) := by simp [f]
  let : HenselianRing (L).valuationSubring (L).maximalIdeal := (L).henselianRing
  obtain ⟨a,ha,_⟩ := HenselianRing.is_henselian f hm 0 hr hs
  have he : a^2+a = c := by simpa [f, IsRoot.def, sub_eq_zero] using ha
  have he' : (a:K)^2+a = z := congrArg Subtype.val he
  unfold z at he'
  rw [eq_div_iff h4] at he'
  exact ⟨1+2*(a:K),by linear_combination -he'⟩

theorem reads_close {σ : Gal(AlgebraicClosure K/K)} {a x : K} {e : ZMod 2}
    (h : Reads σ x e) (hc : v (a-x) < v 4 * v x) : Reads σ a e := by
  have hp : 0 < v x := pos_of_mul_pos_right (zero_le.trans_lt hc) zero_le
  have hx : x ≠ 0 := fun he => hp.ne' (by rw [he,map_zero])
  have hsq : IsSquare (a/x) := by
    apply deep_square v
    rw [div_sub_one hx,map_div₀,div_lt_iff₀ hp]
    exact hc
  simpa only [mul_div_cancel₀ _ hx] using reads_times_square h hsq

end Labels

namespace Data
open Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem tameUnit_nonsquare (k : Fin 3) :
    ResidueNonsquare (compVal (D.tmPlace k)) (D.tameUnit k : completion (D.tmPlace k)) := by
  apply residue_test _ (D.tameUnit_val k) (if k=0 then 4 else 2)
  · rw [residue_card,D.tmPlace_norm]
    split <;> decide
  change compVal (D.tmPlace k)
    ((algebraMap B _ (D.tmUnit k)) ^ (if k=0 then 4 else 2) - 1) = 1
  rw [← map_pow,← map_one (algebraMap B (completion (D.tmPlace k))),← map_sub,
    compVal_apply,tmUnit]
  split
  · rename_i hk
    subst k
    rw [show (1+D.i)^4 - 1 = -5 by linear_combination (D.i^2+4*D.i+5)*D.i_sq,
      Valuation.map_neg,D.tm_five]
    simp
  · rename_i hk
    rw [show (2:B)^2 - 1 = 3 by norm_num,D.tm_three]
    simp [hk]

end Data
end UnitDistance.MixedTower.Base
