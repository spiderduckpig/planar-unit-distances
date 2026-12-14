module

public import UnitDistance.MixedTower.Base.Seven.Frobenius

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-!
# The quadratic Frobenius criterion
-/

noncomputable section
namespace UnitDistance.MixedTower.Base

open LocalFieldTheory NumberField IsDedekindDomain UnitDistance.MixedTower.Interface

variable {B : Type} [Field B] [NumberField B]

namespace Data
open Seven

theorem frob_zero_iff (D : Data B) (v : Place B) (hv : v ∉ S B) (n : Fin 11) :
    (D.χ (Interface.restrict v (frob v))).toAdd n = 0 ↔
      IsSquare (algebraMap B (completion v) (D.d n)) := by
  let y := embed v (D.root n)
  have hy : y^2 = algebraMap (completion v) _ (algebraMap B (completion v) (D.d n)) := by
    unfold y
    rw [← embed_base,← map_pow]
    exact congrArg _ (Sqrt241.Relation.sqrtRoot_sq _)
  constructor
  · intro h
    let H := {g : Γ B | (D.χ g).toAdd n = 0}
    have hc : IsClosed H :=
      (isClosed_discrete {x : V | x.toAdd n = 0}).preimage D.χ.continuous
    have hz : Subgroup.zpowers (Interface.restrict v (frob v)) ≤
        IntermediateField.fixingSubgroup
          (IntermediateField.adjoin B ({D.root n} : Set (Omega B))) := by
      apply Subgroup.zpowers_le.mpr
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact (D.χ_zero_iff _ _).mp h
      | algebraMap x => exact AlgEquiv.commutes _ _
      | add _ _ _ _ h1 h2 => rw [map_add,h1,h2]
      | mul _ _ _ _ h1 h2 => rw [map_mul,h1,h2]
      | inv _ _ h1 => rw [map_inv₀,h1]
    have hs : (Subgroup.zpowers (Interface.restrict v (frob v)) : Set (Γ B)) ⊆ H :=
      fun g hg => (D.χ_zero_iff _ n).mpr
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp (hz hg) _
          (IntermediateField.mem_adjoin_simple_self _ _))
    have hall : ∀ g : Interface.Abs v, g y = y := by
      intro g
      have hh := (D.χ_zero_iff _ n).mp (closure_minimal hs hc (frob_closure v hv g))
      unfold y
      rw [restrict_action,hh]
    obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp
      ((InfiniteGalois.mem_bot_iff_fixed y).mpr hall)
    refine ⟨a,(algebraMap (completion v) (AlgebraicClosure (completion v))).injective ?_⟩
    rw [map_mul,ha,← sq,hy]
  · intro h
    obtain ⟨a,ha⟩ := h
    apply Interface.label
    rw [ha,← sq]
    exact Labels.reads_square _ _

end Data

namespace Seven

variable (v : Place B) {F : Type} [Field F] [Fintype F]
  (f : 𝓞 B →+* F) (hker : ∀ x, f x = 0 ↔ x ∈ v.asIdeal)

include hker in
omit [Fintype F] in
theorem comp_zero_iff (x : 𝓞 B) :
    f x = 0 ↔ compVal v (algebraMap B _ (x:B)) < 1 := by
  rw [compVal_apply,hker,v.valuation_lt_one_iff_mem]

include hker in
omit [Fintype F] in
theorem comp_unit_iff (x : 𝓞 B) :
    f x ≠ 0 ↔ compVal v (algebraMap B _ (x:B)) = 1 := by
  rw [compVal_apply,HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff,ne_eq,hker]

include hker in
theorem comp_square_iff (hsur : Function.Surjective f) (hF : ringChar F ≠ 2)
    (hcard : Fintype.card F = v.asIdeal.absNorm)
    (x : 𝓞 B) (hx : f x ≠ 0) :
    IsSquare (algebraMap B (completion v) (x:B)) ↔ IsSquare (f x) := by
  have hx' := (comp_unit_iff v f hker x).mp hx
  have h4 : compVal v 4 = 1 := by
    have hc : (2:F) ≠ 0 := Ring.two_ne_zero hF
    have h := (comp_unit_iff v f hker 4).mp (by
      rw [map_ofNat,show (4:F) = 2^2 by norm_num]
      exact pow_ne_zero _ hc)
    change compVal v (algebraMap B _ (algebraMap (𝓞 B) B 4)) = 1 at h
    rwa [map_ofNat,map_ofNat] at h
  constructor
  · intro h
    by_contra hn
    let n := Fintype.card F / 2
    have he : f (x^n-1) ≠ 0 := by
      rw [map_sub,map_pow,map_one,sub_ne_zero]
      exact mt (FiniteField.isSquare_iff hF hx).mpr hn
    have hval := (comp_unit_iff v f hker _).mp he
    change compVal v (algebraMap B _ (algebraMap (𝓞 B) B (x^n-1))) = 1 at hval
    rw [map_sub,map_pow,map_one,map_sub,map_pow,map_one] at hval
    have hc : Nat.card (localCompleteDVF (completion v)).residueField = 2*n+1 := by
      rw [residue_card,← hcard]
      have := FiniteField.odd_card_of_char_ne_two hF
      unfold n
      omega
    exact (Labels.residue_test _ hx' n hc hval).nonsquare h
  · rintro ⟨y,hy⟩
    obtain ⟨a,rfl⟩ := hsur y
    have ha : f a ≠ 0 := fun h => hx (by rw [hy,h,zero_mul])
    have h1 := (comp_unit_iff v f hker a).mp ha
    have hd := (comp_zero_iff v f hker (x-a^2)).mp
      (by rw [map_sub,map_pow,sq,hy,sub_self])
    change compVal v (algebraMap B _ (algebraMap (𝓞 B) B (x-a^2))) < 1 at hd
    rw [map_sub,map_pow,map_sub,map_pow] at hd
    let b := algebraMap B (completion v) (a:B)
    have hb : compVal v (b^2) = 1 := by rw [map_pow,show compVal v b = 1 from h1,one_pow]
    have hb' : b^2 ≠ 0 := fun h => zero_ne_one (by rw [← hb,h,map_zero])
    have hh : IsSquare (algebraMap B (completion v) (x:B)/b^2) := by
      apply Labels.deep_square (compVal v)
      rw [div_sub_one hb',map_div₀,hb,div_one,h4]
      exact hd
    obtain ⟨z,hz⟩ := hh
    exact ⟨z*b,by rw [(div_eq_iff hb').mp hz]; ring⟩

end Seven
end UnitDistance.MixedTower.Base
