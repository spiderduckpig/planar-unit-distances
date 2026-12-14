module

public import UnitDistance.MixedTower.Selective.Groups.Pool

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open JenningsCollection

variable {G : Type} [Group G]

/-! The top homogeneous product in the subgroup algebra is fixed on both
sides by the subgroup. Its line over the prime field has one nonzero point,
so normalizing the subgroup also fixes the product by conjugation. -/

namespace Block
variable {b : Block G} {S : Subgroup G}

theorem eq_max {z : b.Choice} (hz : b.maxWt ≤ b.wt z) : z = fun _ => true := by
  funext i
  by_contra hi
  have h : b.wt z < b.maxWt := by
    simp only [wt,binaryWeight,maxWt,ite_true]
    refine Finset.sum_lt_sum (fun j _ => by split <;> simp) ⟨i,Finset.mem_univ _,?_⟩
    rw [if_neg hi]
    exact b.pos i
  exact h.not_ge hz

variable [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.e_ne (hb : b.Fits ⊥ S) : b.e ≠ 0 := (hb.indep hG).ne_zero _

include hG in
theorem Fits.kill (hb : b.Fits ⊥ S) {a : R G} (ha : a ∈ pool S) (ha' : a ∈ Fil G 1) :
    b.e * a = 0 := by
  have hm : b.e * a ∈ pool S ⊓ Fil G (b.maxWt+1) :=
    ⟨pool.mul (hb.mon_pool _) ha,mul_mem_add K G b.e_mem ha'⟩
  rwa [hb.pool_bot hG,Submodule.mem_bot] at hm

include hG in
theorem Fits.absorb (hb : b.Fits ⊥ S) {a : R G} (ha : a ∈ pool S) :
    b.e * a = (augmentation K G a) • b.e := by
  have hx := hb.kill hG ((pool S).sub_mem ha
    ((pool S).smul_mem (augmentation K G a) pool.one)) (by
      rw [Fil,power_one,LinearMap.mem_ker]
      simp)
  rwa [mul_sub,mul_smul_comm,mul_one,sub_eq_zero] at hx

include hG in
theorem Fits.fix (hb : b.Fits ⊥ S) {x : G} (hx : x ∈ S) :
    b.e * delta K x = b.e := by
  rw [hb.absorb hG (pool.basic hx),augmentation_delta,one_smul]

include hG in
theorem Fits.unique (hb : b.Fits ⊥ S) {a : R G}
    (ha : a ∈ pool S) (hf : a ∈ Fil G b.maxWt) (hn : a ≠ 0) : a = b.e := by
  have hm : a ∈ pool S ⊓ Fil G b.maxWt := ⟨ha,hf⟩
  rw [hb.pool_fil hG] at hm
  have hle : Submodule.span K {x | ∃ z, b.maxWt ≤ b.wt z ∧ x = b.mon z} ≤
      Submodule.span K {b.e} := by
    apply Submodule.span_mono
    rintro _ ⟨z,hz,rfl⟩
    rw [eq_max hz]
    exact Set.mem_singleton _
  obtain ⟨k,rfl⟩ := Submodule.mem_span_singleton.mp (hle hm)
  rcases (show ∀ x : K, x = 0 ∨ x = 1 by decide) k with rfl|rfl
  · exact (hn (zero_smul _ _)).elim
  · exact one_smul _ _

include hG in
theorem Fits.comm (hb : b.Fits ⊥ S) {u : G} (hu : u ∈ Subgroup.normalizer S) :
    delta K u * b.e = b.e * delta K u := by
  have hc (a : R G) (ha : a ∈ pool S) : delta K u * a * delta K u⁻¹ ∈ pool S := by
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x,rfl⟩ := hx
      rw [delta_mul,delta_mul]
      exact pool.basic ((Subgroup.mem_normalizer_iff.mp hu x.val).mp x.property)
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      rw [mul_add,add_mul]
      exact (pool S).add_mem h₁ h₂
    | smul r _ _ h =>
      rw [mul_smul_comm,smul_mul_assoc]
      exact (pool S).smul_mem _ h
  have he : delta K u * b.e * delta K u⁻¹ = b.e := by
    apply hb.unique hG (hc _ (hb.mon_pool _))
    · exact mul_mem_right K G _ _ _ (mul_mem_left K G _ _ _ b.e_mem)
    · intro h
      have h' := congrArg (fun a => delta K u⁻¹ * a * delta K u) h
      apply hb.e_ne hG
      simp [←mul_assoc] at h'
      simpa [e,mul_assoc] using h'
  simpa [mul_assoc] using congrArg (fun a => a * delta K u) he

end Block
end UnitDistance.MixedTower.Selective
