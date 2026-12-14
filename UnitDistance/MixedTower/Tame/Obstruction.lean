module

public import UnitDistance.MixedTower.Tame.Normalize

@[expose] public section
set_option maxHeartbeats 1000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The tame relation blocks a triangular lift
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open Relations ClassTwo

theorem blocked (j : Place) {A : Type} [Group A] [TopologicalSpace A]
    (x : Len j → A) {q : ℕ} (ho : Odd q) (h : Pair q (x (mark j)) (x (last j))) :
    BlocksLift j x := by
  intro π hπ
  let t := x (mark j)
  let f := x (last j)
  have ht : left j (π t).base = 0 := by rw [hπ,at_left,if_neg (different j)]
  have hu : right j (π t).base = 1 := by rw [hπ,at_right]
  have hf : left j (π f).base = 1 := by rw [hπ,at_left,if_pos rfl]
  have hz : ∀ a : F, a + a = 0 := by decide +kernel
  have he : π t ^ 2 = 1 := by
    rw [pow_two]
    apply GroupModel.ext
    · rw [GroupModel.mul_base]
      funext k
      exact hz _
    · rw [GroupModel.mul_central,law_apply,ht,zero_mul,add_zero,hz]
      rfl
  have hr : π f * π t = π t ^ q * π f := h.relation (finite_basis (H_two j)) π
  obtain ⟨k,rfl⟩ := ho
  rw [pow_succ,pow_mul,he,one_pow,one_mul] at hr
  have hc := congrArg GroupModel.central hr
  rw [GroupModel.mul_central,GroupModel.mul_central,law_apply,law_apply,ht,hf,hu,
    one_mul,zero_mul,add_zero,add_comm (π t).central] at hc
  exact one_ne_zero (left_eq_add.mp hc.symm)

end UnitDistance.MixedTower.Tame
