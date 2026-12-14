module

public import UnitDistance.MixedTower.Tame.Finite
public import UnitDistance.MixedTower.Tame.Stage

@[expose] public section
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A generating tame pair in the absolute group

Adjoin a unit radical to every finite test. Its stabilizer then picks
out the inertia direction consistently as the tests vary.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open ProCGroups.ProC ArithmeticProP Relations LocalFieldTheory
open scoped ValuativeRel
open ValuationTheory.DiscreteValuationField

variable {K : Type} [Field K] [CharZero K] [ValuativeRel K]
  [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem absolute_pair (q : ℕ) (hq : Nat.card (localCompleteDVF K).residueField = q)
    (ho : Odd q) {u : K} (hu : (localCompleteDVF K).valuation u = 1)
    (r : AlgebraicClosure K) (hr : r^2 = algebraMap K (AlgebraicClosure K) u)
    (hr0 : r ≠ 0) :
    ∃ t f : Gal(AlgebraicClosure K/K), t r = r ∧ Pair q t f := by
  classical
  obtain ⟨η,hη⟩ := root_char hr hr0
  let S : Set Gal(AlgebraicClosure K/K) := {g | g r = r}
  have hc : IsClosed S := by
    have he : S = η ⁻¹' {1} := Set.ext fun g => (hη g).symm
    rw [he]
    exact isClosed_singleton.preimage η.continuous
  apply compact q S hc
  intro T
  obtain ⟨E,res,hs,ha,hk,hm,hG⟩ := stage T r η hη
  let x : E := ⟨r,hm⟩
  have hx : x^2 = algebraMap K E u := by
    apply Subtype.ext
    exact hr
  let : (localCompleteDVF K).valuation.HasExtension
      (chosenLocalExtensionCompleteDVF K E).valuation :=
    chosenLocalExtensionCompleteDVF_hasExtension K E
  obtain ⟨t',f',ht',hrel,hgen⟩ :=
    finite_pair (localCompleteDVF K) (chosenLocalExtensionCompleteDVF K E)
      q hq ho hG hu x hx
  obtain ⟨t,rfl⟩ := hs t'
  obtain ⟨f,rfl⟩ := hs f'
  refine ⟨t,f,(ha t x).symm.trans (congrArg Subtype.val ht'),?_,?_⟩
  · rw [← map_pow,← map_mul,← map_mul]
    apply HomKernelTransfer.eq_of_eq res _ hk
    rw [map_mul,map_mul,map_pow,hrel]
  · intro g
    have hg : res g ∈ Subgroup.closure (res '' ({t,f} : Set _)) := by
      rw [Set.image_insert_eq,Set.image_singleton,hgen]
      exact Subgroup.mem_top _
    simpa only [Set.image_insert_eq,Set.image_singleton] using
      HomKernelTransfer.mem_closure_image res _ hk hg

end UnitDistance.MixedTower.Tame
