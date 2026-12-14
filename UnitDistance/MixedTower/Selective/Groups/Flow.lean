module

public import UnitDistance.MixedTower.Selective.Groups.Obstruction

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open Groups.Blocks
open FilteredHilbert

variable {G : Type} [Group G]

variable {S : Subgroup G} {a : Block G} [Finite G] (g : Letters → G)

def flow (a : Block G) (w : SourceWords) := a.e • completedFoxDerivative G g w

theorem flow_mul (a : Block G) (u v : SourceWords) :
    flow g a (u*v) = flow g a u +
      (a.e * delta K (completedWordEvaluation G g u)) • completedFoxDerivative G g v := by
  funext i
  simp only [flow,Pi.smul_apply,Pi.add_apply,smul_eq_mul,completedFoxDerivative_mul,
    mul_add,mul_assoc]

variable (hG : IsPGroup 2 G) (ha : a.Fits ⊥ S)
include hG ha

theorem flow_add (u v : SourceWords) (hu : completedWordEvaluation G g u ∈ S) :
    flow g a (u*v) = flow g a u + flow g a v := by
  rw [flow_mul,ha.fix hG hu]
  rfl

theorem flow_conj (u v : SourceWords)
    (h : completedWordEvaluation G g (u*v*u⁻¹) ∈ S) :
    flow g a (u*v*u⁻¹) =
      (a.e * delta K (completedWordEvaluation G g u)) • completedFoxDerivative G g v := by
  have he := flow_add g hG ha (u*v*u⁻¹) u h
  rw [inv_mul_cancel_right,flow_mul,add_comm (flow g a u)] at he
  exact (add_right_cancel he).symm

def goodWords (Z : Submodule K (Edges G)) : Subgroup SourceWords where
  carrier := {w | completedWordEvaluation G g w ∈ S ∧ flow g a w ∈ Z}
  one_mem' := by simp [flow]
  mul_mem' {u v} hu hv := by
    refine ⟨?_,?_⟩
    · rw [completedWordEvaluation_mul]
      exact S.mul_mem hu.1 hv.1
    · rw [flow_add g hG ha u v hu.1]
      exact Z.add_mem hu.2 hv.2
  inv_mem' {u} hu := by
    refine ⟨?_,?_⟩
    · rw [completedWordEvaluation_inv]
      exact S.inv_mem hu.1
    · have he := flow_add g hG ha u u⁻¹ hu.1
      rw [mul_inv_cancel,show flow g a 1 = 0 by simp [flow]] at he
      rw [eq_neg_of_add_eq_zero_right he.symm]
      exact Z.neg_mem hu.2

theorem goodWords_closed (Z : Submodule K (Edges G)) :
    IsClosed (goodWords g hG ha Z : Set SourceWords) := by
  let B : Set (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (FoxAffine K G (ι := Letters)))) :=
    {u | u.right ∈ S ∧ a.e • u.left.toAdd ∈ Z}
  exact (isClosed_discrete B).preimage (completedFoxLift G g).hom.continuous_toFun

end UnitDistance.MixedTower.Selective
