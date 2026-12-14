module

public import UnitDistance.MixedTower.Base.Conjugation.Absolute
public import UnitDistance.MixedTower.Groups.Signature

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-!
# Conjugate square classes and the action on Kummer generators
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open UnitDistance.Multiquadratic UnitDistance.MixedTower.Sieve

namespace Conjugation

def witness : Fin 11 → Oct := ![
  12^3 * coords 0 (-1) (-1) (-1) 1 1 0 0,
  12^3 * coords 0 (-1) 1 1 (-1) 1 0 0,
  12^2 * coords (-1) 0 0 (-2) 1 1 0 0,
  12^2 * coords (-1) 0 0 0 0 0 0 0,
  12^3 * coords 0 (-1) 0 0 0 1 0 0,
  12^6 * coords (-9) (-6) 2 (-1) 3 0 (-2) 1,
  12^5 * coords (-6) 7 4 2 (-4) (-1) 0 2,
  12^5 * coords (-1) 7 (-5) 0 1 (-5) 1 0,
  12^5 * coords (-5) 6 4 2 (-4) (-1) 0 2,
  12^6 * coords 7 22 (-13) 3 (-3) (-10) 5 (-1),
  12^7 * coords (-6) (-1) 1 1 0 (-1) (-1) 1]

def mask (k : Fin 11) := Finset.univ.filter (fun i : Fin 11 => Groups.bits (Groups.J i) k = 1)

theorem certificate (k : Fin 11) :
    rad k (-iC) rC uC (-vC) * (∏ i ∈ mask k, 144*unitC i) = witness k ^ 2 := by
  fin_cases k <;> decide +kernel

theorem basis_bit (k i : Fin 11) :
    Groups.bits (2^k.val) i = if i=k then 1 else 0 := by
  exact (by decide +kernel : ∀ k i : Fin 11, Groups.bits (2^k.val) i =
    if i=k then 1 else 0) k i

end Conjugation

namespace Data

open Conjugation
variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem conjugate_square (k : Fin 11) :
    IsSquare (D.j (D.d k) * ∏ i ∈ mask k, D.d i) := by
  let f := (algebraMap (NumberField.RingOfIntegers B) B).comp D.eval8
  have hi : f iC = D.i := by simp [f,D.eval_iC]
  have hr : f rC = D.r := by simp [f,D.eval_rC]
  have hu : f uC = D.u := by simp [f,D.eval_uC]
  have hv : f vC = D.v := by simp [f,D.eval_vC]
  have he (i : Fin 11) : f (144*unitC i) = D.d i := by
    rw [← unitC_spec,map_rad,hi,hr,hu,hv]
    rfl
  have hj : D.j (D.d k) = rad k (-D.i) D.r D.u (-D.v) := by
    change D.j.toRingEquiv.toRingHom (rad k D.i D.r D.u D.v) = _
    rw [map_rad]
    change rad k (D.j D.i) (D.j D.r) (D.j D.u) (D.j D.v) = _
    rw [D.j_i,D.j_r,D.j_u,D.j_v]
  have h := congrArg f (certificate k)
  rw [map_mul,map_rad,map_neg,map_neg,hi,hr,hu,hv,map_prod,map_pow,← hj] at h
  refine ⟨f (Conjugation.witness k),?_⟩
  simpa only [he,sq] using h

end Data
end UnitDistance.MixedTower.Base
