module

public import UnitDistance.MixedTower.Base.Conjugation.Matrix

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Action on the full elementary quotient
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Data

open Conjugation UnitDistance.Multiquadratic

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem conjugate_action (g : Γ B) (k : Fin 11) :
    g (D.JΩ (D.root k)) =
      binarySign ((D.χ (D.σ g)).toAdd k) * D.JΩ (D.root k) := by
  have h := congrArg D.JΩ (D.χ_action (D.σ g) k)
  rw [D.σ_apply,D.JΩ_sq,map_mul,binarySign,map_intCast,← binarySign] at h
  exact h

theorem conjugate_product_fixed (g : Γ B) (k : Fin 11) :
    g (D.JΩ (D.root k) * ∏ i ∈ mask k, D.root i) =
      D.JΩ (D.root k) * ∏ i ∈ mask k, D.root i := by
  obtain ⟨a,ha⟩ := D.conjugate_square k
  have hs : (D.JΩ (D.root k) * ∏ i ∈ mask k, D.root i)^2 = (algebraMap B _ a)^2 := by
    rw [mul_pow,← map_pow,D.root_sq,D.JΩ_base,← Finset.prod_pow]
    simp only [D.root_sq,← map_prod,← map_mul,ha]
    rw [map_mul,sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h|h <;> rw [h] <;> simp

theorem χ_σ (g : Γ B) (k : Fin 11) :
    (D.χ (D.σ g)).toAdd k = ∑ i ∈ mask k, (D.χ g).toAdd i := by
  have h := D.conjugate_product_fixed g k
  rw [map_mul,D.conjugate_action,map_prod] at h
  simp only [D.χ_action,Finset.prod_mul_distrib] at h
  have sign_prod (T : Finset (Fin 11)) :
      (∏ i ∈ T, binarySign (E := Omega B) ((D.χ g).toAdd i)) =
        binarySign (∑ i ∈ T, (D.χ g).toAdd i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,binarySign_add]
  rw [sign_prod] at h
  let y := D.JΩ (D.root k) * ∏ i ∈ mask k, D.root i
  have hy : y ≠ 0 := mul_ne_zero ((map_ne_zero _).mpr (D.root_ne k))
    (Finset.prod_ne_zero_iff.mpr fun i _ => D.root_ne i)
  let b := binarySign (E := Omega B) ((D.χ (D.σ g)).toAdd k)
  let c := binarySign (E := Omega B) (∑ i ∈ mask k, (D.χ g).toAdd i)
  have hh : b*c = 1 := by
    apply mul_right_cancel₀ hy
    rw [one_mul]
    calc
      b*c*y = (b * D.JΩ (D.root k)) * (c * ∏ i ∈ mask k, D.root i) := by unfold y; ring
      _ = y := h
  apply binarySign_injective (E:=Omega B)
  change b = c
  apply mul_right_cancel₀ (show c ≠ 0 from binarySign_ne_zero _)
  rw [hh,← sq,binarySign_sq]

theorem χ_σ_basis (x : Γ B) (k : Fin 11)
    (h : (D.χ x).toAdd = Groups.bits (2^k.val)) :
    (D.χ (D.σ x)).toAdd = Groups.bits (Groups.J k) := by
  funext i
  rw [D.χ_σ,h]
  simp only [basis_bit,Finset.sum_ite_eq',mask,Finset.mem_filter,Finset.mem_univ,true_and]
  exact (by decide : ∀ a : ZMod 2, (if a=1 then 1 else 0) = a) _

end UnitDistance.MixedTower.Base.Data
