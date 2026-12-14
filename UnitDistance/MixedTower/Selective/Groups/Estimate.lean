module

public import UnitDistance.MixedTower.Selective.Groups.Price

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

namespace Stage

variable {A : Dyadics} (s : Stage A G) [Finite G]

def offset (j : Index) : G :=
  match j with
  | .inl i => s.r i
  | .inr _ => 1

omit [Finite G] in
theorem selected_offset (j : Index) (hj : flag j = true) :
    move (s.f j) (s.offset j) (rotor A j) ∈ s.S := by
  rcases j with i|j
  · exact s.selected i hj
  · contradiction

def space (a : Block G) (j : Index) :=
  productRows (s.f j) a.M (cycles (localGen A j))

theorem estimate (a : Block G) (ha : a.Fits ⊥ s.S) (j : Index) :
    ∃ Y : Submodule K (Fin (arity j) → R G),
      s.space a j ≤ Y ∧
      (flag j = true → ∃ v, foxMap K _ (localGen A j) v = letter (rotor A j) ∧
        ∀ m ∈ a.part s.U, act (s.f j) (m * delta K (s.offset j)) v ∈ Y) ∧
      τ * mass (row G _) Y (Nat.card G) τ ≤ price j * mass (Fil G) a.M (Nat.card G) τ := by
  have h := local_cost s.two (localIsTwo A j) s.window ha (s.strict j) (s.hit j)
    (rotor_sq A j) (rotor_degree A j) (detected_end s.detected j) (localGen A j)
    (localGen_top A j) s.base_good (s.local_good j)
  rw [Fintype.card_fin,s.local_mass] at h
  by_cases hj : flag j = true
  · have hp := P_Q j hj
    have hQ := (s.local_mass j).trans hp
    obtain ⟨v,hv,hv'⟩ := lift_boundary (localGen A j) (localGen_top A j)
      (n := 3) (a := letter (rotor A j)) (rotor_degree A j)
    obtain ⟨Z,hZ,hZ'⟩ := move_cost s.two (localIsTwo A j) s.window ha s.norm s.low
      s.T_le s.card (s.strict j) (s.hit j) (s.offset j) (s.selected_offset j hj)
      (rotor_sq A j) (rotor_degree A j) (detected_end s.detected j) (localGen A j)
      (localGen_top A j) v hv' hv s.base_good (s.local_good j) (hQ.trans_lt Q_small)
    refine ⟨s.space a j ⊔ Z, le_sup_left,fun _ => ⟨v,hv',hZ'⟩,?_⟩
    rw [hp] at h
    rw [hQ] at hZ
    have hs := (s.base_good.vec (Fin (arity j))).sup (s.space a j) Z
    refine (mul_le_mul_of_nonneg_left hs τ_pos.le).trans ?_
    rw [mul_add,price,ite_eq_left hj]
    refine (add_le_add h hZ).trans ?_
    rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (s.base_good.nonneg _)
    change (arity j : ℝ)*τ - 1 + _ + _ ≤
      (arity j : ℝ)*τ - 1 + 1 / P j + penalty
    rw [hp,penalty,add_div]
    have he : (if rotor A j = 1 then (0 : ℝ) else τ^12) / Q ≤ τ^12/Q :=
      div_le_div_of_nonneg_right (by split <;> first | exact le_rfl | exact (pow_pos τ_pos _).le) Q_pos.le
    linarith
  · have hf : flag j = false := Bool.eq_false_iff.mpr hj
    refine ⟨s.space a j,le_rfl,fun ht => (hj ht).elim,?_⟩
    rw [price,ite_eq_right hj,add_zero]
    rw [ite_eq_left (rotor_off A j hf),add_zero] at h
    exact h

theorem family (a : Block G) (ha : a.Fits ⊥ s.S) :
    ∃ X : Family G, (∀ j, s.major a X j) ∧ (∀ i, quaternion i = true → s.extra a X i) ∧
    τ * (∑ j, mass (row G (Fin (arity j))) (X j) (Nat.card G) τ) ≤
      (∑ j, price j) * mass (Fil G) a.M (Nat.card G) τ := by
  choose X hX hY hZ using s.estimate a ha
  refine ⟨X,hX,fun i => hY (dy i),?_⟩
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => hZ i)

end Stage
end UnitDistance.MixedTower.Selective
