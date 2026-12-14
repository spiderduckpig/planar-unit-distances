module

public import UnitDistance.MixedTower.Groups.Readings

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

private theorem elementary_directions {P : Type} [Group P] (d : ℕ)
    (f : Elementary.D d →* P) (hs : (List.finRange d).Pairwise (· < ·))
    (h : Tier.Sep f (Elementary.gen d) 1 d) :
    Nonempty (Fox.Directions f (fun _ : Fin d => 1)) := by
  refine ⟨(show Frame f (fun _ : Fin d => 1) (Elementary.gen d) from ?_).directions⟩
  refine ⟨(Elementary.card d).symm,hs,fun _ _ _ => le_rfl,fun _ => le_rfl,?_,?_⟩
  · simp
  · intro i
    obtain ⟨p,hp⟩ := h i i.isLt
    exact ⟨p,(hp i).trans (if_pos rfl),fun j hij _ => (hp j).trans (if_neg hij.ne')⟩

variable {A : Dyadics} {L : Lifts}

/-- Every prescribed local group retains its entire dimension filtration. -/
theorem detected (h : Realizes L) (hn : Native A L) : Detected A (Test.map A L) := by
  rintro (i|i|i)
  · exact Tier.directions (quaternion i) (Test.map A L (dy i)) (localGen A (dy i))
      (by
        change _ = Nat.card (A.G i)
        rw [(A.data i).card]
        cases quaternion i <;> rfl)
      (Tier.sep1 h hn (dy i)) (Tier.sep2 h hn i) (Tier.sep3 h hn i) (Tier.sep4 h hn i)
  · exact elementary_directions 2 (Test.map A L (tame i)) (by decide) (Tier.sep1 h hn _)
  · exact elementary_directions 1 (Test.map A L (seven i)) (by decide) (Tier.sep1 h hn _)

def detector (h : Realizes L) (hn : Native A L) : Model A L (Test.Q A L) :=
  Test.model hn (detected h hn)

theorem infinite (h : Realizes L) (hn : Native A L) : Infinite (Cut A L) :=
  (detector h hn).infinite h hn

theorem injective_of_detected {P : Type} [Group P] {f : ∀ j : Index, LocalGroup A j →* P}
    (h : Detected A f) (j : Index) : Function.Injective (f j) := by
  intro x y e
  obtain ⟨F⟩ := h j
  have hm := F.reflect (Nat.card (LocalGroup A j) + 1) (by omega) (x*y⁻¹)
    (by rw [map_mul,map_inv,e,mul_inv_cancel]; exact Subgroup.one_mem _)
  rw [dimensionSubgroup_eq_bot_of_card_le _ 2 (localIsTwo A j) _ (Nat.le_succ _),
    Subgroup.mem_bot] at hm
  exact mul_inv_eq_one.mp hm

theorem test_injective (h : Realizes L) (hn : Native A L) (j : Index) :
    Function.Injective (Test.map A L j) := injective_of_detected (detected h hn) j

end UnitDistance.MixedTower.Groups
