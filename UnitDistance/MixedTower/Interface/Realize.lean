module

public import UnitDistance.MixedTower.Interface.Rows
public import UnitDistance.MixedTower.Groups.Infinite

@[expose] public section
set_option maxHeartbeats 2900000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Realizing the mixed presentation in arithmetic

Six independent obstructions account for the six relations in the
minimal presentation. The seventh place supplies the stated tame word.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface.Rows

open Relations Groups

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} (R : Rows D)

theorem marks (j : Relations.Place) : Marked D R.A j (R.a (place j)) := by
  fin_cases j
  · apply marked D R.A 0 (R.r 0).x (R.r 0).gen _ (restrict (D.dyPlace 0))
      (R.dyMap 0) (R.dy_gen 0)
    exact (R.r 0).blocks 0 (R.r 0).x (R.r 0).gen rfl (fun k => ⟨k,rfl,Iff.rfl⟩)
  · apply marked D R.A 1 (R.r 1).x (R.r 1).gen _ (restrict (D.dyPlace 1))
      (R.dyMap 1) (R.dy_gen 1)
    exact (R.r 1).blocks 1 (R.r 1).x (R.r 1).gen rfl (fun k => ⟨k,rfl,Iff.rfl⟩)
  · apply marked D R.A 2 (R.r 2).x (R.r 2).gen _ (restrict (D.dyPlace 2))
      (R.dyMap 2) (R.dy_gen 2)
    exact (R.r 2).blocks 2 (R.r 2).x (R.r 2).gen rfl (fun k => ⟨k,rfl,Iff.rfl⟩)
  · apply marked D R.A 3 (R.r 3).x (R.r 3).gen _ (restrict (D.dyPlace 3))
      (R.dyMap 3) (R.dy_gen 3)
    exact (R.r 3).blocks 3 (R.r 3).x (R.r 3).gen rfl (fun k => ⟨k,rfl,Iff.rfl⟩)
  · let r := Tame.row D 0
    exact marked D R.A 4 r.x r.gen (Tame.blocked 4 r.x (Tame.size_odd 0) r.pair)
      (restrict (D.tmPlace 0)) (r.map R.A) (r.letters R.A)
  · let r := Tame.row D 2
    exact marked D R.A 5 r.x r.gen (Tame.blocked 5 r.x (Tame.size_odd 2) r.pair)
      (restrict (D.tmPlace 2)) (r.map R.A) (r.letters R.A)

theorem realized :
    ∃ (P : Presentation D) (L : Lifts), Nonempty (Covers P R.A L R.a) :=
  realize D R.A R.a R.labels R.marks R.tame_rel

theorem infinite :
    ∃ (P : Presentation D) (L : Lifts) (_ : Covers P R.A L R.a), Infinite (Cut R.A L) := by
  obtain ⟨P,L,⟨C⟩⟩ := R.realized
  exact ⟨P,L,C,Groups.infinite C.h C.hn⟩

end UnitDistance.MixedTower.Interface.Rows
