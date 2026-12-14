module

public import UnitDistance.MixedTower.Groups.Dot

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Semantic interpretation of the packed annihilator checks -/

namespace UnitDistance.MixedTower.Groups.Binary

def test2 (z : ℕ) : Bool := qb.all (fun j => decide (pair2 z j.1 = 0))

def test3 (z : ℕ) : Bool :=
  qb.all (fun j => zero2 11 1 z j.1 && zero2 1 11 z j.1) &&
  cb.all (fun w => decide (pair3 z w = 0))

def test4 (z : ℕ) : Bool :=
  qb.all (fun j => zero2 121 1 z j.1 && zero2 1 121 z j.1 && zero2 11 11 z j.1) &&
  cb.all (fun w => zero3 11 1 z w && zero3 1 11 z w) &&
  db.all (fun d => decide (pair4 z d = 0))

theorem test2_ok (z : ℕ) (h : test2 z) : ∀ j ∈ qInit cols, dot2 z j.1 = 0 := by
  simp only [test2,List.all_eq_true,decide_eq_true_eq] at h
  rw [← readQ,all_map]
  exact fun j hj => (dot2_read z j.1).trans (h j hj)

theorem test3_ok (z : ℕ) (h : test3 z) : Reading.CubicTop (dot3 z) := by
  simp only [test3,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  constructor
  · rw [← readQ,all_map]
    exact fun j hj => left3 (h.1 j hj).1
  · rw [← readQ,all_map]
    exact fun j hj => right3 (h.1 j hj).2
  · rw [← readC,all_map]
    exact fun w hw => (dot3_read z w).trans (h.2 w hw)

theorem test4_ok (z : ℕ) (h : test4 z) : Reading.QuarticTop (dot4 z) := by
  simp only [test4,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  constructor
  · rw [← readQ,all_map]
    intro j hj
    obtain ⟨⟨hl,hr⟩,hm⟩ := h.1.1 j hj
    exact ⟨ll hl,rr hr,lr hm⟩
  · rw [← readC,all_map]
    exact fun w hw => left4 (h.1.2 w hw).1
  · rw [← readC,all_map]
    exact fun w hw => right4 (h.1.2 w hw).2
  · rw [← readD,all_map]
    exact fun d hd => (dot4_read z d).trans (h.2 d hd)

end UnitDistance.MixedTower.Groups.Binary
