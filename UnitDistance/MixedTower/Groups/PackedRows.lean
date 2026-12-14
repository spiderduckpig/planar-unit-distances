module

public import UnitDistance.MixedTower.Groups.Packing
public import UnitDistance.MixedTower.Groups.Rank

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # The actual packed relation rows -/

namespace UnitDistance.MixedTower.Groups.Binary

def qb := quadRows (fun x => ten 11 11 x x) r11 label

def cb := cubicRows (fun x y z => r12 x (r11 y z)) label

def db := quarticRows (fun x => ten 121 121 (ten 11 11 x x) (ten 11 11 x x))
  (fun x y => ten 121 121 (r11 x y) (r11 x y))
  (fun x y z t => r13 x (r12 y (r11 z t)))
  (fun x y z t => r22 (r11 x y) (r11 z t)) label

theorem readQ : qb.map (fun j => (mat j.1,j.2)) = qInit cols := by
  simp only [qb,qInit,quadRows,map_flat,map_cond,List.map_append,List.map_cons,
    List.map_nil,List.map_map,Function.comp_def,ten11,read11]
  rfl

theorem readC : cb.map cube = cInit cols := by
  simp only [cb,cInit,cubicRows,map_flat,map_cond,List.map_append,List.map_cons,List.map_nil,
    read12,read11]
  rfl

theorem readD : db.map quart = dInit cols := by
  simp only [db,dInit,quarticRows,map_flat,map_cond,List.map_append,List.map_cons,List.map_nil,
    ten11,ten22,read11,read12,read13,read22]
  rfl

def coord (i : Letters) := 2^i.val

@[simp] theorem coord_read (i : Letters) : vec (coord i) = e i := by
  funext j
  simp [coord,e,vec,bit,Nat.testBit_two_pow,Pi.single_apply,Fin.ext_iff,eq_comm]

def shift (j : ℕ × ℕ) : List ℕ :=
  ((kept 0).map fun i => ten 11 121 (coord i) j.1) ++
  ((kept j.2).map fun i => ten 121 11 j.1 (coord i))

def third := qb.flatMap shift ++ cb

theorem readThird : third.map cube = thirdSystem := by
  simp only [third,thirdSystem,← readQ,← readC,List.map_append,map_flat,List.flatMap_map,
    shift,shifts,List.map_map,Function.comp_def,ten12,ten21,coord_read]

theorem readSecond : (qb.map Prod.fst).map mat = (qInit cols).map Prod.fst := by
  rw [← readQ,List.map_map,List.map_map]
  rfl

def basis (s : List ℕ) (k : ℕ) : List ℕ := s ++ (kept k).map coord

theorem basis_complete (s : List ℕ) (k : ℕ) (h : Full ((basis s k).map vec))
    (hd : (basis s k).length = 11) : complete (s.map vec) k := by
  have he := h.spans (by simp [hd,V,Letters])
  simpa [complete,basis,List.map_map,Function.comp_def] using he

end UnitDistance.MixedTower.Groups.Binary
