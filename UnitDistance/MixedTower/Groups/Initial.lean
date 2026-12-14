module

public import UnitDistance.MixedTower.Groups.Rows

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Initial tensors and their invariance under higher generator terms
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open scoped commutatorElement

theorem map_flat {α β γ : Type} (s : List α) (f : α → List β) (g : β → γ) :
    (s.flatMap f).map g = s.flatMap (fun i => (f i).map g) := by
  induction s <;> simp_all

theorem map_cond {α β : Type} (b : Prop) [Decidable b] (x : α) (g : α → β) :
    (if b then [] else [x]).map g = if b then [] else [g x] := by split <;> rfl

variable (Y : Family M)

theorem q_initial :
    (qRows Y).map (fun j => (j.1.b,j.2)) = qInit (familyMap M.a Y) := by
  simp only [qRows,qInit,quadRows,map_flat,map_cond,List.map_append,List.map_cons,
    List.map_nil,List.map_map,Function.comp_def,Jet.sq_b,Jet.br_b]
  rfl

theorem c_initial :
    (cRows Y).map Jet.c = cInit (familyMap M.a Y) := by
  simp only [cRows,cInit,cubicRows,map_flat,map_cond,List.map_append,List.map_cons,
    List.map_nil,Jet.br_c,M.comm_a,M.comm_b,t21_zero_right,t12_zero_left,zero_add,add_zero]
  rfl

theorem d_initial :
    (dRows Y).map Jet.d = dInit (familyMap M.a Y) := by
  simp only [dRows,dInit,quarticRows,map_flat,map_cond,List.map_append,List.map_cons,
    List.map_nil,Jet.sq_d,Jet.br_d,M.square,M.comm_a,M.comm_b,M.comm_c _ _ (M.comm_a _ _),
    br11,t11_zero_left,t11_zero_right,t13_zero_left,t22_zero_left,t22_zero_right,
    t31_zero_right,zero_add,add_zero]
  rfl

theorem c_low : ∀ j ∈ cRows Y, j.b = 0 := by
  rw [cRows,cubic_all]
  simp [br11]

theorem d_low : ∀ j ∈ dRows Y, j.b = 0 ∧ j.c = 0 := by
  rw [dRows,quartic_all]
  simp [M.square,M.comm_b,br11]

variable {L : Lifts} (h : Realizes L)
include h

theorem q_cols :
    (qRows (X L)).map (fun j => (j.1.b,j.2)) = qInit cols := by
  rw [q_initial,first_cols h]

theorem c_cols :
    (cRows (X L)).map Jet.c = cInit cols := by rw [c_initial,first_cols h]

theorem d_cols :
    (dRows (X L)).map Jet.d = dInit cols := by rw [d_initial,first_cols h]

end UnitDistance.MixedTower.Groups
