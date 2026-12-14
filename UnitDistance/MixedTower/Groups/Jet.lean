module

public import UnitDistance.MixedTower.Groups.Tensor
public import UnitDistance.MixedTower.Groups.Detector

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Translating the local equations

The difference between two Magnus expansions with the same first
coordinates has just three components. Under translation the new
constraints are left and right shifts, and the three possible placements
inside a product with two extra letters.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic Octic.Short
open scoped commutatorElement

structure Jet where
  b : U
  c : W
  d : Z

namespace Jet

def diff (x y : M) : Jet := ⟨x.b-y.b,x.c-y.c,x.d-y.d⟩

def sq (x : M) : Jet := diff (x^2) 1

def br (x y : M) : Jet := diff (x*y) (y*x)

@[simp] theorem sq_b (x : M) : (sq x).b = t11 x.a x.a := by simp [sq,diff,M.square]
@[simp] theorem sq_c (x : M) : (sq x).c = t12 x.a x.b + t21 x.b x.a := by
  simp [sq,diff,M.square]
@[simp] theorem sq_d (x : M) :
    (sq x).d = t13 x.a x.c + t22 x.b x.b + t31 x.c x.a := by simp [sq,diff,M.square]

@[simp] theorem br_b (x y : M) : (br x y).b = br11 x.a y.a := by
  simp only [br,diff,M.mul_b,br11]
  rw [add_comm y.b x.b,add_sub_add_left_eq_sub,subtract]

@[simp] theorem br_c (x y : M) : (br x y).c =
    t12 x.a y.b + t21 x.b y.a + (t12 y.a x.b + t21 y.b x.a) := by
  simp only [br,diff,M.mul_c]
  rw [add_comm y.c x.c,add_sub_add_comm,add_sub_add_comm,sub_self,zero_add,
    subtract,subtract,add_add_add_comm]

@[simp] theorem br_d (x y : M) : (br x y).d =
    t13 x.a y.c + t22 x.b y.b + t31 x.c y.a +
    (t13 y.a x.c + t22 y.b x.b + t31 y.c x.a) := by
  simp only [br,diff,M.mul_d]
  rw [add_comm y.d x.d,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm,sub_self,zero_add,
    subtract,subtract,subtract]
  abel

theorem right (x y r : M) (ha : x.a = y.a) :
    diff (x*r) (y*r) =
      ⟨(diff x y).b, (diff x y).c + t21 (diff x y).b r.a,
        (diff x y).d + t22 (diff x y).b r.b + t31 (diff x y).c r.a⟩ := by
  simp only [diff,M.mul_b,M.mul_c,M.mul_d,ha,add_sub_add_right_eq_sub]
  simp only [add_sub_add_comm,sub_self,add_zero]
  simp only [← t21_left_apply,← t22_left_apply,← t31_left_apply,map_sub]

theorem left (l x y : M) (ha : x.a = y.a) :
    diff (l*x) (l*y) =
      ⟨(diff x y).b, (diff x y).c + t12 l.a (diff x y).b,
        (diff x y).d + t13 l.a (diff x y).c + t22 l.b (diff x y).b⟩ := by
  simp only [diff,M.mul_b,M.mul_c,M.mul_d,ha,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  simp only [add_sub_add_comm,sub_self,zero_add]
  simp only [← t12_right_apply,← t13_right_apply,← t22_right_apply,map_sub]

end Jet

structure Reading where
  u : U →ₗ[K] K
  v : W →ₗ[K] K
  z : Z →ₗ[K] K

namespace Reading

variable (p : Reading)

def value (x : M) := p.u x.b + p.v x.c + p.z x.d
def test (j : Jet) := p.u j.b + p.v j.c + p.z j.d

def left (j : Jet) : V →ₗ[K] K :=
  p.v.comp (t12_left j.b) + p.z.comp (t13_left j.c)

def right (j : Jet) : V →ₗ[K] K :=
  p.v.comp (t21_right j.b) + p.z.comp (t31_right j.c)

theorem left_eq (j : Jet) (x : V) : p.left j x = p.v (t12 x j.b) + p.z (t13 x j.c) := rfl

theorem right_eq (j : Jet) (x : V) : p.right j x = p.v (t21 j.b x) + p.z (t31 j.c x) := rfl

structure Top (z : Z →ₗ[K] K) (b : U) : Prop where
  ll : ∀ x : U, z (t22 x b) = 0
  rr : ∀ x : U, z (t22 b x) = 0
  lr : ∀ x y : V, z (t31 (t12 x b) y) = 0

structure Kills (j : Jet) : Prop where
  test : p.test j = 0
  left : p.left j = 0
  right : p.right j = 0
  upper : Top p.z j.b

theorem diff (x y : M) : p.test (Jet.diff x y) = p.value x - p.value y := by
  simp only [test,value,Jet.diff,map_sub]
  abel

theorem shift (x y : M) (ha : x.a = y.a) (h : p.Kills (Jet.diff x y)) :
    readMap p.value x = readMap p.value y := by
  apply (readMap_eq _ _ _).mpr
  intro l r
  apply sub_eq_zero.mp
  rw [← diff, Jet.right _ _ _ (by simp [ha]), Jet.left _ _ _ ha]
  have hl : p.left (Jet.diff x y) l.a = 0 := by rw [h.left]; rfl
  have hr : p.right (Jet.diff x y) r.a = 0 := by rw [h.right]; rfl
  rw [left_eq] at hl
  rw [right_eq] at hr
  simp only [test,t31_add_left,map_add,h.upper.ll,h.upper.rr,h.upper.lr,add_zero]
  have ht := h.test
  unfold test at ht
  have e := congrArg₂ (·+·) (congrArg₂ (·+·) ht hl) hr
  rw [zero_add,zero_add] at e
  exact Eq.trans (by abel) e

theorem unshift (x y : M) (h : readMap p.value x = readMap p.value y) :
    p.test (Jet.diff x y) = 0 := by
  rw [diff,sub_eq_zero]
  simpa using (readMap_eq _ _ _).mp h 1 1

theorem square (x : M) (h : p.Kills (Jet.sq x)) : readMap p.value x ^ 2 = 1 := by
  rw [← map_pow,← map_one (readMap p.value)]
  exact p.shift _ _ (by rw [M.square]; rfl) h

theorem commute (x y : M) (h : p.Kills (Jet.br x y)) :
    Commute (readMap p.value x) (readMap p.value y) := by
  change _ * _ = _ * _
  rw [← map_mul,← map_mul]
  exact p.shift _ _ (by simp [add_comm]) h

end Reading

end UnitDistance.MixedTower.Groups
