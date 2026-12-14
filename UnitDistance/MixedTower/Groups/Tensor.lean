module

public import UnitDistance.MixedTower.Groups.Magnus

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Tensor arithmetic for the first four layers
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic Octic.Short

def t11_left (y : V) : V →ₗ[K] U where
  toFun x := t11 x y
  map_add' _ _ := by ext; simp [t11,add_mul]
  map_smul' _ _ := by ext; simp [t11,mul_left_comm,mul_comm]

@[simp] theorem t11_left_apply (x : V) (y : V) :
    t11_left y x = t11 x y := rfl

@[simp] theorem t11_zero_left (y : V) : t11 0 y = 0 :=
  map_zero (t11_left _)

theorem t11_add_left (x : V) (y : V) (z : V) :
    t11 (x+z) y = t11 x y + t11 z y :=
  map_add (t11_left _) _ _

def t11_right (x : V) : V →ₗ[K] U where
  toFun y := t11 x y
  map_add' _ _ := by ext; simp [t11,mul_add]
  map_smul' _ _ := by ext; simp [t11,mul_left_comm,mul_comm]

@[simp] theorem t11_right_apply (x : V) (y : V) :
    t11_right x y = t11 x y := rfl

@[simp] theorem t11_zero_right (x : V) : t11 x 0 = 0 :=
  map_zero (t11_right _)

theorem t11_add_right (x : V) (y : V) (z : V) :
    t11 x (y+z) = t11 x y + t11 x z :=
  map_add (t11_right _) _ _

def t12_left (y : U) : V →ₗ[K] W where
  toFun x := t12 x y
  map_add' _ _ := by ext; simp [t12,add_mul]
  map_smul' _ _ := by ext; simp [t12,mul_left_comm,mul_comm]

@[simp] theorem t12_left_apply (x : V) (y : U) :
    t12_left y x = t12 x y := rfl

@[simp] theorem t12_zero_left (y : U) : t12 0 y = 0 :=
  map_zero (t12_left _)

theorem t12_add_left (x : V) (y : U) (z : V) :
    t12 (x+z) y = t12 x y + t12 z y :=
  map_add (t12_left _) _ _

def t12_right (x : V) : U →ₗ[K] W where
  toFun y := t12 x y
  map_add' _ _ := by ext; simp [t12,mul_add]
  map_smul' _ _ := by ext; simp [t12,mul_left_comm,mul_comm]

@[simp] theorem t12_right_apply (x : V) (y : U) :
    t12_right x y = t12 x y := rfl

@[simp] theorem t12_zero_right (x : V) : t12 x 0 = 0 :=
  map_zero (t12_right _)

theorem t12_add_right (x : V) (y : U) (z : U) :
    t12 x (y+z) = t12 x y + t12 x z :=
  map_add (t12_right _) _ _

def t13_left (y : W) : V →ₗ[K] Z where
  toFun x := t13 x y
  map_add' _ _ := by ext; simp [t13,add_mul]
  map_smul' _ _ := by ext; simp [t13,mul_left_comm,mul_comm]

@[simp] theorem t13_left_apply (x : V) (y : W) :
    t13_left y x = t13 x y := rfl

@[simp] theorem t13_zero_left (y : W) : t13 0 y = 0 :=
  map_zero (t13_left _)

theorem t13_add_left (x : V) (y : W) (z : V) :
    t13 (x+z) y = t13 x y + t13 z y :=
  map_add (t13_left _) _ _

def t13_right (x : V) : W →ₗ[K] Z where
  toFun y := t13 x y
  map_add' _ _ := by ext; simp [t13,mul_add]
  map_smul' _ _ := by ext; simp [t13,mul_left_comm,mul_comm]

@[simp] theorem t13_right_apply (x : V) (y : W) :
    t13_right x y = t13 x y := rfl

@[simp] theorem t13_zero_right (x : V) : t13 x 0 = 0 :=
  map_zero (t13_right _)

theorem t13_add_right (x : V) (y : W) (z : W) :
    t13 x (y+z) = t13 x y + t13 x z :=
  map_add (t13_right _) _ _

def t21_left (y : V) : U →ₗ[K] W where
  toFun x := t21 x y
  map_add' _ _ := by ext; simp [t21,add_mul]
  map_smul' _ _ := by ext; simp [t21,mul_left_comm,mul_comm]

@[simp] theorem t21_left_apply (x : U) (y : V) :
    t21_left y x = t21 x y := rfl

@[simp] theorem t21_zero_left (y : V) : t21 0 y = 0 :=
  map_zero (t21_left _)

theorem t21_add_left (x : U) (y : V) (z : U) :
    t21 (x+z) y = t21 x y + t21 z y :=
  map_add (t21_left _) _ _

def t21_right (x : U) : V →ₗ[K] W where
  toFun y := t21 x y
  map_add' _ _ := by ext; simp [t21,mul_add]
  map_smul' _ _ := by ext; simp [t21,mul_left_comm,mul_comm]

@[simp] theorem t21_right_apply (x : U) (y : V) :
    t21_right x y = t21 x y := rfl

@[simp] theorem t21_zero_right (x : U) : t21 x 0 = 0 :=
  map_zero (t21_right _)

theorem t21_add_right (x : U) (y : V) (z : V) :
    t21 x (y+z) = t21 x y + t21 x z :=
  map_add (t21_right _) _ _

def t22_left (y : U) : U →ₗ[K] Z where
  toFun x := t22 x y
  map_add' _ _ := by ext; simp [t22,add_mul]
  map_smul' _ _ := by ext; simp [t22,mul_left_comm,mul_comm]

@[simp] theorem t22_left_apply (x : U) (y : U) :
    t22_left y x = t22 x y := rfl

@[simp] theorem t22_zero_left (y : U) : t22 0 y = 0 :=
  map_zero (t22_left _)

theorem t22_add_left (x : U) (y : U) (z : U) :
    t22 (x+z) y = t22 x y + t22 z y :=
  map_add (t22_left _) _ _

def t22_right (x : U) : U →ₗ[K] Z where
  toFun y := t22 x y
  map_add' _ _ := by ext; simp [t22,mul_add]
  map_smul' _ _ := by ext; simp [t22,mul_left_comm,mul_comm]

@[simp] theorem t22_right_apply (x : U) (y : U) :
    t22_right x y = t22 x y := rfl

@[simp] theorem t22_zero_right (x : U) : t22 x 0 = 0 :=
  map_zero (t22_right _)

theorem t22_add_right (x : U) (y : U) (z : U) :
    t22 x (y+z) = t22 x y + t22 x z :=
  map_add (t22_right _) _ _

def t31_left (y : V) : W →ₗ[K] Z where
  toFun x := t31 x y
  map_add' _ _ := by ext; simp [t31,add_mul]
  map_smul' _ _ := by ext; simp [t31,mul_left_comm,mul_comm]

@[simp] theorem t31_left_apply (x : W) (y : V) :
    t31_left y x = t31 x y := rfl

@[simp] theorem t31_zero_left (y : V) : t31 0 y = 0 :=
  map_zero (t31_left _)

theorem t31_add_left (x : W) (y : V) (z : W) :
    t31 (x+z) y = t31 x y + t31 z y :=
  map_add (t31_left _) _ _

def t31_right (x : W) : V →ₗ[K] Z where
  toFun y := t31 x y
  map_add' _ _ := by ext; simp [t31,mul_add]
  map_smul' _ _ := by ext; simp [t31,mul_left_comm,mul_comm]

@[simp] theorem t31_right_apply (x : W) (y : V) :
    t31_right x y = t31 x y := rfl

@[simp] theorem t31_zero_right (x : W) : t31 x 0 = 0 :=
  map_zero (t31_right _)

theorem t31_add_right (x : W) (y : V) (z : V) :
    t31 x (y+z) = t31 x y + t31 x z :=
  map_add (t31_right _) _ _

theorem t111 (x y z : V) : t21 (t11 x y) z = t12 x (t11 y z) := by
  ext; simp [t11,t12,t21,mul_assoc]

theorem t112 (x y : V) (z : U) : t22 (t11 x y) z = t13 x (t12 y z) := by
  ext; simp [t11,t12,t13,t22,mul_assoc]

theorem t121 (x : V) (y : U) (z : V) : t31 (t12 x y) z = t13 x (t21 y z) := by
  ext; simp [t12,t13,t21,t31,mul_assoc]

theorem t211 (x : U) (y z : V) : t31 (t21 x y) z = t22 x (t11 y z) := by
  ext; simp [t11,t21,t22,t31,mul_assoc]

def br11 (x y : V) := t11 x y + t11 y x
def br12 (x : V) (y : U) := t12 x y + t21 y x
def br13 (x : V) (y : W) := t13 x y + t31 y x
def br22 (x y : U) := t22 x y + t22 y x

theorem twin {A : Type} [AddCommGroup A] [Module K A] (z : A) : z + z = 0 := by
  have h := add_smul (1 : K) 1 z
  simpa [CharTwo.add_self_eq_zero] using h.symm

theorem subtract {A : Type} [AddCommGroup A] [Module K A] (x y : A) : x - y = x + y :=
  by rw [sub_eq_add_neg,neg_eq_iff_add_eq_zero.mpr (twin y)]

namespace M

open scoped commutatorElement

theorem comm_mul (x y : M) : ⁅x,y⁆ * (y*x) = x*y := by
  rw [commutatorElement_def]
  group

@[simp] theorem comm_a (x y : M) : ⁅x,y⁆.a = 0 := by
  have h := congrArg M.a (comm_mul x y)
  rw [mul_a,mul_a,mul_a,add_comm x.a y.a] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

open scoped CharTwo

private theorem swap_cancel {A : Type} [AddCommGroup A] [Module K A] (x y a b : A) :
    x+y+a+(y+x+b) = a+b := by
  have hz (z : A) : z + z = 0 := by
    have h := add_smul (1 : K) 1 z
    simpa using h.symm
  rw [add_comm y x,add_add_add_comm (x+y),hz,zero_add]

theorem comm_b (x y : M) : ⁅x,y⁆.b = br11 x.a y.a := by
  have h := congrArg M.b (comm_mul x y)
  simp only [mul_b,comm_a,t11_zero_left,add_zero] at h
  rw [eq_sub_of_add_eq h,subtract,br11]
  exact swap_cancel _ _ _ _

theorem comm_c (x y : M) (h : y.a = 0) : ⁅x,y⁆.c = br12 x.a y.b := by
  have e := congrArg M.c (comm_mul x y)
  simp only [mul_c,comm_a,comm_b,br11,h,t11_zero_left,t11_zero_right,
    t12_zero_left,t21_zero_left,t21_zero_right,add_zero] at e
  rw [eq_sub_of_add_eq e,subtract,br12]
  exact swap_cancel _ _ _ _

theorem comm_d (x y : M) (ha : y.a = 0) (hb : y.b = 0) : ⁅x,y⁆.d = br13 x.a y.c := by
  have e := congrArg M.d (comm_mul x y)
  simp only [mul_d,comm_a,comm_b,comm_c x y ha,br11,br12,ha,hb,t11_zero_left,
    t11_zero_right,t12_zero_right,t21_zero_left,t13_zero_left,t22_zero_left,
    t22_zero_right,t31_zero_left,t31_zero_right,add_zero] at e
  rw [eq_sub_of_add_eq e,subtract,br13]
  exact swap_cancel _ _ _ _

end M
end UnitDistance.MixedTower.Groups
