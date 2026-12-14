module

public import UnitDistance.MixedTower.Groups.Directions
public import Mathlib.Algebra.CharP.Two

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-!
# The finite Magnus group through degree four

All coefficients are literal functions on words. A polynomial probe on a
quotient may mix different degrees of the expansion.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic Octic.Short


abbrev U := Letters → V
abbrev W := Letters → U
abbrev Z := Letters → W

def t11 (x y : V) : U := fun i j => x i * y j
def t12 (x : V) (y : U) : W := fun i j k => x i * y j k
def t21 (x : U) (y : V) : W := fun i j k => x i j * y k
def t13 (x : V) (y : W) : Z := fun i j k l => x i * y j k l
def t22 (x y : U) : Z := fun i j k l => x i j * y k l
def t31 (x : W) (y : V) : Z := fun i j k l => x i j k * y l

@[ext] structure M where
  a : V
  b : U
  c : W
  d : Z

namespace M

def mul (x y : M) : M :=
  ⟨x.a+y.a,
   x.b+y.b+t11 x.a y.a,
   x.c+y.c+t12 x.a y.b+t21 x.b y.a,
   x.d+y.d+t13 x.a y.c+t22 x.b y.b+t31 x.c y.a⟩

instance : Monoid M where
  one := ⟨0,0,0,0⟩
  mul := mul
  one_mul x := by
    change mul ⟨0,0,0,0⟩ x = _
    ext <;> simp [mul,t11,t12,t21,t13,t22,t31]
  mul_one x := by
    change mul x ⟨0,0,0,0⟩ = _
    ext <;> simp [mul,t11,t12,t21,t13,t22,t31]
  mul_assoc x y z := by
    change mul (mul x y) z = mul x (mul y z)
    ext <;> simp [mul,t11,t12,t21,t13,t22,t31] <;> ring

@[simp] theorem one_a : (1 : M).a = 0 := rfl
@[simp] theorem one_b : (1 : M).b = 0 := rfl
@[simp] theorem one_c : (1 : M).c = 0 := rfl
@[simp] theorem one_d : (1 : M).d = 0 := rfl
@[simp] theorem mul_a (x y : M) : (x*y).a = x.a+y.a := rfl
@[simp] theorem mul_b (x y : M) : (x*y).b = x.b+y.b+t11 x.a y.a := rfl
@[simp] theorem mul_c (x y : M) : (x*y).c = x.c+y.c+t12 x.a y.b+t21 x.b y.a := rfl
@[simp] theorem mul_d (x y : M) :
    (x*y).d = x.d+y.d+t13 x.a y.c+t22 x.b y.b+t31 x.c y.a := rfl

open scoped CharTwo in
theorem square (x : M) :
    x^2 = ⟨0,t11 x.a x.a,t12 x.a x.b+t21 x.b x.a,
      t13 x.a x.c+t22 x.b x.b+t31 x.c x.a⟩ := by
  ext <;> simp [pow_two]

theorem fourth (x : M) :
    x^4 = ⟨0,0,0,t22 (t11 x.a x.a) (t11 x.a x.a)⟩ := by
  rw [show 4 = 2*2 by rfl,pow_mul,square,square]
  ext <;> simp [t11,t12,t21,t13,t31]

theorem eighth (x : M) : x^8 = 1 := by
  rw [show 8 = 4*2 by rfl,pow_mul,fourth,square]
  ext <;> simp [t11,t12,t21,t13,t22,t31]

def inverse (x : M) := x^7

instance : Group M where
  toMonoid := inferInstance
  inv := inverse
  inv_mul_cancel x := by
    change inverse x * x = 1
    rw [inverse]
    rw [← pow_succ]
    exact eighth x

def equiv : M ≃ V × U × W × Z where
  toFun x := (x.a,x.b,x.c,x.d)
  invFun y := ⟨y.1,y.2.1,y.2.2.1,y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite M := Finite.of_equiv _ equiv.symm

theorem isTwo : IsPGroup 2 M := fun x => ⟨3,eighth x⟩

def gen (i : Letters) : M := ⟨Pi.single i 1,0,0,0⟩

def first : M →* Elementary.D 11 where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' x y := rfl

theorem deg1 : Difference.Deg 1 (fun x : M => x.a) := by
  intro a x
  simp

theorem deg2 : Difference.Deg 2 (fun x : M => x.b) := by
  intro a b x
  ext i j
  simp [t11]
  ring

theorem deg3 : Difference.Deg 3 (fun x : M => x.c) := by
  intro a b c x
  ext i j k
  simp [t11,t12,t21]
  ring

theorem deg4 : Difference.Deg 4 (fun x : M => x.d) := by
  intro a b c d x
  ext i j k l
  simp [t11,t12,t21,t13,t22,t31]
  ring

end M

end UnitDistance.MixedTower.Groups
