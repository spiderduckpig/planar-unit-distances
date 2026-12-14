module

public import UnitDistance.MixedTower.Groups.Echelon
public import UnitDistance.MixedTower.Groups.Tensor

@[expose] public section
set_option autoImplicit false

/-!
# Packed tensors, low-order index first
-/

namespace UnitDistance.MixedTower.Groups.Binary
open Octic.Short

def vec (x : ℕ) : V := fun i => bit x i.val
def mat (x : ℕ) : U := fun i j => bit x (i.val + 11*j.val)
def cube (x : ℕ) : W := fun i j k => bit x (i.val + 11*j.val + 121*k.val)
def quart (x : ℕ) : Z := fun i j k l => bit x (i.val + 11*j.val + 121*k.val + 1331*l.val)

noncomputable def line : Space V where
  width := 11
  decode := vec
  xor _ _ := by funext i; exact bit_xor _ _ _
  place i hi := LinearMap.proj ⟨i,hi⟩
  read _ _ _ := rfl

noncomputable def plane : Space U where
  width := 121
  decode := mat
  xor _ _ := by funext i j; exact bit_xor _ _ _
  place i hi := {
    toFun x := x ⟨i%11,by omega⟩ ⟨i/11,by omega⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  read i hi x := by
    change bit x (i%11 + 11*(i/11)) = _
    rw [Nat.mod_add_div]

noncomputable def space : Space W where
  width := 1331
  decode := cube
  xor _ _ := by funext i j k; exact bit_xor _ _ _
  place i hi := {
    toFun x := x ⟨i%11,by omega⟩ ⟨i/11%11,by omega⟩ ⟨i/121,by omega⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  read i hi x := by
    change bit x (i%11 + 11*(i/11%11) + 121*(i/121)) = _
    congr 1
    omega

theorem mat_xor (x y : ℕ) : mat (x ^^^ y) = mat x + mat y := plane.xor x y
theorem cube_xor (x y : ℕ) : cube (x ^^^ y) = cube x + cube y := space.xor x y
theorem quart_xor (x y : ℕ) : quart (x ^^^ y) = quart x + quart y := by
  funext i j k l; exact bit_xor _ _ _

def ten (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, y =>
      (if y.testBit 0 then x % 2^m else 0) ^^^ (ten m n x (y >>> 1) <<< m)

theorem bit_ten (m n x y i j : ℕ) (hi : i < m) (hj : j < n) :
    bit (ten m n x y) (i + m*j) = bit x i * bit y j := by
  induction n generalizing j y with
  | zero => omega
  | succ n ih =>
    rw [ten,bit_xor]
    cases j with
    | zero =>
      simp [bit,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,hi,not_le.mpr hi]
      split <;> simp_all
    | succ j =>
      have h : i+m*(j+1) ≥ m := by rw [Nat.mul_succ]; omega
      have z : bit (if y.testBit 0 then x % 2^m else 0) (i+m*(j+1)) = 0 := by
        split
        · simp [bit,Nat.testBit_mod_two_pow,not_lt.mpr h]
        · exact bit_zero _
      rw [z,zero_add]
      have e : ∀ u, bit (u <<< m) (i+m*(j+1)) = bit u (i+m*j) := by
        intro u
        have e' : i+m*(j+1)-m = i+m*j := by rw [Nat.mul_succ]; omega
        simp [bit,Nat.testBit_shiftLeft,h,e']
      rw [e,ih _ _ (by omega),bit_shift,add_comm 1]

theorem ten11 (x y : ℕ) : mat (ten 11 11 x y) = t11 (vec x) (vec y) := by
  funext i j
  change bit _ (i.val+11*j.val) = _
  rw [show i.val+11*j.val = (i.val) + 11*(j.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

theorem ten12 (x y : ℕ) : cube (ten 11 121 x y) = t12 (vec x) (mat y) := by
  funext i j k
  change bit _ (i.val+11*j.val+121*k.val) = _
  rw [show i.val+11*j.val+121*k.val = (i.val) + 11*(j.val+11*k.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

theorem ten13 (x y : ℕ) : quart (ten 11 1331 x y) = t13 (vec x) (cube y) := by
  funext i j k l
  change bit _ (i.val+11*j.val+121*k.val+1331*l.val) = _
  rw [show i.val+11*j.val+121*k.val+1331*l.val = (i.val) + 11*(j.val+11*k.val+121*l.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

theorem ten21 (x y : ℕ) : cube (ten 121 11 x y) = t21 (mat x) (vec y) := by
  funext i j k
  change bit _ (i.val+11*j.val+121*k.val) = _
  rw [show i.val+11*j.val+121*k.val = (i.val+11*j.val) + 121*(k.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

theorem ten22 (x y : ℕ) : quart (ten 121 121 x y) = t22 (mat x) (mat y) := by
  funext i j k l
  change bit _ (i.val+11*j.val+121*k.val+1331*l.val) = _
  rw [show i.val+11*j.val+121*k.val+1331*l.val = (i.val+11*j.val) + 121*(k.val+11*l.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

theorem ten31 (x y : ℕ) : quart (ten 1331 11 x y) = t31 (cube x) (vec y) := by
  funext i j k l
  change bit _ (i.val+11*j.val+121*k.val+1331*l.val) = _
  rw [show i.val+11*j.val+121*k.val+1331*l.val = (i.val+11*j.val+121*k.val) + 1331*(l.val) by ring]
  exact bit_ten _ _ _ _ _ _ (by omega) (by omega)

def r11 (x y : ℕ) := ten 11 11 x y ^^^ ten 11 11 y x
def r12 (x y : ℕ) := ten 11 121 x y ^^^ ten 121 11 y x
def r13 (x y : ℕ) := ten 11 1331 x y ^^^ ten 1331 11 y x
def r22 (x y : ℕ) := ten 121 121 x y ^^^ ten 121 121 y x

theorem read11 (x y : ℕ) : mat (r11 x y) = br11 (vec x) (vec y) := by
  rw [r11,mat_xor,ten11,ten11,br11]
theorem read12 (x y : ℕ) : cube (r12 x y) = br12 (vec x) (mat y) := by
  rw [r12,cube_xor,ten12,ten21,br12]
theorem read13 (x y : ℕ) : quart (r13 x y) = br13 (vec x) (cube y) := by
  rw [r13,quart_xor,ten13,ten31,br13]
theorem read22 (x y : ℕ) : quart (r22 x y) = br22 (mat x) (mat y) := by
  rw [r22,quart_xor,ten22,ten22,br22]

end UnitDistance.MixedTower.Groups.Binary
