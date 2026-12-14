module

public import UnitDistance.MixedTower.Groups.Initial

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The cubic overlaps

After killing the left shifts and the second shifts of the quadratics,
the residual right shifts behave like brackets of three letters. Squares
give repeated-letter dependencies and the remaining one is Jacobi.
The identities hold with arbitrary second-degree generator coefficients.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Reading
open Octic.Short

variable (p : Reading)

/-- Reading a triple product with the first variation of each generator. -/
def triple (x y z : M) : K :=
  p.v (t12 x.a (t11 y.a z.a)) +
  p.z (t22 x.b (t11 y.a z.a) + t13 x.a (t21 y.b z.a) + t13 x.a (t12 y.a z.b))

def balance (j : Jet) (x : M) : K :=
  p.left j x.a + p.right j x.a + p.z (t22 x.b j.b) + p.z (t22 j.b x.b)

theorem balance_sq (x y : M) :
    p.balance (Jet.sq x) y = p.triple y x x + p.triple x x y := by
  simp only [balance,triple,left_eq,right_eq,Jet.sq_b,Jet.sq_c,t13_add_right,t31_add_left,
    t111,t112,t121,t211,map_add]
  abel

theorem balance_br (x y z : M) :
    p.balance (Jet.br x y) z =
      p.triple z x y + p.triple z y x + p.triple x y z + p.triple y x z := by
  simp only [balance,triple,left_eq,right_eq,Jet.br_b,Jet.br_c,br11,t12_add_right,t21_add_left,
    t13_add_right,t31_add_left,t22_add_left,t22_add_right,t111,t112,t121,t211,map_add]
  abel

structure LeftOK (j : Jet) : Prop where
  left : p.left j = 0
  upper : Top p.z j.b

variable {p}

theorem LeftOK.balance_eq {j : Jet} (h : p.LeftOK j) (x : M) :
    p.right j x.a = p.balance j x := by
  rw [balance,h.left,LinearMap.zero_apply,h.upper.ll,h.upper.rr,zero_add,add_zero,add_zero]

theorem self_shift (x : M) (h : p.LeftOK (Jet.sq x)) : p.right (Jet.sq x) x.a = 0 := by
  rw [h.balance_eq,balance_sq,twin]

theorem mix_shift (x y : M) (h : p.LeftOK (Jet.sq x)) (k : p.LeftOK (Jet.br x y)) :
    p.right (Jet.sq x) y.a = p.right (Jet.br x y) x.a := by
  rw [h.balance_eq,k.balance_eq,balance_sq,balance_br]
  conv_lhs => rw [← add_zero (_ + _),← twin (p.triple x y x)]
  abel

theorem mix_flip (x y : M) (h : p.LeftOK (Jet.sq y)) (k : p.LeftOK (Jet.br x y)) :
    p.right (Jet.sq y) x.a = p.right (Jet.br x y) y.a := by
  rw [h.balance_eq,k.balance_eq,balance_sq,balance_br]
  conv_lhs => rw [← add_zero (_ + _),← twin (p.triple y x y)]
  abel

theorem jacobi (x y z : M) (h : p.LeftOK (Jet.br x y))
    (k : p.LeftOK (Jet.br x z)) (l : p.LeftOK (Jet.br y z)) :
    p.right (Jet.br x y) z.a = p.right (Jet.br x z) y.a + p.right (Jet.br y z) x.a := by
  rw [h.balance_eq,k.balance_eq,l.balance_eq,balance_br,balance_br,balance_br]
  have e := twin (p.triple x z y + p.triple y z x)
  conv_lhs => rw [← add_zero (_ + _),← e]
  abel

end UnitDistance.MixedTower.Groups.Reading
