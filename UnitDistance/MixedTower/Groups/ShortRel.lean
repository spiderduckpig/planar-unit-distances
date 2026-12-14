module

public import UnitDistance.MixedTower.Groups.Relations

@[expose] public section
set_option autoImplicit false

/-!
# Removing redundant cubic relations

Four commutations in degree three are consequences of conjugating the
quadratic relations and the higher equations.
-/

namespace UnitDistance.MixedTower.Groups
open scoped commutatorElement

variable {G : Type} [Group G] {q : Bool} {a b c f : G}

structure ShortRel (q : Bool) (a b c f : G) : Prop where
  f_pow : f ^ 8 = 1
  a_pow : a ^ 4 = 1
  b_sq : b ^ 2 = 1
  c_sq : c ^ 2 = 1
  a₁_pow : ⁅f,a⁆ ^ 4 = 1
  a₂_sq : ⁅f,⁅f,a⁆⁆ ^ 2 = 1
  a₃_sq : ⁅f,⁅f,⁅f,a⁆⁆⁆ ^ 2 = 1
  b₁_sq : ⁅f,b⁆ ^ 2 = 1
  z_sq : ⁅a,⁅f,a⁆⁆ ^ 2 = 1
  a₄_eq : ⁅f,⁅f,⁅f,⁅f,a⁆⁆⁆⁆ = 1
  b₂_eq : ⁅f,⁅f,b⁆⁆ = 1
  fc : ⁅f,c⁆ = 1
  fz : ⁅f,⁅a,⁅f,a⁆⁆⁆ = 1
  a₁_sq_of_A : q = false → ⁅f,a⁆ ^ 2 = 1
  z_eq_of_A : q = false → ⁅a,⁅f,a⁆⁆ = 1
  ab : Commute a b
  ac : Commute a c
  ay : Commute a ⁅f,b⁆
  au : Commute a ⁅f,⁅f,a⁆⁆
  av : Commute a ⁅f,⁅f,⁅f,a⁆⁆⁆
  az : Commute a ⁅a,⁅f,a⁆⁆
  xy : Commute ⁅f,a⁆ ⁅f,b⁆
  xu : Commute ⁅f,a⁆ ⁅f,⁅f,a⁆⁆
  xv : Commute ⁅f,a⁆ ⁅f,⁅f,⁅f,a⁆⁆⁆
  xz : Commute ⁅f,a⁆ ⁅a,⁅f,a⁆⁆
  bc : Commute b c
  bu : Commute b ⁅f,⁅f,a⁆⁆
  bv : Commute b ⁅f,⁅f,⁅f,a⁆⁆⁆
  bz : Commute b ⁅a,⁅f,a⁆⁆
  cu : Commute c ⁅f,⁅f,a⁆⁆
  cv : Commute c ⁅f,⁅f,⁅f,a⁆⁆⁆
  cz : Commute c ⁅a,⁅f,a⁆⁆
  yu : Commute ⁅f,b⁆ ⁅f,⁅f,a⁆⁆
  yv : Commute ⁅f,b⁆ ⁅f,⁅f,⁅f,a⁆⁆⁆
  yz : Commute ⁅f,b⁆ ⁅a,⁅f,a⁆⁆
  uv : Commute ⁅f,⁅f,a⁆⁆ ⁅f,⁅f,⁅f,a⁆⁆⁆
  uz : Commute ⁅f,⁅f,a⁆⁆ ⁅a,⁅f,a⁆⁆
  vz : Commute ⁅f,⁅f,⁅f,a⁆⁆⁆ ⁅a,⁅f,a⁆⁆

theorem ShortRel.complete (h : ShortRel q a b c f) : DRel q a b c f := by
  have cf := (commutatorElement_eq_one_iff_commute.mp h.fc).symm
  have cx : Commute c ⁅f,a⁆ :=
    ((cf.mul_right h.ac.symm).mul_right cf.inv_right).mul_right h.ac.symm.inv_right
  have cy : Commute c ⁅f,b⁆ :=
    ((cf.mul_right h.bc.symm).mul_right cf.inv_right).mul_right h.bc.symm.inv_right
  have yb : Commute ⁅f,b⁆ b := by
    have e : (⁅f,b⁆ * b)^2 = 1 := by
      rw [commutatorElement_def,inv_mul_cancel_right]
      change (MulAut.conj f b)^2 = 1
      rw [← map_pow,h.b_sq,map_one]
    have inv {g : G} (hg : g^2 = 1) : g⁻¹ = g := by
      rw [pow_two] at hg
      exact (inv_eq_of_mul_eq_one_right hg)
    have ee := inv e
    rw [mul_inv_rev,inv h.b_sq,inv h.b₁_sq] at ee
    exact ee.symm
  have xb : Commute ⁅f,a⁆ b := by
    have hh : Commute (⁅f,a⁆ * a) (⁅f,b⁆ * b) := by
      rw [commutatorElement_def,commutatorElement_def,inv_mul_cancel_right,inv_mul_cancel_right]
      exact h.ab.map (MulAut.conj f)
    have hi := hh.mul_left (h.ay.mul_right h.ab).inv_left
    rw [mul_inv_cancel_right] at hi
    have hj := h.xy.inv_right.mul_right hi
    rwa [inv_mul_cancel_left] at hj
  refine ⟨h.f_pow,h.a_pow,h.b_sq,h.c_sq,h.a₁_pow,h.a₂_sq,h.a₃_sq,h.b₁_sq,
    h.z_sq,h.a₄_eq,h.b₂_eq,h.fc,h.fz,h.a₁_sq_of_A,h.z_eq_of_A,?_⟩
  intro s hs t ht
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.ab.symm
  · exact xb.symm
  · exact Commute.refl _
  · exact h.bc
  · exact yb.symm
  · exact h.bu
  · exact h.bv
  · exact h.bz
  · exact h.ac.symm
  · exact cx
  · exact h.bc.symm
  · exact Commute.refl _
  · exact cy
  · exact h.cu
  · exact h.cv
  · exact h.cz
  · exact h.ay.symm
  · exact h.xy.symm
  · exact yb
  · exact cy.symm
  · exact Commute.refl _
  · exact h.yu
  · exact h.yv
  · exact h.yz
  · exact h.au.symm
  · exact h.xu.symm
  · exact h.bu.symm
  · exact h.cu.symm
  · exact h.yu.symm
  · exact Commute.refl _
  · exact h.uv
  · exact h.uz
  · exact h.av.symm
  · exact h.xv.symm
  · exact h.bv.symm
  · exact h.cv.symm
  · exact h.yv.symm
  · exact h.uv.symm
  · exact Commute.refl _
  · exact h.vz
  · exact h.az.symm
  · exact h.xz.symm
  · exact h.bz.symm
  · exact h.cz.symm
  · exact h.yz.symm
  · exact h.uz.symm
  · exact h.vz.symm
  · exact Commute.refl _

end UnitDistance.MixedTower.Groups
