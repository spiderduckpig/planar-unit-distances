module

public import UnitDistance.MixedTower.Selective.Depth.Stage
public import UnitDistance.MixedTower.Selective.Paired
public import UnitDistance.MixedTower.Selective.Coordinates
public import UnitDistance.MixedTower.Selective.Intersection
public import UnitDistance.MixedTower.Interface.RestrictionImage

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberField UnitDistance.NumberFieldAnalysis GroupAugmentation Octic Groups
open Interface Depth IntermediateField
open scoped Interface.Stage Pointwise commutatorElement Classical

attribute [local instance] Base.stage_finite Base.stage_galois
variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Stage R) (a : Base.Γ B)

/-!
# The subgroup in a finite Galois stage

The generic field is fixed by a subgroup of the fourth dimension group.
In particular every marked stabilizer still has its prescribed image in
the fourth graded quotient after conjugation by an arbitrary element.
-/

abbrev proj : Cut R.A s.L →* Gal(s.K/B) :=
  (stageEquiv s).toMonoidHom.comp s.p.toMonoidHom

abbrev finiteSub : Subgroup Gal(s.K/B) := (sub s.C a).map (proj s)

abbrev fourth : Subgroup Gal(s.K/B) := dimensionSubgroup (ZMod 2) Gal(s.K/B) 4

abbrev selectedField := IntermediateField.fixedField (finiteSub s a)

abbrev observer : Gal(s.K/B) →* Test.Q R.A s.L :=
  s.coord.comp (stageEquiv s).symm.toMonoidHom

theorem observer_stage (g : Base.Γ B) :
    observer s (stageEquiv s (s.m g)) = s.test g := by
  change s.coord ((stageEquiv s).symm (stageEquiv s _)) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem observer_proj (x : Cut R.A s.L) :
    observer s (proj s x) = (detector s.C.h s.C.hn).projection x := by
  change s.coord ((stageEquiv s).symm (stageEquiv s (s.p x))) = _
  rw [MulEquiv.symm_apply_apply]
  exact Groups.Layer.read_ofCut _ _ _ _ _ _ _ x

theorem observer_local (j : Index) (x : LocalGroup R.A j) :
    observer s (stageEquiv s (s.localImage j x)) = Test.map R.A s.L j x := by
  change s.coord ((stageEquiv s).symm (stageEquiv s _)) = _
  rw [MulEquiv.symm_apply_apply]
  exact Groups.Layer.read_local _ _ _ _ _ _ _ j x

theorem finiteSub_fourth : finiteSub s a ≤ fourth s := by
  rintro _ ⟨x,hx,rfl⟩
  have hp : s.p x ∈ dimensionSubgroup (ZMod 2) s.H 4 :=
    map_N_dimension s.C.h s.C.hn (shift s.C a) s.p ⟨x,hx,rfl⟩
  exact map_dimensionSubgroup_le (ZMod 2) _ (stageEquiv s).toMonoidHom _ ⟨_,hp,rfl⟩

theorem observer_conjugate (c τ : Gal(s.K/B)) (hτ : τ ∈ finiteSub s a) :
    observer s (c * τ * c⁻¹) ∈ (sub s.C a).map (detector s.C.h s.C.hn).projection ⊔
      dimensionSubgroup (ZMod 2) (Test.Q R.A s.L) 5 := by
  have hm : ⁅c,τ⁆ ∈ dimensionSubgroup (ZMod 2) Gal(s.K/B) 5 :=
    commutator_mem (ZMod 2) _ (m := 1) (n := 4) (by simp) (finiteSub_fourth s a hτ)
  rw [show c * τ * c⁻¹ = ⁅c,τ⁆ * τ by rw [commutatorElement_def,inv_mul_cancel_right],map_mul]
  refine Subgroup.mul_mem _ (le_sup_right (α := Subgroup _) ?_) (le_sup_left (α := Subgroup _) ?_)
  · exact map_dimensionSubgroup_le (ZMod 2) _ (observer s) _ ⟨_,hm,rfl⟩
  · obtain ⟨x,hx,rfl⟩ := hτ
    exact ⟨x,hx,(observer_proj s x).symm⟩

theorem dyadic_conjugate (c τ : Gal(s.K/B)) (hτ : τ ∈ finiteSub s a)
    (i : Fin 4) (x : LocalGroup R.A (dy i))
    (he : stageEquiv s (s.localImage (dy i) x) = c * τ * c⁻¹) :
    x = 1 ∨ quaternion i = true ∧ x = (R.A.data i).a₁ ^ 2 := by
  have h := observer_conjugate s a c τ hτ
  rw [← he,observer_local] at h
  have hp := test_intersection s.C.h s.C.hn (shift s.C a) i x h
  let z : LocalGroup R.A (dy i) := (R.A.data i).a₁ ^ 2
  have hz : z ^ 2 = 1 := by
    change ((R.A.data i).a₁ ^ 2) ^ 2 = 1
    rw [← pow_mul]
    exact (R.A.data i).a₁_pow
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hp
  have hn' : z ^ n = x := hn
  rw [← hn',← zpow_mod_orderOf]
  by_cases hq : quaternion i = true
  · have hd : orderOf z ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hz
    have hl : (0:ℤ) ≤ n % orderOf z := Int.emod_nonneg _ (by have := Nat.pos_of_dvd_of_pos hd (by decide); omega)
    have hu := Int.emod_lt_of_pos n (show (0:ℤ) < orderOf z from by have := Nat.pos_of_dvd_of_pos hd (by decide); omega)
    have := Nat.le_of_dvd (by decide) hd
    rcases (show n % (orderOf z : ℤ) = 0 ∨ n % (orderOf z : ℤ) = 1 by omega) with h0|h1
    · left; rw [h0,zpow_zero]
    · right; exact ⟨hq,by rw [h1,zpow_one]⟩
  · left
    have h1 : z = 1 := (R.A.data i).a₁_sq_of_A (Bool.eq_false_iff.mpr hq)
    rw [h1,one_zpow]

end UnitDistance.MixedTower.Selective
