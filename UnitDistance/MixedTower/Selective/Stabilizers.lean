module

public import UnitDistance.MixedTower.Selective.Finite
public import UnitDistance.MixedTower.Selective.Depth.Proportion
public import UnitDistance.MixedTower.Selective.Arithmetic.Stabilizer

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
# Stabilizers in the nonnormal fields

For every prime over two, conjugate the chosen local description to that
prime. At the odd primes the entire local group is elementary of order
at most four, so strictness of the fourth filtration forces triviality.
-/

private theorem local_member (j : Index) {I : Ideal (𝓞 s.K)}
    (hI : (s.decomp (Stage.whereAt R j)).range.map (stageEquiv s).toMonoidHom =
      MulAction.stabilizer Gal(s.K/B) I)
    (c τ : Gal(s.K/B)) (h : τ • (c • I) = c • I) :
    ∃ x : LocalGroup R.A j, stageEquiv s (s.localImage j x) = c⁻¹ * τ * c := by
  have hm : c⁻¹ * τ * c ∈ MulAction.stabilizer Gal(s.K/B) I := by
    rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,h,inv_smul_smul]
  rw [← hI,s.local_range] at hm
  obtain ⟨_,⟨x,rfl⟩,he⟩ := hm
  exact ⟨x,he⟩

theorem two_stabilizer (hd : ∀ i, quaternion i = true → DeepRow (R.r i))
    (i : Fin 4) (Q : PrimeFiber B s.K (D.dyPlace i)) :
    ∃ z : Gal(s.K/B), ∀ τ ∈ finiteSub s a, τ • Q.1.asIdeal = Q.1.asIdeal →
      τ = 1 ∨ quaternion i = true ∧ τ = z ∧ ∀ x : 𝓞 s.K, τ • x - x ∈ Q.1.asIdeal^10 := by
  let z := stageEquiv s (s.localImage (dy i) ((R.A.data i).a₁ ^ 2))
  obtain ⟨P,hp,hz⟩ : ∃ P : PrimeFiber B s.K (D.dyPlace i),
      (s.decomp (D.dyPlace i)).range.map (stageEquiv s).toMonoidHom =
        MulAction.stabilizer Gal(s.K/B) P.1.asIdeal ∧
      (quaternion i = true → ∀ x : 𝓞 s.K, z • x - x ∈ P.1.asIdeal ^ 10) := by
    by_cases h : quaternion i = true
    · obtain ⟨P,hp,hz⟩ := Depth.dyadic s i h (hd i h)
      exact ⟨P,hp,fun _ => hz⟩
    · obtain ⟨P,hp⟩ := Depth.stabilizer s (D.dyPlace i)
      exact ⟨P,hp,fun he => False.elim (h he)⟩
  obtain ⟨c,hc⟩ := Depth.exists_smul P Q
  refine ⟨c*z*c⁻¹,?_⟩
  intro τ hτ ht
  rw [hc] at ht
  obtain ⟨x,hx⟩ := local_member s (dy i) hp c τ ht
  rcases dyadic_conjugate s a c⁻¹ τ hτ i x (by rw [inv_inv]; exact hx) with h1|⟨hq,hx'⟩
  · left
    rw [h1,map_one,map_one] at hx
    exact (show τ = c*1*c⁻¹ by rw [hx]; group).trans (by group)
  · have he : τ = c*z*c⁻¹ := by
      rw [hx'] at hx
      change z = _ at hx
      rw [hx]
      group
    refine .inr ⟨hq,he,?_⟩
    rw [he,hc]
    exact Depth.conjugate_mem _ _ _ _ (hz hq)

theorem odd_stabilizer (v : Base.Place B) (hv : v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 ∨
    v.asIdeal.absNorm = 49) (Q : PrimeFiber B s.K v) :
    ∀ τ ∈ finiteSub s a, τ • Q.1.asIdeal = Q.1.asIdeal → τ = 1 := by
  obtain ⟨j,hj,he⟩ : ∃ j : Index, Nat.card (LocalGroup R.A j) ≤ 4 ∧ Stage.whereAt R j = v := by
    by_cases h : v.asIdeal.absNorm = 49
    · obtain ⟨i,rfl⟩ := R.u.exhaust v h
      exact ⟨seven i,by change Nat.card (Elementary.D 1) ≤ 4; rw [Elementary.card]; decide,rfl⟩
    · obtain ⟨i,rfl⟩ := D.tmPlace_exhaust v (by omega)
      exact ⟨tame i,by change Nat.card (Elementary.D 2) ≤ 4; rw [Elementary.card]; decide,rfl⟩
  subst v
  obtain ⟨P,hp⟩ := Depth.stabilizer s (Stage.whereAt R j)
  obtain ⟨c,hc⟩ := Depth.exists_smul P Q
  intro τ hτ ht
  rw [hc] at ht
  obtain ⟨x,hx⟩ := local_member s j hp c τ ht
  have hz : stageEquiv s (s.localImage j x) ∈ fourth s := by
    rw [hx]
    simpa only [inv_inv] using
      Subgroup.Normal.conj_mem (inferInstance : (fourth s).Normal) τ (finiteSub_fourth s a hτ) c⁻¹
  have hn : Test.map R.A s.L j x ∈ dimensionSubgroup (ZMod 2) (Test.Q R.A s.L) 4 := by
    rw [← observer_local s]
    exact map_dimensionSubgroup_le _ _ (observer s) _ ⟨_,hz,rfl⟩
  obtain ⟨d⟩ := Groups.detected s.C.h s.C.hn j
  have hx' := d.reflect 4 (by decide) x hn
  rw [dimensionSubgroup_eq_bot_of_card_le _ 2 (localIsTwo R.A j) 4 hj,
    Subgroup.mem_bot] at hx'
  rw [hx',map_one,map_one] at hx
  exact (show τ = c*1*c⁻¹ by rw [hx]; group).trans (by group)

end UnitDistance.MixedTower.Selective
