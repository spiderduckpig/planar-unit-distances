module

public import UnitDistance.MixedTower.Selective.Groups.Monomial

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open JenningsCollection

variable {G : Type} [Group G]

/-! Copies of subgroup algebras inside the ambient group algebra. -/

def pool (S : Subgroup G) : Submodule K (R G) :=
  Submodule.span K (Set.range fun x : S => delta K x.val)

namespace pool
variable {S T : Subgroup G} {a b : R G}

theorem basic {x : G} (hx : x ∈ S) : delta K x ∈ pool S :=
  Submodule.subset_span ⟨⟨x,hx⟩,rfl⟩

theorem one : (1 : R G) ∈ pool S := basic S.one_mem

theorem diff {x : G} (hx : x ∈ S) : letter x ∈ pool S :=
  (pool S).sub_mem (basic hx) one

theorem mono (hst : S ≤ T) : pool S ≤ pool T := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact basic (hst x.property)

theorem mul (ha : a ∈ pool S) (hb : b ∈ pool S) : a*b ∈ pool S := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x,rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y,rfl⟩ := hy
      rw [delta_mul]
      exact basic (S.mul_mem x.property y.property)
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact (pool S).add_mem h₁ h₂
    | smul r _ _ h => rw [mul_smul_comm]; exact (pool S).smul_mem r h
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact (pool S).add_mem h₁ h₂
  | smul r _ _ h => rw [smul_mul_assoc]; exact (pool S).smul_mem r h

theorem rank [Finite G] (S : Subgroup G) : Module.finrank K (pool S) = Nat.card S := by
  letI := Fintype.ofFinite S
  have hi : LinearIndependent K (fun x : S => delta K x.val) :=
    (MonoidAlgebra.basis G K).linearIndependent.comp _ Subtype.val_injective
  rw [pool,finrank_span_eq_card hi,Nat.card_eq_fintype_card]

end pool

theorem span_slice {V I J : Type} [AddCommGroup V] [Module K V] {b : I → V}
    (hi : LinearIndependent K b) (f : J → I) (p : I → Prop) :
    Submodule.span K (Set.range (b ∘ f)) ⊓
      Submodule.span K {x | ∃ i, p i ∧ x = b i} =
      Submodule.span K {x | ∃ j, p (f j) ∧ x = b (f j)} := by
  let X := Submodule.span K {x | ∃ j, p (f j) ∧ x = b (f j)}
  let Y := Submodule.span K (b '' {i | p i})
  let Z := Submodule.span K (b '' {i | ¬p i})
  have hxy : X ≤ Y := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    exact Submodule.subset_span ⟨_,hj,rfl⟩
  have hxz : Submodule.span K (Set.range (b ∘ f)) ≤ X ⊔ Z := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : p (f j)
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j,hj,rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨_,hj,rfl⟩)
  have he : {x | ∃ i, p i ∧ x = b i} = b '' {i | p i} := by
    ext x
    simp [Set.mem_image,eq_comm]
  rw [he]
  refine le_antisymm ?_ (le_inf ?_ hxy)
  · rintro x ⟨hx,hy⟩
    obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp (hxz hx)
    have hzy : z ∈ Y := by simpa using Y.sub_mem hy (hxy hu)
    have hd : Disjoint Y Z := hi.disjoint_span_image (Set.disjoint_left.mpr fun _ h h' => h' h)
    have hz0 := Submodule.disjoint_def.mp hd z hzy hz
    simpa [hz0] using hu
  · apply Submodule.span_le.mpr
    rintro x ⟨j,_,rfl⟩
    exact Submodule.subset_span ⟨j,rfl⟩

namespace Block
variable {b c : Block G} {S T : Subgroup G}

theorem Fits.mon_pool (hb : b.Fits T S) (z : b.Choice) : b.mon z ∈ pool S := by
  have h (l : List (Fin b.r)) :
      (l.map (fun i => if z i then letter (b.g i) else 1)).prod ∈ pool S := by
    induction l with
    | nil => exact pool.one
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons]
      apply pool.mul _ ih
      split
      · exact pool.diff (hb.inside i)
      · exact pool.one
  simpa only [mon,binaryMonomial,←List.ofFn_eq_map] using h (List.finRange b.r)

variable [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.pool_eq (hb : b.Fits ⊥ S) :
    pool S = Submodule.span K (Set.range b.mon) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hb.mon_pool _
  · rw [finrank_span_eq_card (hb.indep hG),pool.rank,Fintype.card_fun,
      Fintype.card_bool,Fintype.card_fin,hb.card_bot]

include hG in
theorem Fits.pool_fil (hb : b.Fits ⊥ S) (n : ℕ) :
    pool S ⊓ Fil G n = Submodule.span K {x | ∃ z, n ≤ b.wt z ∧ x = b.mon z} := by
  obtain ⟨c,hc⟩ := exists_fits hG (le_top : S ≤ ⊤)
  let f := fun x : b.Choice => b.pair c (x,fun _ => false)
  have he : (b.join c).mon ∘ f = b.mon := by
    funext x
    simp only [f,Function.comp_apply,mon_pair,mon_zero,mul_one]
  rw [hb.pool_eq hG,←(hb.join hc).span hG n]
  have hs := span_slice ((hb.join hc).indep_top hG) f (fun i => n ≤ (b.join c).wt i)
  rw [he] at hs
  simpa only [f,mon_pair,wt_pair,mon_zero,wt_zero,mul_one,add_zero] using hs

include hG in
theorem Fits.pool_bot (hb : b.Fits ⊥ S) :
    pool S ⊓ Fil G (b.maxWt+1) = ⊥ := by
  rw [hb.pool_fil hG]
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact (Nat.not_succ_le_self _ (hz.trans (b.wt_le z))).elim

end Block
end UnitDistance.MixedTower.Selective
