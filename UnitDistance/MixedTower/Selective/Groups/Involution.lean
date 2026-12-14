module

public import Mathlib.Data.ZMod.QuotientGroup
public import UnitDistance.MixedTower.Selective.Groups.Weight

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

namespace Block

theorem empty_cost (G : Type) [Group G] (t : ℝ) : (empty G).cost t = 1 := by
  rw [cost_product]
  simp [empty]

theorem empty_e (G : Type) [Group G] : (empty G).e = 1 := by
    have h : (fun _ : Fin (empty G).r => true) = fun _ => false := by funext i; exact i.elim0
    rw [e,h,mon_zero]

theorem empty_wt (G : Type) [Group G] : (empty G).maxWt = 0 := by
  simp [empty,maxWt,wt,binaryWeight]

theorem empty_M (G : Type) [Group G] : (empty G).M = ⊤ := by
  exact top_unique fun x _ => (empty G).mem_M.mpr ⟨x,by rw [empty_e,one_mul]⟩

variable [Finite G] {x : G}

theorem powers_cases (h2 : x^2 = 1) {y : G} (hy : y ∈ Subgroup.zpowers x) :
    y = 1 ∨ y = x := by
  by_cases hx : x = 1
  · subst x
    simp at hy
    exact .inl hy
  rw [mem_zpowers_iff_mem_range_orderOf,orderOf_eq_prime h2 hx] at hy
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
  have hk' := Finset.mem_range.mp hk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> simp

theorem involution (hx : x ≠ 1) (h2 : x^2 = 1) (h4 : x ∈ D G 4) (h5 : x ∉ D G 5) :
    (single x 4 (by decide) h4).Fits ⊥ (Subgroup.zpowers x) where
  le := bot_le
  inside _ := Subgroup.mem_zpowers _
  gen n := by
    rintro y ⟨hy,hy'⟩
    rcases powers_cases h2 hy with rfl|rfl
    · exact Subgroup.one_mem _
    · have hn : n ≤ 4 := by
        by_contra! h
        exact h5 (dimensionSubgroup_antitone K G h hy')
      apply (le_sup_right : (single y 4 (by decide) h4).dirs n ≤
        ⊥ ⊓ D G n ⊔ (single y 4 (by decide) h4).dirs n)
      exact Subgroup.subset_closure ⟨(0 : Fin 1),hn,rfl⟩
  card := by simp [single,Nat.card_zpowers,orderOf_eq_prime h2 hx]

omit [Finite G] in
theorem single_e {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ D G n) :
    (single x n hn hx).e = letter x := by
  simp [single,e,mon,binaryMonomial,List.ofFn_succ]

omit [Finite G] in
theorem single_wt {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ D G n) :
    (single x n hn hx).maxWt = n := by simp [single,maxWt,wt,binaryWeight]

omit [Finite G] in
theorem single_cost {n : ℕ} (hn : 1 ≤ n) (hx : x ∈ D G n) (t : ℝ) :
    (single x n hn hx).cost t = 1 + t^n := by rw [cost_product]; simp [single]

end Block
end UnitDistance.MixedTower.Selective
