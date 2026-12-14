module

public import UnitDistance.MixedTower.Selective.Groups.Mass
public import UnitDistance.MixedTower.Selective.Groups.Extend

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

open FilteredHilbert

variable {V : Type} [AddCommGroup V] [Module K V] {N : ℕ} {t : ℝ}

theorem mass_weights {F : ℕ → Submodule K V} (hF : Good F N t)
    (U : Submodule K V) {I : Type} [Fintype I] (u : I → V) (w : I → ℕ)
    (hi : LinearIndependent K u)
    (h : ∀ n, U ⊓ F n = Submodule.span K {x | ∃ i, n ≤ w i ∧ x = u i}) :
    mass F U N t = ∑ i, t^(w i) := by
  have hN (i : I) : w i < N := by
    by_contra! he
    have hx : u i ∈ U ⊓ F N := by rw [h]; exact Submodule.subset_span ⟨i,he,rfl⟩
    rw [hF.bot,inf_bot_eq,Submodule.mem_bot] at hx
    exact hi.ne_zero i hx
  have hr (n : ℕ) : (Module.finrank K ↥(U ⊓ F n) : ℝ) =
      ∑ i, if n ≤ w i then (1 : ℝ) else 0 := by
    let f := fun i : {i : I // n ≤ w i} => u i.val
    have he : {x | ∃ i, n ≤ w i ∧ x = u i} = Set.range f := by
      ext x
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨⟨i,hi⟩,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,i.property,rfl⟩
    have hf : LinearIndependent K f := hi.comp _ Subtype.val_injective
    rw [h,he,finrank_span_eq_card hf,Fintype.card_subtype,←Finset.sum_filter]
    simp
  unfold mass value
  simp_rw [hr,←Finset.sum_sub_distrib,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (w i)]
  · simp
  · intro n _ hn
    have he : n ≤ w i ↔ n+1 ≤ w i := by omega
    simp [he]
  · exact fun hm => (hm (Finset.mem_range.mpr (hN i))).elim

namespace Block

variable {a b c : Block G} {S T : Subgroup G} [Finite G] (hG : IsPGroup 2 G)
variable (h : Good (Fil G) N t)

include hG h in
theorem Fits.mass_pool (hb : b.Fits ⊥ S) : mass (Fil G) (pool S) N t = b.cost t :=
  mass_weights h _ b.mon b.wt (hb.indep hG) (hb.pool_fil hG)

include hG h in
theorem Fits.mass_part (hb : b.Fits ⊥ S) (hc : c.Fits S T) :
    mass (Fil G) (b.part T) N t = t^b.maxWt * c.cost t := by
  rw [mass_weights h _ (b.rel c) (fun z => b.maxWt + c.wt z)
    (hb.indep_rel hG hc) (hb.part_fil hG hc), cost, Finset.mul_sum]
  simp only [pow_add]

include hG in
theorem Fits.cost_eq (hb : b.Fits S T) (hc : c.Fits S T) (t : ℝ)
    (ht : 0 < t) (ht' : t ≤ 1) : b.cost t = c.cost t := by
  obtain ⟨a,ha⟩ := exists_fits hG (bot_le : ⊥ ≤ S)
  have h := Good.base hG (le_refl _) ht ht'
  have he := (ha.mass_part hG h hb).symm.trans (ha.mass_part hG h hc)
  exact mul_left_cancel₀ (pow_pos ht _).ne' he

include hG h in
theorem Fits.mass_M_pos (hb : b.Fits ⊥ S) : 0 < mass (Fil G) b.M N t := by
  obtain ⟨c,hc⟩ := exists_fits hG (le_top : S ≤ ⊤)
  rw [M,hb.mass_part hG h hc]
  exact mul_pos (pow_pos h.pos _) (c.cost_pos h.pos)

end Block
end UnitDistance.MixedTower.Selective
