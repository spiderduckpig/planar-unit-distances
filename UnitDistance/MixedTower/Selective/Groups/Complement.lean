module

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

namespace Good
open Octic.Short (rd rd_sup rd_bot)
open FilteredHilbert
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {F : ℕ → Submodule K V} {N : ℕ} {t : ℝ} (hF : Good F N t)

include hF in
theorem complement {C : Submodule K V} (Y : Submodule K V) (h : Y ≤ C) :
    ∃ Z : Submodule K V, Y ⊔ Z = C ∧ mass F Y N t + mass F Z N t ≤ mass F C N t := by
  by_cases he : Y = C
  · subst Y
    have hz : (fun n => (⊥ : Submodule K V) ⊓ F n) = fun _ => ⊥ :=
      funext fun _ => bot_inf_eq _
    refine ⟨⊥,sup_bot_eq _,?_⟩
    unfold mass
    rw [hz]
    simp [value]
  have hex : ∃ d, C ⊓ F (d+1) ≤ Y := ⟨N,by rw [hF.ends (by omega),inf_bot_eq]; exact bot_le⟩
  let d := Nat.find hex
  have ht : C ⊓ F (d+1) ≤ Y := Nat.find_spec hex
  have hm : ¬ C ⊓ F d ≤ Y := by
    intro hle
    by_cases hd : d = 0
    · rw [hd,hF.top,inf_top_eq] at hle
      exact he (le_antisymm h hle)
    · exact Nat.find_min hex (show d-1 < d by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  obtain ⟨x,⟨hx,hxd⟩,hxy⟩ := Set.not_subset.mp
    (show ¬ (↑(C ⊓ F d) : Set V) ⊆ Y from hm)
  let X := Submodule.span K {x}
  have hd : Disjoint Y X := Submodule.disjoint_span_singleton.mpr (fun he => (hxy he).elim)
  have hxC : X ≤ C := (Submodule.span_singleton_le_iff_mem ..).mpr hx
  have hle : Y ⊔ X ≤ C := sup_le h hxC
  have hlt : Y < Y ⊔ X := lt_of_le_of_ne le_sup_left (fun he =>
    hxy ((show X ≤ Y by rw [he]; exact le_sup_right) (Submodule.subset_span rfl)))
  have heq (n : ℕ) : (Y ⊔ X) ⊓ F n = Y ⊓ F n ⊔ X ⊓ F n := by
    by_cases hn : n ≤ d
    · have hn' : X ≤ F n := (Submodule.span_singleton_le_iff_mem ..).mpr (hF.anti hn hxd)
      rw [sup_comm Y X,sup_inf_assoc_of_le _ hn',inf_eq_left.mpr hn',sup_comm]
    · exact le_antisymm ((le_inf
        ((inf_le_inf hle (hF.anti (show d+1 ≤ n by omega))).trans ht)
        inf_le_right).trans le_sup_left)
        (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right))
  have hr (n : ℕ) : rd ((Y ⊔ X) ⊓ F n) = rd (Y ⊓ F n) + rd (X ⊓ F n) := by
    have he := rd_sup (Y ⊓ F n) (X ⊓ F n)
    rw [(hd.mono inf_le_left inf_le_left).eq_bot,rd_bot,add_zero] at he
    rw [heq,he]
  have ha : mass F (Y ⊔ X) N t = mass F Y N t + mass F X N t := by
    unfold mass value
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    unfold rd at hr
    rw [hr,hr]
    ring
  obtain ⟨Z,hZ,hcost⟩ := complement (Y ⊔ X) hle
  refine ⟨X ⊔ Z,by rw [←sup_assoc,hZ],?_⟩
  linarith [hF.sup X Z]
termination_by Module.finrank K C - Module.finrank K Y
decreasing_by
  change Module.finrank K C - Module.finrank K ↥(Y ⊔ X) < Module.finrank K C - Module.finrank K Y
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have := Submodule.finrank_mono hle
  omega

end Good
end UnitDistance.MixedTower.Selective
