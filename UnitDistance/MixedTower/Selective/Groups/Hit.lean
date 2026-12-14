module

public import UnitDistance.MixedTower.Selective.Groups.Sample

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open Groups.Blocks
open FilteredHilbert

variable {G : Type} [Group G]
open ProCGroups
variable {A : Dyadics} {L : Lifts} {h : Realizes L} {hn : Native A L} {r : Fin 4 → Cut A L}

namespace Sample
variable [Finite G] (s : Sample h hn r G)

theorem test_local (j : Index) (x : LocalGroup A j) :
    s.test (s.f j x) = Test.map A L j x :=
  (s.read _).trans (DFunLike.congr_fun ((detector h hn).projection_local j) x)

theorem detected : Detected A s.f := by
  intro j
  obtain ⟨B⟩ := Groups.detected h hn j
  refine ⟨⟨B.g,B.card,B.positive,B.mem,?_⟩⟩
  intro n hn' x hx
  apply B.detect n hn' x
  rw [←s.test_local]
  exact map_dimensionSubgroup_le K G s.test n ⟨_,hx,rfl⟩

theorem test_mem {x : G} (hx : x ∈ s.S ⊔ D G 5) :
    s.test x ∈ (N h hn r).map (detector h hn).projection ⊔ D (Test.Q A L) 5 := by
  obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  rw [map_mul]
  apply Subgroup.mul_mem
  · exact (le_sup_left : (N h hn r).map (detector h hn).projection ≤
      (N h hn r).map (detector h hn).projection ⊔ D (Test.Q A L) 5) ⟨y,hy,(s.read y).symm⟩
  · exact (le_sup_right : D (Test.Q A L) 5 ≤
      (N h hn r).map (detector h hn).projection ⊔ D (Test.Q A L) 5)
      (map_dimensionSubgroup_le K G s.test 5 ⟨z,hz,rfl⟩)

theorem hit (j : Index) : (s.S ⊔ D G 5).comap (s.f j) =
    Subgroup.zpowers (rotor A j) := by
  apply le_antisymm
  · intro x hx
    change s.f j x ∈ s.S ⊔ D G 5 at hx
    rcases j with i|j
    · have he := s.test_mem hx
      rw [s.test_local] at he
      exact test_intersection h hn r i x he
    · have hu : s.S ⊔ D G 5 ≤ D G 4 := sup_le s.near
        (dimensionSubgroup_antitone K G (by decide))
      obtain ⟨B⟩ := s.detected (.inr j)
      have hh := B.detect 4 (by decide) x (hu hx)
      refine (show Subgroup.closure _ ≤ _ from (Subgroup.closure_le _).mpr ?_) hh
      rintro _ ⟨k,hk,_⟩
      rcases j with j|j <;> exact (show ¬ 4 ≤ 1 by decide) hk |>.elim
  · apply Subgroup.zpowers_le.mpr
    by_cases hq : flag j = true
    · rcases j with i|j
      · let T := s.S ⊔ D G 5
        have ht : T.Normal := (window s.near ((dimensionSubgroup_antitone K G
          (by decide : 2 ≤ 5)).trans (s.band_low.trans s.band_norm))).normal
        have hsel : s.moveBy i * s.f (dy i) (rotor A (dy i)) * (s.moveBy i)⁻¹ ∈ T :=
          (le_sup_left : s.S ≤ T) (s.selected i hq)
        simpa [Subgroup.mem_comap,mul_assoc] using ht.conj_mem _ hsel (s.moveBy i)⁻¹
      · contradiction
    · rw [rotor_off A j (Bool.eq_false_iff.mpr hq)]
      exact Subgroup.one_mem _

end Sample
end UnitDistance.MixedTower.Selective
