module

public import UnitDistance.MixedTower.Selective.Groups.Boundary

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
variable {I : Type} [Fintype I] (g : I → G)
variable {b : Block G} {S : Subgroup G} [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.loops_le (hb : b.Fits ⊥ S) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (Y : Submodule K (I → R G)) (hc : ∀ v ∈ cycles g, b.e • v ∈ Y)
    (hs : ∀ x ∈ S, ∃ v, foxMap K G g v = letter x ∧ b.e • v ∈ Y) :
    b.loops g ≤ Y := by
  let Z := (Y.comap (scale I b.e)).map (foxMap K G g)
  have hz (x : G) (hx : x ∈ S) (a : R G) : letter x * a ∈ Z := by
    obtain ⟨u,hu,hu'⟩ := hs x hx
    have hl : letter x ∈ Z := ⟨u,hu',hu⟩
    have hr : a - (augmentation K G a) • 1 ∈ Fil G (0+1) := by
      rw [Fil,power_one,LinearMap.mem_ker]
      simp
    obtain ⟨v,_,hv⟩ := lift_boundary g hgen hr
    have hm : letter x * (a - (augmentation K G a) • 1) ∈ Z := by
      refine ⟨letter x • v,?_,by rw [boundary_smul,hv]⟩
      change b.e • letter x • v ∈ Y
      rw [←mul_smul,letter,mul_sub,hb.fix hG hx,mul_one,sub_self,zero_smul]
      exact Y.zero_mem
    simpa [mul_sub,mul_smul_comm] using Z.add_mem hm (Z.smul_mem (augmentation K G a) hl)
  rintro y ⟨hy,hc'⟩
  obtain ⟨v, rfl⟩ : ∃ v, b.e • v = y := by
    have h : ∀ i, ∃ u, b.e * u = y i := fun i => b.mem_M.mp (mem_vec.mp hy i)
    choose u hu using h
    exact ⟨u,funext hu⟩
  change foxMap K G g (b.e • v) = 0 at hc'
  rw [boundary_smul] at hc'
  obtain ⟨w,hw,hw'⟩ := hb.cancel hG Z hz hc'
  have hsub : v-w ∈ cycles g := by rw [mem_cycles,map_sub,hw',sub_self]
  simpa [smul_sub] using Y.add_mem (hc _ hsub) (show b.e • w ∈ Y from hw)

end Block
end UnitDistance.MixedTower.Selective
