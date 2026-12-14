module

public import UnitDistance.MixedTower.Selective.Groups.Boundary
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
open FilteredHilbert

variable [Finite G] {I : Type} [Fintype I] (g : I → G)
variable {b : Block G} {S : Subgroup G} (hG : IsPGroup 2 G)
variable {N : ℕ} {t : ℝ} (h : Good (Fil G) N t)

include hG h in
theorem Fits.mass_J (hb : b.Fits ⊥ S) :
    t^b.maxWt + mass (Fil G) b.J N t = mass (Fil G) b.M N t := by
  obtain ⟨f,hf⟩ := hb.factor hG (augmentation K G).toLinearMap (by
    intro x _ a
    simp)
  have hker : b.M ⊓ f.ker = b.J := by
    rw [J,hb.M_fil hG,Fil,power_one]
    ext x
    constructor
    · rintro ⟨hx,hk⟩
      obtain ⟨a,rfl⟩ := b.mem_M.mp hx
      exact ⟨a,by change (augmentation K G).toLinearMap a = 0; rw [←hf]; exact hk,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨b.mul_mem_M a,show f (b.e * a) = 0 by rw [hf]; exact ha⟩
  have hm : (fun n => (b.M ⊓ Fil G n).map f) =
      fun n => if n ≤ b.maxWt then (⊤ : Submodule K K) else ⊥ := by
    funext n
    split
    · rename_i hn
      apply top_unique
      intro k _
      refine ⟨b.e * (k • 1),⟨b.mul_mem_M _,
        power_antitone K G hn (mul_mem_right K G _ _ _ b.e_mem)⟩,?_⟩
      rw [hf]
      simp
    · rename_i hn
      apply bot_unique
      rintro _ ⟨a,ha,rfl⟩
      exact show f a = 0 from (show a ∈ b.M ⊓ f.ker by
        rw [hker]
        exact ⟨ha.1,power_antitone K G (by omega : b.maxWt+1 ≤ n) ha.2⟩).2
  have hN : b.maxWt < N := by
    by_contra! he
    have he' := b.e_mem
    rw [h.ends he,Submodule.mem_bot] at he'
    exact hb.e_ne hG he'
  have he := value_map_add_kernel K (R G) K (fun n => b.M ⊓ Fil G n) f N t
  have hk : (fun n => b.M ⊓ Fil G n ⊓ f.ker) = fun n => b.J ⊓ Fil G n := by
    funext n
    rw [←hker,inf_assoc,inf_comm _ f.ker,←inf_assoc]
  rw [hm,hk,jump _ hN,finrank_top,Module.finrank_self,Nat.cast_one,one_mul] at he
  exact he

include hG h in
theorem Fits.mass_loops (hb : b.Fits ⊥ S) (hgen : Subgroup.closure (Set.range g) = ⊤) :
    t * mass (row G I) (b.loops g) N t =
      t^b.maxWt + ((Fintype.card I : ℝ)*t-1) * mass (Fil G) b.M N t := by
  have he := value_map_add_kernel K (I → R G) (R G)
    (fun n => vec I b.M ⊓ row G I n) (foxMap K G g) N t
  have hi : (fun n => (vec I b.M ⊓ row G I n).map (foxMap K G g)) =
      fun n => b.J ⊓ Fil G (n+1) := funext (hb.boundary g hG hgen)
  have hk : (fun n => vec I b.M ⊓ row G I n ⊓ (foxMap K G g).ker) =
      fun n => b.loops g ⊓ row G I n := by
    funext n
    rw [loops,cycles,inf_assoc,inf_comm _ (foxMap K G g).ker,←inf_assoc]
  rw [hi,hk] at he
  change _ + mass (row G I) (b.loops g) N t = mass (row G I) (vec I b.M) N t at he
  rw [row,mass_vec] at he
  have hs := h.extend b.J (N+1) (by omega)
  have h₀ : b.J ⊓ Fil G 0 = b.J := inf_eq_left.mpr le_top
  have h₁ : b.J ⊓ Fil G 1 = b.J :=
    inf_eq_left.mpr (inf_le_right.trans (power_antitone K G (by omega)))
  unfold mass at hs
  rw [value_succ] at hs
  rw [h₀,h₁,sub_self,zero_add] at hs
  unfold mass at he ⊢
  unfold row
  have hj := hb.mass_J hG h
  unfold mass at hj
  linear_combination t * he - hs - hj

end Block
end UnitDistance.MixedTower.Selective
