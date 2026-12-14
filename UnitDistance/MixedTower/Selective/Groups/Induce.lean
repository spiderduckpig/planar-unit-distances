module

public import UnitDistance.GroupAugmentationInducedFox
public import UnitDistance.JenningsFilteredInduction
public import UnitDistance.MixedTower.Selective.Groups.LocalCost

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

variable {I L : Type} [Fintype I] [Group L] {f : L →* G}

theorem Strict.layers (hf : Strict f) (n : ℕ) :
    Function.Injective (layerMap K L f n) :=
  (layerMap_injective_iff K L f n).mpr fun x _ hx => hf.reflect (n+1) x hx

theorem induce_aux {T : Type} [Fintype T] (e : R G ≃ₗ[K] (T →₀ R L))
    (hmul : ∀ a b t, e (a * induced K L f b) t = e a t * b)
    (g : I → L) {v : I → R G} (hv : v ∈ cycles (fun i => f (g i)))
    (a : Block G) {u : R G} (hu : u ∈ a.M) :
    u • v ∈ productRows f a.M (cycles g) := by
  let b (t : T) := e.symm (Finsupp.single t 1)
  let z (t : T) := fun i => e (v i) t
  have hz (t : T) : z t ∈ cycles g := by
    rw [mem_cycles]
    have he := induced_foxMap_coordinates K L G T f e hmul g v t
    rw [(mem_cycles _).mp hv,map_zero] at he
    exact he.symm
  have hv' (i : I) : v i = ∑ t, b t * induced K L f (z t i) := by
    apply e.injective
    ext1 s
    rw [map_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single s]
    · rw [hmul]
      simp [b,z]
    · intro t _ ht
      rw [hmul]
      simp [b,Finsupp.single_apply,ht,Ne.symm ht]
    · simp
  have he : u • v = ∑ t, act f (u * b t) (z t) := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,hv',Finset.mul_sum,Finset.sum_apply]
    exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
  rw [he]
  exact Submodule.sum_mem _ fun t _ => productRows_mem f (a.right_M hu _) (hz t)

theorem Strict.induce [Finite G] [Finite L] (hf : Strict f)
    (hL : IsPGroup 2 L) (hG : IsPGroup 2 G)
    (g : I → L) {v : I → R G} (hv : v ∈ cycles (fun i => f (g i)))
    (a : Block G) {u : R G} (hu : u ∈ a.M) :
    u • v ∈ productRows f a.M (cycles g) :=
  induce_aux (filteredCoordinates L G f hf.layers hL hG)
    (filteredCoordinates_mul L G f hf.layers hL hG) g hv a hu

end UnitDistance.MixedTower.Selective
