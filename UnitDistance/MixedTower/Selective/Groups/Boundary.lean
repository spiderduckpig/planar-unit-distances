module

public import UnitDistance.GroupAugmentationFoxPresentation
public import UnitDistance.MixedTower.Selective.Groups.Tuples
public import UnitDistance.MixedTower.Selective.Groups.Cancel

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

variable {I : Type} [Fintype I] (g : I → G)

def cycles := (foxMap K G g).ker

theorem mem_cycles {v : I → R G} : v ∈ cycles g ↔ foxMap K G g v = 0 := Iff.rfl

theorem boundary_smul (a : R G) (x : I → R G) :
    foxMap K G g (a • x) = a * foxMap K G g x :=
  map_smul (foxMapAlgebra K G g) a x

theorem cycles_smul (a : R G) {x : I → R G} (hx : x ∈ cycles g) : a • x ∈ cycles g := by
  rw [mem_cycles,boundary_smul,(mem_cycles _).mp hx,mul_zero]

theorem lift_boundary (hgen : Subgroup.closure (Set.range g) = ⊤)
    {n : ℕ} {a : R G} (ha : a ∈ Fil G (n+1)) :
    ∃ x ∈ row G I n, foxMap K G g x = a := by
  rw [Fil,←foxMap_strict K G g hgen] at ha
  exact ha

namespace Block

variable {b : Block G} {S : Subgroup G} [Finite G] (hG : IsPGroup 2 G)

def J (b : Block G) := b.M ⊓ Fil G (b.maxWt+1)

def loops (b : Block G) := vec I b.M ⊓ cycles g

include hG in
theorem Fits.coefficients (hb : b.Fits ⊥ S) (n : ℕ) :
    b.M ⊓ Fil G n = (Fil G (n-b.maxWt)).map (LinearMap.mul K (R G) b.e) := by
  rw [←hb.M_fil hG]
  by_cases hn : b.maxWt ≤ n
  · rw [Nat.add_sub_of_le hn]
  · rw [Nat.sub_eq_zero_of_le (by omega),add_zero,inf_eq_left.mpr b.M_le,
      inf_eq_left.mpr (b.M_le.trans (power_antitone K G (by omega)))]

include hG in
theorem Fits.rows (hb : b.Fits ⊥ S) (n : ℕ) :
    vec I b.M ⊓ row G I n = (row G I (n-b.maxWt)).map (scale I b.e) := by
  rw [row,vf,←vec_inf,hb.coefficients hG]
  ext x
  rw [mem_vec]
  constructor
  · intro hx
    choose y hy hy' using hx
    exact ⟨y,mem_row.mpr hy,funext hy'⟩
  · rintro ⟨y,hy,rfl⟩ i
    exact ⟨y i,mem_row.mp hy i,rfl⟩

include hG in
theorem Fits.boundary (hb : b.Fits ⊥ S) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (n : ℕ) :
    (vec I b.M ⊓ row G I n).map (foxMap K G g) = b.J ⊓ Fil G (n+1) := by
  have he : b.J ⊓ Fil G (n+1) = b.M ⊓ Fil G (b.maxWt+(n-b.maxWt+1)) := by
    unfold J
    rw [inf_assoc]
    by_cases hn : b.maxWt ≤ n
    · rw [inf_eq_right.mpr (power_antitone K G (by omega : b.maxWt+1 ≤ n+1))]
      rw [show b.maxWt+(n-b.maxWt+1) = n+1 by omega]
    · rw [inf_eq_left.mpr (power_antitone K G (by omega : n+1 ≤ b.maxWt+1))]
      rw [show b.maxWt+(n-b.maxWt+1) = b.maxWt+1 by omega]
  rw [he,hb.rows hG,hb.M_fil hG,Fil,←foxMap_strict K G g hgen,
    ←Submodule.map_comp,←Submodule.map_comp]
  have heq : (foxMap K G g).comp (scale I b.e) =
      (LinearMap.mul K (R G) b.e).comp (foxMap K G g) := LinearMap.ext (boundary_smul g b.e)
  rw [heq]
  rfl

end Block
end UnitDistance.MixedTower.Selective
