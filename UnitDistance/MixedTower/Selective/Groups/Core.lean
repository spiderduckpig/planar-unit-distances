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

namespace Block
variable {N T H S : Subgroup G} {a b c d : Block G}

def core (a b : Block G) := Submodule.span K (Set.range (a.rel b))

theorem core_mem (a b : Block G) (z : b.Choice) : a.rel b z ∈ a.core b :=
  Submodule.subset_span ⟨z,rfl⟩

theorem core_le (a b : Block G) : a.core b ≤ a.M := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  exact a.mul_mem_M _

theorem core_pair (a : Block G) (z : b.Choice) (w : d.Choice) :
    a.rel b z * d.mon w ∈ a.core (b.join d) := by
  rw [rel,mul_assoc,←mon_pair]
  exact a.core_mem _ _

variable [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.expand (ha : a.Fits ⊥ N) (hb : b.Fits N T) (hc : c.Fits T H) (hd : d.Fits H S)
    (Z : Submodule K (R G)) (hz : ∀ m ∈ a.core (b.join d), ∀ k, m * c.mon k ∈ Z) :
    a.part S ≤ Z := by
  rw [ha.part_span hG (hb.exchange hc hd)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := ((b.join d).pair c).surjective i
  rw [rel,mon_pair,←mul_assoc]
  exact hz _ (a.core_mem _ _) k

include hG in
theorem Fits.core_mem' (ha : a.Fits ⊥ N) (hb : b.Fits N T)
    {x : R G} (hx : x ∈ a.part T) (w : d.Choice) :
    x * d.mon w ∈ a.core (b.join d) := by
  rw [ha.part_span hG hb] at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z,rfl⟩ := h
    exact core_pair a z w
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h

include hG in
theorem Fits.comm_pool (ha : a.Fits ⊥ N) (ht : T ≤ Subgroup.normalizer N)
    {u : R G} (hu : u ∈ pool T) : u * a.e = a.e * u := by
  induction hu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z,rfl⟩ := h
    exact ha.comm hG (ht z.property)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul,mul_add,h₁,h₂]
  | smul r _ _ h => rw [smul_mul_assoc,mul_smul_comm,h]

include hG in
theorem Fits.core_left (ha : a.Fits ⊥ N) (hb : b.Fits N T) (ht : T ≤ Subgroup.normalizer N)
    {u v : R G} (hu : u ∈ pool T) (hv : v ∈ a.core (b.join d)) :
    u * v ∈ a.core (b.join d) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨z,rfl⟩ := h
    obtain ⟨⟨x,y⟩,rfl⟩ := (b.pair d).surjective z
    rw [rel,mon_pair,←mul_assoc,←mul_assoc,ha.comm_pool hG ht hu,mul_assoc a.e u]
    exact ha.core_mem' hG hb (a.mem_part.mpr ⟨_,pool.mul hu (hb.mon_pool x),rfl⟩) y
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

include hG in
theorem Fits.split_cost {n : ℕ} {t : ℝ} (h : Good (Fil G) n t)
    (ha : a.Fits ⊥ N) (hb : b.Fits N T) (hc : c.Fits T H) (hd : d.Fits H S) :
    mass (Fil G) (a.part S) n t = t^a.maxWt * (b.join d).cost t * c.cost t := by
  rw [ha.mass_part hG h (hb.exchange hc hd),cost_join,mul_assoc]

end Block
end UnitDistance.MixedTower.Selective
