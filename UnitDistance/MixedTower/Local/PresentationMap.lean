module

public import UnitDistance.MixedTower.Local.Presentation

@[expose] public section

/-!
# Changing the realization of a finite group
-/

namespace UnitDistance.MixedTower.Local

open scoped commutatorElement

variable {Q : Bool} {G H : Type} [Group G] [Group H]

def Presentation.map (P : Presentation Q G) (ρ : G →* H)
    (card : Nat.card H = if Q then 8192 else 2048)
    (gen : Subgroup.closure (Set.range ![ρ P.a,ρ P.b,ρ P.c,ρ P.f]) = ⊤) :
    Presentation Q H := by
  refine ⟨ρ P.a,ρ P.b,ρ P.c,ρ P.f,card,gen,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [map_pow,map_one] using congrArg ρ P.f_pow
  · simpa only [map_pow,map_one] using congrArg ρ P.a_pow
  · simpa only [map_pow,map_one] using congrArg ρ P.b_sq
  · simpa only [map_pow,map_one] using congrArg ρ P.c_sq
  · simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ P.a₁_pow
  · simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ P.a₂_sq
  · simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ P.a₃_sq
  · simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ P.b₁_sq
  · simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ P.z_sq
  · simpa only [map_commutatorElement,map_one] using congrArg ρ P.a₄_eq
  · simpa only [map_commutatorElement,map_one] using congrArg ρ P.b₂_eq
  · simpa only [map_commutatorElement,map_one] using congrArg ρ P.fc
  · simpa only [map_commutatorElement,map_one] using congrArg ρ P.fz
  · intro h
    simpa only [map_commutatorElement,map_pow,map_one] using congrArg ρ (P.a₁_sq_of_A h)
  · intro h
    simpa only [map_commutatorElement,map_one] using congrArg ρ (P.z_eq_of_A h)
  · intro x hx y hy
    simp only [← map_commutatorElement,← Set.image_singleton (f := ρ),← Set.image_insert_eq] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    change ρ u * ρ v = ρ v * ρ u
    rw [← map_mul,← map_mul,P.commute u hu v hv]

end UnitDistance.MixedTower.Local

