module

public import UnitDistance.MixedTower.Selective.Groups.Coset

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

variable {b c : Block G} {S : Subgroup G} [Finite G] (hG : IsPGroup 2 G)

private theorem Fits.extend (hb : b.Fits ⊥ S) (hc : c.Fits S ⊤)
    {V : Type} [AddCommGroup V] [Module K V] (f : c.Choice → V)
    (h : IsPGroup 2 G) :
    ∃ g : R G →ₗ[K] V, ∀ z, g (b.rel c z) = f z := by
  let a := b.join c
  have ha := hb.join hc
  let B := homogeneousBinaryBasis G h a.r a.g a.w a.pos a.mem
    (spansActualLayers_of_generation G a.g a.w a.mem ha.gen_top) ha.card_top
  have he : ⇑B = a.mon := by funext; exact homogeneousBinaryBasis_apply _ _ _ _ _ _ _ _ _ _
  refine ⟨B.constr K (fun i => f ((b.pair c).symm i).2),fun z => ?_⟩
  rw [←rel_pair, ←show ⇑B = (b.join c).mon from he, Module.Basis.constr_basis,
      Equiv.symm_apply_apply]

include hG in
theorem Fits.factor (hb : b.Fits ⊥ S)
    {V : Type} [AddCommGroup V] [Module K V] (f : R G →ₗ[K] V)
    (hf : ∀ x ∈ S, ∀ a, f (delta K x * a) = f a) :
    ∃ g : R G →ₗ[K] V, ∀ a, g (b.e * a) = f a := by
  obtain ⟨c,hc⟩ := exists_fits hG (le_top : S ≤ ⊤)
  obtain ⟨g,hg⟩ := hb.extend hc (fun z => f (c.mon z)) hG
  have hp (a : R G) (ha : a ∈ pool S) (u : R G) :
      f (a*u) = (augmentation K G a) • f u := by
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨x,rfl⟩ := hx
      rw [hf _ x.property,augmentation_delta,one_smul]
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [add_mul,map_add,map_add,h₁,h₂,add_smul]
    | smul r _ _ h => rw [smul_mul_assoc,map_smul,h,map_smul,smul_assoc]
  refine ⟨g,fun a => ?_⟩
  have ha : a ∈ Submodule.span K (Set.range (b.join c).mon) := by
    rw [←(hb.join hc).pool_eq hG,pool_top]
    trivial
  induction ha using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨⟨x,y⟩,rfl⟩ := (b.pair c).surjective i
    rw [mon_pair,hp _ (hb.mon_pool x),←mul_assoc,hb.absorb hG (hb.mon_pool x),
        smul_mul_assoc,map_smul]
    exact congrArg _ (hg y)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add,map_add,map_add,h₁,h₂]
  | smul r _ _ h => rw [mul_smul_comm,map_smul,map_smul,h]

include hG in
theorem Fits.cancel (hb : b.Fits ⊥ S) (Y : Submodule K (R G))
    (hy : ∀ x ∈ S, ∀ a, letter x * a ∈ Y)
    {a : R G} (ha : b.e * a = 0) : a ∈ Y := by
  obtain ⟨g,hg⟩ := hb.factor hG Y.mkQ (by
    intro x hx u
    rw [←sub_eq_zero,←map_sub,←LinearMap.mem_ker,Submodule.ker_mkQ]
    simpa [letter,sub_mul] using hy x hx u)
  rw [←Submodule.Quotient.mk_eq_zero]
  change Y.mkQ a = 0
  rw [←hg,ha,map_zero]

end Block
end UnitDistance.MixedTower.Selective
