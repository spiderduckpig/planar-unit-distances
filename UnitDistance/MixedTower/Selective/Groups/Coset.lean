module

public import UnitDistance.MixedTower.Selective.Groups.Trace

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

theorem pool_top : pool (⊤ : Subgroup G) = ⊤ := by
  apply top_unique
  rw [←span_delta G]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,rfl⟩
  exact pool.basic (Subgroup.mem_top y)

namespace Block

variable (b c : Block G)

def part (S : Subgroup G) := (pool S).map (LinearMap.mul K (R G) b.e)

def M := b.part ⊤

def rel (x : c.Choice) := b.e * c.mon x

theorem part_mono {S T : Subgroup G} (h : S ≤ T) : b.part S ≤ b.part T :=
  Submodule.map_mono (pool.mono h)

theorem mem_part {a : R G} {S : Subgroup G} :
    a ∈ b.part S ↔ ∃ y ∈ pool S, b.e*y = a := Iff.rfl

theorem mem_M {a : R G} : a ∈ b.M ↔ ∃ y, b.e*y = a := by
  rw [M,mem_part,pool_top]
  simp

theorem mul_mem_M (a : R G) : b.e * a ∈ b.M := b.mem_M.mpr ⟨a,rfl⟩

theorem right_M {a : R G} (ha : a ∈ b.M) (x : R G) : a*x ∈ b.M := by
  obtain ⟨u,rfl⟩ := b.mem_M.mp ha
  rw [mul_assoc]
  exact b.mul_mem_M _

theorem rel_pair (x : c.Choice) :
    (b.join c).mon (b.pair c ((fun _ => true),x)) = b.rel c x := b.mon_pair c _ _

theorem rel_wt (x : c.Choice) :
    (b.join c).wt (b.pair c ((fun _ => true),x)) = b.maxWt + c.wt x := b.wt_pair c _ _

variable {b c} {S T : Subgroup G} [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.indep_rel (hb : b.Fits ⊥ S) (hc : c.Fits S T) :
    LinearIndependent K (b.rel c) := by
  let f := fun x : c.Choice => b.pair c (fun _ => true,x)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd ((b.pair c).injective h)
  have he : (b.join c).mon ∘ f = b.rel c := funext (b.rel_pair c)
  rw [←he]
  exact ((hb.join hc).indep hG).comp _ hf

include hG in
theorem Fits.part_span (hb : b.Fits ⊥ S) (hc : c.Fits S T) :
    b.part T = Submodule.span K (Set.range (b.rel c)) := by
  apply le_antisymm
  · rw [part,Submodule.map_le_iff_le_comap,(hb.join hc).pool_eq hG]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := (b.pair c).surjective i
    change b.e * _ ∈ Submodule.span K (Set.range (b.rel c))
    rw [mon_pair,←mul_assoc,hb.absorb hG (hb.mon_pool _),smul_mul_assoc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨y,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact b.mem_part.mpr ⟨_,hc.mon_pool i,rfl⟩

include hG in
theorem Fits.part_fil (hb : b.Fits ⊥ S) (hc : c.Fits S T) (n : ℕ) :
    b.part T ⊓ Fil G n =
      Submodule.span K {x | ∃ z, n ≤ b.maxWt + c.wt z ∧ x = b.rel c z} := by
  have hle : b.part T ≤ pool T := by
    rintro _ ⟨x,hx,rfl⟩
    exact pool.mul (pool.mono hc.le (hb.mon_pool _)) hx
  rw [←inf_eq_left.mpr hle, inf_assoc, (hb.join hc).pool_fil hG, hb.part_span hG hc]
  let f := fun x : c.Choice => b.pair c (fun _ => true,x)
  have he : (b.join c).mon ∘ f = b.rel c := funext (b.rel_pair c)
  have hs := span_slice ((hb.join hc).indep hG) f (fun i => n ≤ (b.join c).wt i)
  rw [he] at hs
  simpa only [f,rel_pair,rel_wt] using hs

omit [Finite G] in
theorem M_le : b.M ≤ Fil G b.maxWt := by
  intro x hx
  obtain ⟨a,rfl⟩ := b.mem_M.mp hx
  exact mul_mem_right K G _ _ _ b.e_mem

include hG in
theorem Fits.M_fil (hb : b.Fits ⊥ S) (n : ℕ) :
    b.M ⊓ Fil G (b.maxWt+n) = (Fil G n).map (LinearMap.mul K (R G) b.e) := by
  obtain ⟨c,hc⟩ := exists_fits hG (le_top : S ≤ ⊤)
  refine le_antisymm ?_ ?_
  · rw [M,hb.part_fil hG hc]
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨_,power_antitone K G (Nat.le_of_add_le_add_left hz) (c.mon_mem z),rfl⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨b.mul_mem_M x,mul_mem_add K G b.e_mem hx⟩

end Block
end UnitDistance.MixedTower.Selective
