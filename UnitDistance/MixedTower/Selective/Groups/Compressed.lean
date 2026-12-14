module

public import UnitDistance.MixedTower.Selective.Groups.LoopMass
public import UnitDistance.MixedTower.Selective.Groups.LoopSpan
public import UnitDistance.MixedTower.Selective.Groups.Involution
public import UnitDistance.MixedTower.Selective.Groups.Complement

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
variable [Finite G] (hG : IsPGroup 2 G) (hgen : Subgroup.closure (Set.range g) = ⊤)
variable {N : ℕ} {t : ℝ} (h : Good (Fil G) N t)

include hG h in
theorem Block.Fits.mass_M {b : Block G} {S : Subgroup G} (hb : b.Fits ⊥ S) :
    b.cost t * mass (Fil G) b.M N t = t^b.maxWt * mass (Fil G) ⊤ N t := by
  obtain ⟨c,hc⟩ := Block.exists_fits hG (le_top : S ≤ ⊤)
  rw [Block.M,hb.mass_part hG h hc,←pool_top,(hb.join hc).mass_pool hG h,Block.cost_join]
  ring

include hG h hgen in
theorem mass_cycles :
    t * mass (row G I) (cycles g) N t =
      1 + ((Fintype.card I : ℝ)*t - 1) * mass (Fil G) ⊤ N t := by
  have he := (Block.empty_fits (⊥ : Subgroup G)).mass_loops g hG h hgen
  rwa [Block.empty_wt,pow_zero,Block.loops,Block.empty_M,vec_top,top_inf_eq] at he

include hG h hgen in
theorem rotated {x : G} (hx : x ≠ 1) (h2 : x^2 = 1) (h4 : x ∈ D G 4) (h5 : x ∉ D G 5) :
    t^4 + ((Fintype.card I : ℝ)*t - 1) * mass (Fil G)
        (Block.single x 4 (by decide) h4).M N t ≤
      t * mass (row G I) ((cycles g).map (scale I (letter x))) N t + t^8 := by
  let b := Block.single x 4 (by decide) h4
  have hb : b.Fits ⊥ (Subgroup.zpowers x) := Block.involution hx h2 h4 h5
  have he := hb.mass_loops g hG h hgen
  have hw : b.maxWt = 4 := Block.single_wt _ _
  have hx' : b.e = letter x := Block.single_e _ _
  obtain ⟨u,hu,hu'⟩ := lift_boundary g hgen (n := 3) (a := letter x) h4
  let Y := (cycles g).map (scale I (letter x))
  let Z := Submodule.span K {b.e • u}
  have hc : b.loops g ≤ Y ⊔ Z := by
    apply hb.loops_le g hG hgen
    · intro v hv
      rw [hx']
      exact Submodule.mem_sup_left ⟨v,hv,rfl⟩
    intro y hy
    rcases Block.powers_cases h2 hy with rfl|rfl
    · exact ⟨0,by simp [letter],by simp⟩
    · exact ⟨u,hu',Submodule.mem_sup_right (Submodule.subset_span rfl)⟩
  have hr : Good (row G I) N t := h.vec I
  have hl : mass (row G I) Z N t ≤ t^7 := hr.line
    (smul_mem_row (show b.e ∈ Fil G 4 by rw [←hw]; exact b.e_mem) hu)
  have hm := (hr.mono hc).trans ((hr.sup Y Z).trans (add_le_add_right hl _))
  rw [hw] at he
  rw [←he]
  convert mul_le_mul_of_nonneg_left hm h.pos.le using 1
  change t * mass (row G I) Y N t + t^8 = _
  ring

/-! A filtered set of representatives modulo the central involution. The
term of degree twelve is the cost of the single lifted involution loop. -/
include hG h hgen in
theorem compressed {x : G} (h2 : x^2 = 1) (h4 : x ∈ D G 4) (h5 : D G 5 = ⊥) :
    ∃ (b : Block G) (Y : Submodule K (I → R G)),
      b.Fits ⊥ (Subgroup.zpowers x) ∧
      ((cycles g).map (scale I (letter x))) ⊔ Y = cycles g ∧
      b.cost t * (t * mass (row G I) Y N t) ≤
        1 + ((Fintype.card I : ℝ)*t - 1) * mass (Fil G) ⊤ N t +
          (if x = 1 then 0 else t^12) := by
  have ha := mass_cycles g hG hgen h
  by_cases hx : x = 1
  · subst x
    refine ⟨Block.empty _,cycles g,?_,?_,?_⟩
    · simpa using Block.empty_fits (⊥ : Subgroup G)
    · exact sup_eq_right.mpr (by rintro _ ⟨v,hv,rfl⟩; exact cycles_smul g _ hv)
    · rw [Block.empty_cost,one_mul,ha,ite_eq_left rfl,add_zero]
  have hn : x ∉ D G 5 := by simpa [h5] using hx
  let b := Block.single x 4 (by decide) h4
  have hb : b.Fits ⊥ (Subgroup.zpowers x) := Block.involution hx h2 h4 hn
  let Z := (cycles g).map (scale I (letter x))
  have hz : Z ≤ cycles g := by
    rintro _ ⟨v,hv,rfl⟩
    exact cycles_smul g _ hv
  obtain ⟨Y,hy,hc⟩ := (h.vec I).complement Z hz
  refine ⟨b,Y,hb,hy,?_⟩
  have hw : b.cost t = 1 + t^4 := Block.single_cost _ _ _
  have he := hb.mass_M hG h
  rw [hw,show b.maxWt = 4 from Block.single_wt _ _] at he
  have hl : t^4 + ((Fintype.card I : ℝ)*t - 1) * mass (Fil G) b.M N t ≤
      t * mass (row G I) Z N t + t^8 := rotated g hG hgen h hx h2 h4 hn
  rw [hw,ite_eq_right hx]
  have ht := h.pos
  change mass (row G I) Z N t + mass (row G I) Y N t ≤ mass (row G I) (cycles g) N t at hc
  linear_combination (1+t^4)*t * hc + (1+t^4) * hl + (1+t^4) * ha -
    ((Fintype.card I : ℝ)*t - 1) * he

end UnitDistance.MixedTower.Selective
