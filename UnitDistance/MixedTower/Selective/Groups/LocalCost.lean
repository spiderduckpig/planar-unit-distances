module

public import UnitDistance.MixedTower.Selective.Groups.Reduce
public import UnitDistance.MixedTower.Selective.Groups.Window
public import UnitDistance.MixedTower.Selective.Groups.Compressed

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

variable {I L : Type} [Fintype I] [Group L] [Finite G] [Finite L]

theorem cost_algebra {s y p q b c t k r : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hb : 0 < b) (hc : 0 < c)
    (hs : s ≤ q*y) (hy : b*(t*y) ≤ 1 + k*p + r) (hp : p = b*c) :
    t*s ≤ (k + (1+r)/p)*(q*c) := by
  subst p
  refine (mul_le_mul_of_nonneg_left hs ht.le).trans ?_
  have h : t*y ≤ (1 + k*(b*c) + r)/b := (le_div_iff₀' hb).mpr hy
  calc
    _ = q*(t*y) := by ring
    _ ≤ q*((1+k*(b*c)+r)/b) := mul_le_mul_of_nonneg_left h hq.le
    _ = _ := by field_simp; ring

theorem local_cost (hG : IsPGroup 2 G) (hL : IsPGroup 2 L)
    {N T : Subgroup G} (hw : Window N T) {a : Block G} (ha : a.Fits ⊥ N)
    {f : L →* G} (hf : Strict f) {x : L} (he : T.comap f = Subgroup.zpowers x)
    (h2 : x^2 = 1) (h4 : x ∈ D L 4) (h5 : D L 5 = ⊥)
    (g : I → L) (hgen : Subgroup.closure (Set.range g) = ⊤)
    {n : ℕ} {t : ℝ} (hg : Good (Fil G) n t) (hl : Good (Fil L) n t) :
    t * mass (row G I) (productRows f a.M (cycles g)) n t ≤
      ((Fintype.card I : ℝ)*t - 1 + (1 + if x = 1 then 0 else t^12) /
        mass (Fil L) ⊤ n t) * mass (Fil G) a.M n t := by
  letI := hw.normal
  obtain ⟨u,Y,hu,hy,hy'⟩ := compressed g hL hgen hl h2 h4 h5
  obtain ⟨c,hc⟩ := Block.exists_fits hL (le_top : Subgroup.zpowers x ≤ ⊤)
  obtain ⟨b,hb⟩ := Block.exists_fits hG hw.le
  obtain ⟨d,hd⟩ := Block.exists_fits hG (le_top : T ⊔ f.range ≤ ⊤)
  have hc' := hf.whole hw hc he
  have hm : mass (Fil G) a.M n t = t^a.maxWt * (b.join d).cost t * c.cost t :=
    ha.split_cost hG hg hb hc' hd
  have hp : mass (Fil L) ⊤ n t = u.cost t * c.cost t := by
    rw [←pool_top,(hu.join hc).mass_pool hL hl,Block.cost_join]
  have hx : f x ∈ T := show x ∈ T.comap f by rw [he]; exact Subgroup.mem_zpowers _
  have hs := ha.reduce f g hG hb hc' hd hw.norm
    (fun z => ⟨_,c.push_mon f z⟩) hx hy
  rw [hm]
  exact cost_algebra hg.pos (mul_pos (pow_pos hg.pos _) ((b.join d).cost_pos hg.pos))
    (u.cost_pos hg.pos) (c.cost_pos hg.pos)
    (((hg.vec I).mono hs).trans (productRows_mass f hg hl a (b.join d) Y)) hy' hp

end UnitDistance.MixedTower.Selective
