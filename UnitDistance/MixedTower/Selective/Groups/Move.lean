module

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

namespace Block

variable {U N T H : Subgroup G} {a b c d : Block G} [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.core_part (ha : a.Fits ⊥ N) (hb : b.Fits N T)
    (hc : c.Fits T H) (hd : d.Fits H U) :
    a.core (b.join d) ≤ a.part U := by
  rw [ha.part_span hG (hb.exchange hc hd)]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨(b.join d).pair c (i,fun _ => false),
    by simp only [rel,mon_pair,mon_zero,mul_one]⟩

include hG in
theorem Fits.part_fix (ha : a.Fits ⊥ N) (hu : U ≤ Subgroup.normalizer N)
    {x : G} (hx : x ∈ N) {y : R G} (hy : y ∈ a.part U) :
    y * delta K x = y := by
  obtain ⟨v,hv,rfl⟩ := a.mem_part.mp hy
  rw [←ha.comm_pool hG hu hv,mul_assoc,ha.fix hG hx]

end Block

variable {I L : Type} [Fintype I] [Group L] (f : L →* G) (r : G) (g : I → L)

def move : L →* G := (MulAut.conj r).toMonoidHom.comp f

theorem move_mul (s : L) : move f r s * r = r * f s := by simp [move,mul_assoc]

theorem turn (v : I → R L) (x : L)
    (hv : foxMap K L g v = letter x) (hx : ∀ y : L, y*x = x*y)
    (hgen : Subgroup.closure (Set.range g) = ⊤) (y : R G)
    (hy : y * delta K (f x) = y) (s : L) :
    ∃ w ∈ cycles g, act f y (letter s • v) = act f y w := by
  obtain ⟨u,_,hu⟩ := lift_boundary g hgen (n := 0) (Octic.Short.letter_one s)
  refine ⟨letter s • v - letter x • u,?_,?_⟩
  · rw [mem_cycles,map_sub,boundary_smul,boundary_smul,hv,hu]
    have he : delta K s * delta K x = delta K x * delta K s := by rw [delta_mul,hx,delta_mul]
    unfold letter
    noncomm_ring [he]
  · rw [map_sub,←act_letter f y x,show y * letter (f x) = 0 by
      rw [letter,mul_sub,hy,mul_one,sub_self]]
    have he : act f 0 u = 0 := map_zero (coeff f u)
    rw [he,sub_zero]

variable {N T U : Subgroup G} {a b c d : Block G} [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem moving_span (ha : a.Fits ⊥ N) (hb : b.Fits N T)
    (hc : c.Fits T (T ⊔ (D L 2).map (move f r)))
    (hd : d.Fits (T ⊔ (D L 2).map (move f r)) U)
    (hc' : ∀ k, ∃ u, c.mon k = induced K L (move f r) u)
    (hu : U ≤ Subgroup.normalizer N) {x : L} (hn : move f r x ∈ N)
    (v : I → R L) (hv : foxMap K L g v = letter x) (hx : ∀ y : L, y*x = x*y)
    (hgen : Subgroup.closure (Set.range g) = ⊤)
    (Z : Submodule K (I → R G))
    (hz : productRows f a.M (cycles g) ≤ Z)
    (hz' : ∀ m ∈ a.core (b.join d), act f (m * delta K r) v ∈ Z) :
    ∀ m ∈ a.part U, act f (m * delta K r) v ∈ Z := by
  let Q := (coeff f v).comp (Octic.Short.rightMul (delta K r))
  intro m hm
  change m ∈ Z.comap Q
  refine ha.expand hG hb hc hd _ ?_ hm
  intro y hy k
  obtain ⟨u,hk⟩ := hc' k
  rw [hk]
  have eu : u ∈ Submodule.span K (Set.range (delta K (G := L))) := by rw [span_delta]; trivial
  clear hk
  induction eu using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨s,rfl⟩ := h
    have he : y * delta K r * delta K (f x) = y * delta K r := by
      rw [mul_assoc,delta_mul,←move_mul,←delta_mul,←mul_assoc,
        ha.part_fix hG hu hn (ha.core_part hG hb hc hd hy)]
    obtain ⟨w,hw,hw'⟩ := turn f g v x hv hx hgen _ he s
    have hm' := hz (productRows_mem f (a.right_M (a.core_le _ hy) (delta K r)) hw)
    change act f (y * induced K L (move f r) (delta K s) * delta K r) v ∈ Z
    rw [induced_delta,mul_assoc,delta_mul,move_mul,←delta_mul,←mul_assoc,
      show y * delta K r * delta K (f s) =
        y * delta K r * letter (f s) + y * delta K r by simp [letter,mul_sub],
      act_add,act_letter,hw']
    exact Z.add_mem hm' (hz' y hy)
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    rw [map_add,mul_add]
    exact Submodule.add_mem _ h₁ h₂
  | smul t _ _ h =>
    rw [map_smul,mul_smul_comm]
    exact Submodule.smul_mem _ _ h

end UnitDistance.MixedTower.Selective
