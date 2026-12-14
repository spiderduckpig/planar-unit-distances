module

public import UnitDistance.MixedTower.Selective.Groups.Action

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

/-! The normal ambient subgroup T contains the selected rotations.
Moving a rotation through a coset coefficient produces a left augmentation
factor in T. Repeatedly doing this terminates by nilpotence. -/

namespace Block
variable {I L : Type} [Fintype I] [Group L] (f : L →* G) (g : I → L)
variable {N T H : Subgroup G} [T.Normal] {a b c d : Block G}
variable [Finite G] (hG : IsPGroup 2 G)

include hG in
private theorem Fits.slide (ha : a.Fits ⊥ N) (ht : T ≤ Subgroup.normalizer N)
    {x : L} (hx : f x ∈ T) (v : I → R L)
    (Z : Submodule K (I → R G)) {p : R G}
    (h : ∀ s ∈ T, ∀ m ∈ a.M, act f (p * letter s * m) v ∈ Z)
    {m : R G} (hm : m ∈ a.M) : act f (p*m) (letter x • v) ∈ Z := by
  obtain ⟨u,rfl⟩ := a.mem_M.mp hm
  clear hm
  have hu : u ∈ Submodule.span K (Set.range (delta K (G := G))) := by rw [span_delta]; trivial
  rw [←act_letter]
  induction hu using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨s,rfl⟩ := h'
    have hs : s*f x*s⁻¹ ∈ T := Subgroup.Normal.conj_mem inferInstance _ hx _
    have he : delta K s * letter (f x) = letter (s*f x*s⁻¹) * delta K s := by
      simp [letter,mul_sub,sub_mul,mul_assoc]
    have hc : a.e * letter (s*f x*s⁻¹) = letter (s*f x*s⁻¹) * a.e :=
      (ha.comm_pool hG ht (pool.diff hs)).symm
    rw [mul_assoc,mul_assoc,he,←mul_assoc a.e,hc]
    simpa only [mul_assoc] using h _ hs _ (a.mul_mem_M (delta K s))
  | zero => simp [act]; exact Z.zero_mem
  | add _ _ _ _ h₁ h₂ =>
    rw [mul_add,mul_add,add_mul,act_add]
    exact Z.add_mem h₁ h₂
  | smul r _ _ h' =>
    rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc]
    exact show coeff f v (r • _) ∈ Z by rw [map_smul]; exact Z.smul_mem _ h'

include hG in
theorem Fits.reduce (ha : a.Fits ⊥ N) (hb : b.Fits N T)
    (hc : c.Fits T H) (hd : d.Fits H ⊤) (ht : T ≤ Subgroup.normalizer N)
    (hc' : ∀ k, ∃ u, c.mon k = induced K L f u)
    {x : L} (hx : f x ∈ T) {Y : Submodule K (I → R L)}
    (hy : (cycles g).map (scale I (letter x)) ⊔ Y = cycles g) :
    productRows f a.M (cycles g) ≤ productRows f (a.core (b.join d)) Y := by
  let Z := productRows f (a.core (b.join d)) Y
  let rec hi (n : ℕ) : ∀ p ∈ pool T, p ∈ Fil G n →
      ∀ m ∈ a.M, ∀ v ∈ cycles g, act f (p*m) v ∈ Z := by
    by_cases hn : Nat.card G ≤ n
    · intro p _ hp m _ v _
      rw [Fil,power_eq_bot_of_card_le G 2 hG n hn,Submodule.mem_bot] at hp
      subst p
      rw [zero_mul]
      exact show coeff f v 0 ∈ Z by rw [map_zero]; exact Z.zero_mem
    have ih := hi (n+1)
    intro p hp hp' m hm v hv
    let Q := (coeff f v).comp (LinearMap.mul K (R G) p)
    change m ∈ Z.comap Q
    refine ha.expand hG hb hc hd _ ?_ hm
    intro y hy' k
    change act f (p * (y * c.mon k)) v ∈ Z
    obtain ⟨u,hu⟩ := hc' k
    rw [hu,←mul_assoc,act_comp]
    have hv' := cycles_smul g u hv
    rw [←hy] at hv'
    obtain ⟨_,⟨w,hw,rfl⟩,z,hz,he⟩ := Submodule.mem_sup.mp hv'
    rw [←he,map_add]
    refine Z.add_mem ?_ (productRows_mem f (ha.core_left hG hb ht hp hy') hz)
    refine ha.slide f hG ht hx w Z ?_ (a.core_le _ hy')
    intro s hs m' hm'
    exact ih _ (pool.mul hp (pool.diff hs)) (mul_mem_add K G hp' (Octic.Short.letter_one _))
      _ hm' _ hw
  termination_by Nat.card G - n
  decreasing_by omega
  apply productRows_le f
  intro m hm v hv
  simpa using hi 0 1 pool.one (by simp [Fil]) m hm v hv

end Block
end UnitDistance.MixedTower.Selective
