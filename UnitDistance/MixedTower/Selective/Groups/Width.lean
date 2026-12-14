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
variable {U : Subgroup G} {a b : Block G} {t : ℝ}

theorem cost_one_le (b : Block G) (ht : 0 < t) : 1 ≤ b.cost t := by
  have h := Finset.single_le_sum (s := Finset.univ) (f := fun z => t ^ b.wt z)
    (fun _ _ => (pow_pos ht _).le) (Finset.mem_univ (fun _ => false))
  rwa [wt_zero,pow_zero] at h

theorem mon_bit (b : Block G) (i : Fin b.r) :
    b.mon (fun j => decide (j ∈ [i])) = letter (b.g i) := by
  unfold mon binaryMonomial
  rw [List.ofFn_eq_map,←filter_map_prod,←increasing_eq_filter_finRange [i] (by simp)]
  simp

variable [Finite G] (hG : IsPGroup 2 G)
include hG

theorem Fits.width (hb : b.Fits U ⊤) (hu : D G 2 ≤ U) (t : ℝ) :
    b.cost t = (1+t)^b.r := by
  obtain ⟨a,ha⟩ := exists_fits hG (bot_le : ⊥ ≤ U)
  have hw (i : Fin b.r) : b.w i = 1 := by
    have hi := b.pos i
    by_contra he
    have hmem := hu (dimensionSubgroup_antitone K G (by omega : 2 ≤ b.w i) (b.mem i))
    have hn := (ha.indep_rel hG hb).ne_zero (fun j => decide (j ∈ [i]))
    rw [rel,mon_bit,letter,mul_sub,ha.fix hG hmem,mul_one,sub_self] at hn
    contradiction
  rw [cost_product]
  simp [hw]

theorem Fits.width_bound {n : ℕ} (hg : Good (Fil G) n t) (hb : b.Fits U ⊤)
    (hu : D G 2 ≤ U) {r : ℕ} (hm : mass (Fil G) ⊤ n t < (1+t)^(r+1)) :
    b.r ≤ r := by
  obtain ⟨a,ha⟩ := exists_fits hG (bot_le : ⊥ ≤ U)
  rw [←pool_top,(ha.join hb).mass_pool hG hg,cost_join,hb.width hG hu] at hm
  by_contra! h
  have ht := hg.pos
  exact hm.not_ge ((pow_le_pow_right₀ (by linarith : 1 ≤ 1+t) h).trans
    (le_mul_of_one_le_left (by positivity) (a.cost_one_le ht)))

theorem Fits.part_ratio {n : ℕ} (hg : Good (Fil G) n t)
    {N : Subgroup G} (ha : a.Fits ⊥ N) (hnu : N ≤ U)
    (hu : D G 2 ≤ U) {r : ℕ} (hc : 2^r * Nat.card U = Nat.card G) :
    mass (Fil G) a.M n t = mass (Fil G) (a.part U) n t * (1+t)^r := by
  obtain ⟨b,hb⟩ := exists_fits hG hnu
  obtain ⟨c,hc'⟩ := exists_fits hG (le_top : U ≤ ⊤)
  have hr : c.r = r := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ))
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := U))
    rw [hc'.card,mul_comm _ (2^r),hc]
    simp
  rw [M,ha.mass_part hG hg (hb.join hc'),ha.mass_part hG hg hb,
    cost_join,hc'.width hG hu,hr,mul_assoc]

end Block
end UnitDistance.MixedTower.Selective
