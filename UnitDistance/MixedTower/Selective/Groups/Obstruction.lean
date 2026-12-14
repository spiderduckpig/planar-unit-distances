module

public import UnitDistance.MixedTower.Selective.Groups.Estimate

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open Groups.Blocks
open FilteredHilbert

variable {G : Type} [Group G]

namespace Stage
variable {A : Dyadics} (s : Stage A G) [Finite G]

theorem translate {a : Block G} {X : Family G} (hX : ∀ j, s.major a X j)
    {u : R G} (hu : u ∈ a.M) (j : Index) {v : Fin (arity j) → R G}
    (hv : v ∈ cycles (gen s.g s.w j)) :
    u • v ∈ X j := by
  have he : gen s.g s.w j = (fun i => s.f j (localGen A j i)) := funext (s.words j)
  rw [he] at hv
  exact hX j ((s.strict j).induce (localIsTwo A j) s.two _ hv a hu)

theorem obstruction (q : Labels s.g s.w) (r : Relation s.g s.w) (h : s.covers) : False := by
  obtain ⟨a,ha⟩ := Block.exists_fits s.two (bot_le : ⊥ ≤ s.S)
  obtain ⟨X,hX,hY,hfee⟩ := s.family a ha
  have htr (u : R G) (hu : u ∈ a.M) (j : Index) : u • r.row j ∈ X j :=
    s.translate hX hu j (((mem_succ s.g s.w 1 _).mp r.mem j).2)
  have hc := total_cost s.base_good ha
    (s.near.trans (dimensionSubgroup_antitone K G (by decide : 2 ≤ 4))) q r X htr
  have hl := ha.mass_loops s.g s.two s.base_good s.generate
  rw [show (Fintype.card Letters : ℝ) = 11 by norm_num [Letters]] at hl
  have hi := (s.base_good.vec Letters).mono (h a ha X hX hY)
  have hn := mul_neg_of_neg_of_pos price_negative (ha.mass_M_pos s.two s.base_good)
  have ht := τ_pos
  have hz : τ^a.maxWt ≤ (1 - 11*τ + ∑ j, price j - τ^2 * (1-(τ/(1+τ))^4)) *
      mass (Fil G) a.M (Nat.card G) τ := by
    unfold row at hl hc hfee
    linear_combination τ*hi + τ*hc + hfee - hl
  exact (hz.trans_lt hn).not_ge (pow_pos ht _).le

end Stage
end UnitDistance.MixedTower.Selective
