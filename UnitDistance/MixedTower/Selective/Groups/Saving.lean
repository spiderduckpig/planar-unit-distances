module

public import UnitDistance.MixedTower.Selective.Groups.Share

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

open Octic.Short

namespace Share
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [Finite G] {S : Subgroup G} {b : Block G}
variable {N : ℕ} {t : ℝ} {F : ℕ → Submodule K V}

theorem saving (hg : Good (Fil G) N t) (hF : Good F N t)
    (hb : b.Fits ⊥ S) (hs : S ≤ D G 2) (s : Four G)
    (f : R G →ₗ[K] V) (Z : Submodule K V)
    (hmem : ∀ n, (b.M ⊓ Fil G n).map f ≤ Z ⊓ F (n+1))
    (hdet : ∀ n, Fil G n ⊓ (F (n+2)).comap f ≤ s.common.sub n) :
    t * (1 - (t/(1+t))^4) * mass (Fil G) b.M N t ≤ mass F Z N t := by
  let E := gr b.M
  let B := common s E
  let d := fun n => rd (Z ⊓ F n) - rd (Z ⊓ F (n+1))
  have he (n : ℕ) : E.dim n - B.dim n ≤ d (n+1) := by
    have h₁ : rd ((b.M ⊓ Fil G n).map f ⊔ F (n+2)) - rd (F (n+2)) ≤
        rd (Z ⊓ F (n+1) ⊔ F (n+2)) - rd (F (n+2)) :=
      sub_le_sub (rd_mono (sup_le_sup_right (hmem n) _)) le_rfl
    rw [rd_relative] at h₁
    have h₂ : rd ((b.M ⊓ Fil G n ⊓ (F (n+2)).comap f) ⊔ Fil G (n+1)) ≤ rd (B.sub n) := by
      apply rd_mono
      rw [show B = common s E by rfl,common_sub]
      refine sup_le (le_inf (inf_le_left.trans le_sup_left) ?_) (le_inf (E.lo n) (s.common.lo n))
      exact (inf_le_inf_right _ inf_le_right).trans (hdet n)
    have h₃ := rd_sup (Z ⊓ F (n+1)) (F (n+2))
    rw [inf_assoc,inf_eq_right.mpr (hF.anti (Nat.le_succ (n+1)))] at h₃
    have h₄ := rd_sup (b.M ⊓ Fil G n) (Fil G (n+1))
    have h₅ := rd_sup (b.M ⊓ Fil G n ⊓ (F (n+2)).comap f) (Fil G (n+1))
    have h₆ := rd_mono (inf_le_inf_right (Fil G (n+1))
      (inf_le_left : b.M ⊓ Fil G n ⊓ (F (n+2)).comap f ≤ b.M ⊓ Fil G n))
    change rd (b.M ⊓ Fil G n ⊔ Fil G (n+1)) - rd (Fil G (n+1)) - (rd (B.sub n) - rd (Fil G (n+1))) ≤ d (n+1)
    unfold d
    linarith
  have hd (n : ℕ) (hn : N ≤ n) : d n = 0 := by
    unfold d
    rw [hF.ends hn,hF.ends (by omega : N ≤ n+1),sub_self]
  have hd' (n : ℕ) : 0 ≤ d n := sub_nonneg.mpr (rd_mono
    (inf_le_inf_left _ (hF.anti (Nat.le_succ n))))
  have ht := series_shift_lower N t hg.pos.le 1 hd hd' (b := fun n => E.dim n - B.dim n) he
  rw [series_sub,pow_one] at ht
  have hi : B.H N t ≤ (t/(1+t))^4 * E.H N t := bound s E
    (fun i => stable _ hs hb) hg
  have hm : E.H N t = mass (Fil G) b.M N t := gr_H _ _ _
  rw [←hm,mul_assoc,sub_mul,one_mul]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hi) hg.pos.le).trans ht

end Share
end UnitDistance.MixedTower.Selective
