module

public import UnitDistance.MixedTower.Local.Small
public import UnitDistance.MixedTower.Local.QuaternionPower

@[expose] public section

/-!
# Vanishing of the octic norm on the two smaller modules
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open Strings Quaternion

variable {A M G : Type} [CommGroup A] [CommGroup M] [Group G]
    {U : ℕ → Subgroup A} {φ : A →* A} {a b c : A} {s : ℕ}
    {q : A →* M} {ψ : M →* M} (S : Small U φ a b c s q ψ)
include S

theorem Small.norm (x : A) :
    let y := x * φ x
    let v := y * φ (φ y)
    q (v * φ^[4] v) = 1 := by
  intro y v
  have h4 (u : A) : q (φ^[4] u) = q u := by
    change q (φ (φ (φ (φ u)))) = _
    rw [S.act,S.act,S.act,S.act]
    exact (norm_short (q u) ψ S.four S.fourth S.sq).1
  rw [map_mul,h4,← pow_two]
  have h := (norm_short (q x) ψ S.four S.fourth S.sq).2
  unfold v y
  simp only [map_mul,S.act,mul_assoc]
  simpa only [mul_assoc] using h

theorem Small.lift_power (j : A →* G) (hj : Function.Injective j) (w : G) (hw : w^8 = 1)
    (hφ : ∀ u, w * j u = j (φ u) * w) (x y : A) (hy : j y = (j x * w)^8) :
    q y = 1 := by
  let u := x * φ x
  let v := u * φ (φ u)
  have h4 : (j x * w)^4 = j v * w^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,twist_square j w φ hφ,pow_mul w]
    exact twist_square j (w^2) (φ.comp φ) (twist_power j w φ hφ 2) u
  have h8 : (j x * w)^8 = j (v * φ^[4] v) := by
    let t := φ.comp φ
    rw [show 8 = 4*2 from rfl,pow_mul,h4,
      twist_square j (w^4) (t.comp t) (twist_power j w φ hφ 4),
      ← pow_mul w,hw,mul_one]
    rfl
  rw [hj (hy.trans h8)]
  exact S.norm x

end UnitDistance.MixedTower.Local

