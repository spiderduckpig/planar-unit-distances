module

public import UnitDistance.MixedTower.Groups.Probes

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

namespace Binary

/-- Seven quadratic readings suffice to detect all surviving squares. -/
def witnesses : List ℕ := [
  0x84cc68f505a0d00581a01201401000,0xadcde0510e00cc0800501e01801801,
  0x674b405d02e0e80e00100a01400801,0xfa8f10650da0a80781301401800001,
  0x298e08c90c00540081400a00001800,0x964628fa0d40080c01101200801800,
  0x8bc8a80206e0c00080e00a00401001]

set_option maxRecDepth 20000
set_option maxHeartbeats 40000000

theorem witnesses_good : witnesses.all test2 = true := by decide +kernel

def caught (n : ℕ) : Bool :=
  witnesses.any fun z => decide (pair2 z (ten 11 11 n n) = 1)

theorem coverage : ∀ i : Fin 32, ∀ j : Fin 64,
    squareTest (64*i.val + j.val) → caught (64*i.val + j.val) := by
  decide +kernel

theorem survives {n : ℕ} (h : squareTest n) :
    ∃ z, test2 z = true ∧ dot2 z (t11 (bits n) (bits n)) = 1 := by
  have hn : n < 2048 := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hc := coverage ⟨n/64, by omega⟩ ⟨n%64,by omega⟩
  change squareTest (64*(n/64)+n%64) → caught (64*(n/64)+n%64) at hc
  rw [Nat.div_add_mod] at hc
  obtain ⟨z,hz,he⟩ := List.any_eq_true.mp (hc h)
  refine ⟨z,List.all_eq_true.mp witnesses_good z hz,?_⟩
  change dot2 z (t11 (vec n) (vec n)) = 1
  rw [← ten11,dot2_read]
  exact of_decide_eq_true he

end Binary

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
include h

theorem square_ne_one {n : ℕ} (hs : squareTest n) (x : Test.Q A L)
    (hx : (Test.coord hn x).toAdd = bits n) : x ^ 2 ≠ 1 := by
  obtain ⟨x,rfl⟩ := Test.surj A L x
  obtain ⟨z,hz,h1⟩ := Binary.survives hs
  obtain ⟨p,hp⟩ := probe2 h hn z hz
  change x.a = _ at hx
  intro he
  have hh := hp (x^2)
  rw [map_pow,he,letter,delta_one,sub_self,map_zero,M.square,hx,h1] at hh
  exact zero_ne_one hh

theorem four_dvd_order {n : ℕ} (hs : squareTest n) (x : Test.Q A L)
    (hx : (Test.coord hn x).toAdd = bits n) : 4 ∣ orderOf x := by
  obtain ⟨k,hk⟩ := (Test.hp A L).exists_orderOf_eq_pow x
  have h2 : ¬ orderOf x ∣ 2 := fun e => square_ne_one h hn hs x hx
    (orderOf_dvd_iff_pow_eq_one.mp e)
  rw [hk] at h2 ⊢
  have hk' : 2 ≤ k := by
    by_contra! he
    interval_cases k <;> exact h2 (by decide)
  exact pow_dvd_pow 2 hk'

theorem frobenius {H : Type} [Group H] (φ : H →* Test.Q A L) {n : ℕ}
    (hs : squareTest n) (x : H) (hx : (Test.coord hn (φ x)).toAdd = bits n) :
    4 ∣ orderOf x :=
  (four_dvd_order h hn hs (φ x) hx).trans (orderOf_map_dvd φ x)

end UnitDistance.MixedTower.Groups
