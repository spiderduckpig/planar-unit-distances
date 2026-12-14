module

public import UnitDistance.MixedTower.Selective.Groups.Stage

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

def τ : ℝ := 399/2000

theorem τ_pos : 0 < τ := by norm_num [τ]

theorem τ_le : τ ≤ 1 := by norm_num [τ]

def Q : ℝ := (1+τ)^4*(1+τ^2)^4*(1+τ^3)^2*(1+τ^4)^3

def penalty : ℝ := τ^12/Q + τ^4*(1+τ^4)/((1+τ)^6*Q)

theorem Q_pos : 0 < Q := by have := τ_pos; unfold Q; positivity

theorem Q_small : Q < (1+τ)^5 := by norm_num [Q,τ]

def price (j : Index) : ℝ := cost j τ + if flag j then penalty else 0

theorem price_negative :
    1 - 11*τ + ∑ j, price j - τ^2 * (1-(τ/(1+τ))^4) < 0 := by
  have he : (∑ j : Index, if flag j then penalty else 0) = 2 * penalty := by
    rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
    simp [flag,Fin.sum_univ_succ,quaternion]
    ring
  have hn : coefficient τ + 2 * penalty < 0 := by
    rw [coefficient_eq τ τ_pos.le]
    norm_num [dyadic,penalty,Q,τ]
  unfold coefficient at hn
  unfold price
  rw [Finset.sum_add_distrib,he]
  linarith

def P (j : Index) : ℝ := Polynomial.eval₂ (Nat.castRingHom ℝ) τ (series j)

theorem P_Q (j : Index) (hj : flag j = true) : P j = Q := by
  rcases j with i|j
  · change P (dy i) = _
    change quaternion i = true at hj
    rw [P,series_dyadic,hj,ite_eq_left rfl,Q]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    ring
  · contradiction

namespace Stage
variable {A : Dyadics} (s : Stage A G) [Finite G]

include s

theorem local_good (j : Index) : Good (Fil (LocalGroup A j)) (Nat.card G) τ :=
  Good.base (localIsTwo A j) (Nat.card_le_card_of_injective _ (s.strict j).inj) τ_pos τ_le

theorem base_good : Good (Fil G) (Nat.card G) τ :=
  Good.base s.two le_rfl τ_pos τ_le

theorem local_mass (j : Index) :
    mass (Fil (LocalGroup A j)) ⊤ (Nat.card G) τ = P j := by
  obtain ⟨B⟩ := s.detected j
  have he : hilbertPolynomial (LocalGroup A j) = series j := B.hilbert (localIsTwo A j)
  have hl := Good.base (localIsTwo A j) le_rfl τ_pos τ_le
  rw [hl.extend _ _ (Nat.card_le_card_of_injective _ (s.strict j).inj),P,←he,
    hilbertPolynomial_eval,mass]
  congr 1
  exact funext fun n => top_inf_eq _

end Stage
end UnitDistance.MixedTower.Selective
