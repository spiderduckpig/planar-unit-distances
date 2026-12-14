module

public import UnitDistance.MixedTower.Local.Regular

@[expose] public section

/-!
# Quotienting a Frobenius module by the prescribed tail
-/

noncomputable section

namespace UnitDistance.MixedTower.Local
open Strings
namespace Regular
variable {B : Type} [CommGroup B] (R : Regular B)
local notation "δ" => delta R.φ

def cut (s : ℕ) := QuotientGroup.mk' (R.tail s)
variable {s : ℕ} (hs : s ≤ 2)

def diff (hs : s ≤ 2) : (B ⧸ R.tail s) →* (B ⧸ R.tail s) :=
  QuotientGroup.map _ _ δ (R.tail_stable hs)

theorem cut_delta (x : B) :
    R.cut s (δ x) = R.diff hs (R.cut s x) := rfl

theorem cut_surjective : Function.Surjective (R.cut s) := QuotientGroup.mk'_surjective _

theorem cut_ker : (R.cut s).ker = R.tail s := QuotientGroup.ker_mk' _

theorem cut_mem (x : B) : R.cut s x = 1 ↔ x ∈ R.tail s := QuotientGroup.eq_one_iff _

theorem cut_exp (x : B ⧸ R.tail s) : x^4 = 1 := by
  obtain ⟨x,rfl⟩ := R.cut_surjective x
  rw [← map_pow, R.exp, map_one]

local notation "D" => R.diff hs
local notation "q" => R.cut s

theorem cut_iter (x : B) (i : ℕ) : q (δ^[i] x) = D^[i] (q x) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      R.cut_delta hs, ih]

theorem cut_a : D^[4] (q R.a) = 1 := by
  rw [← R.cut_iter, R.cut_mem]
  exact R.tail_a (mem_block _ _ _ (by decide : 0 < 4))

theorem cut_asq : (D^[s] (q R.a))^2 = 1 := by
  rw [← R.cut_iter, ← map_pow, R.cut_mem]
  exact R.tail_sq (mem_block _ _ _ (by omega : 0 < 4-s))

theorem cut_b : D^[2] (q R.b) = 1 := by
  rw [← R.cut_iter, R.cut_mem]
  exact R.tail_b (mem_block _ _ _ (by decide : 0 < 6))

theorem cut_c : D (q R.c) = 1 := by
  rw [← R.cut_delta, R.dc, map_one]

theorem cut_third :
    R.third.map q = block D (q R.b) 2 ⊔ Subgroup.zpowers (q R.c) := by
  rw [third, Subgroup.map_sup, map_zpowers, block_map _ _ _ _ D (R.cut_delta hs),
    block_nil _ _ 2 6 (R.cut_b hs)]

theorem cut_second :
    R.second.map q = block D ((q R.a)^2) s ⊔ R.third.map q := by
  rw [second, Subgroup.map_sup, block_map _ _ _ _ D (R.cut_delta hs), map_pow]
  conv_lhs => lhs; arg 3; rw [show 8 = s+(8-s) by omega]
  rw [block_nil _ _ s _ (by rw [iter_pow, R.cut_asq hs])]

theorem cut_gen :
    block D (q R.a) 4 ⊔ R.third.map q = ⊤ := by
  have h := R.mapped_gen q R.cut_surjective
  rw [sup_assoc, block_map _ _ _ _ D (R.cut_delta hs),
    block_nil _ _ 4 4 (R.cut_a hs), ← map_zpowers, ← Subgroup.map_sup] at h
  exact h

include R in
theorem finite : Finite B := Nat.finite_of_card_ne_zero (R.card.trans_ne (by decide))

theorem cut_fourth_bound : Nat.card (R.fourth.map q) ≤ 2 := by
  let : Finite B := R.finite
  rw [fourth, map_zpowers]
  exact zpowers_card _ (by decide) (by rw [← map_pow, R.c2, map_one])

include hs

theorem cut_third_bound : Nat.card (R.third.map q) ≤ 8 := by
  let : Finite B := R.finite
  rw [R.cut_third hs]
  exact (sup_card _ _).trans (Nat.mul_le_mul (block_card _ _ _ (by decide : 0 < 2)
    (by rw [← map_pow, R.b2, map_one]))
      (zpowers_card _ (by decide : 0 < 2) (by rw [← map_pow, R.c2, map_one])))

theorem cut_second_bound : Nat.card (R.second.map q) ≤ 2^s * 8 := by
  let : Finite B := R.finite
  rw [R.cut_second hs]
  exact (sup_card _ _).trans (Nat.mul_le_mul (block_card _ _ _ (by decide : 0 < 2)
    (by rw [← pow_mul]; exact R.cut_exp _)) (R.cut_third_bound hs))

theorem cut_card : Nat.card (B ⧸ R.tail s) = 2^(7+s) := by
  let : Finite B := R.finite
  have hu : Nat.card (B ⧸ R.tail s) ≤ 4^s * 2^(4-s) * 8 := by
    rw [← Subgroup.card_top, ← R.cut_gen hs]
    apply (sup_card _ _).trans
    apply Nat.mul_le_mul _ (R.cut_third_bound hs)
    have he := block_add D (q R.a) s (4-s)
    rw [Nat.add_sub_of_le (by omega : s ≤ 4)] at he
    rw [he]
    exact (sup_card _ _).trans (Nat.mul_le_mul
      (block_card _ _ _ (by decide) (R.cut_exp _))
      (block_card _ _ _ (by decide) (R.cut_asq hs)))
  have hl := Nat.mul_le_mul_left ((R.tail s).index) (R.tail_card s)
  rw [Subgroup.index_mul_card, R.card, Subgroup.index_eq_card] at hl
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with h|h|h <;> subst s <;> omega

theorem cut_kill {C : Type} [CommGroup C] (f : (B ⧸ R.tail s) →* C) (e : C →* C)
    (h : ∀ x, f (D x) = e (f x)) (ha : f (q R.a) = 1) (hb : f (q R.b) = 1)
    (hc : f (q R.c) = 1) (x : B ⧸ R.tail s) : f x = 1 := by
  have hl : ⊤ ≤ f.ker := by
    rw [← R.cut_gen hs, R.cut_third hs, sup_le_iff, sup_le_iff, block_le, block_le,
      Subgroup.zpowers_le]
    have hi : ∀ n : ℕ, ∀ y, f y = 1 → f (D^[n] y) = 1 := by
      intro n y hy
      induction n with
      | zero => exact hy
      | succ n ih => rw [Function.iterate_succ_apply', h, ih, map_one]
    exact ⟨fun n _ => hi n _ ha,fun n _ => hi n _ hb,hc⟩
  exact hl (Subgroup.mem_top x)

theorem cut_nil (x : B ⧸ R.tail s) : D^[4] x = 1 := by
  let t := (D).comp D
  apply R.cut_kill hs (t.comp t) D (fun _ => rfl) (R.cut_a hs) _ _ x
  · change D (D (D^[2] (q R.b))) = 1
    rw [R.cut_b hs, map_one, map_one]
  · change D (D (D (D (q R.c)))) = 1
    rw [R.cut_c hs, map_one, map_one, map_one]

theorem cut_sq_nil (x : B ⧸ R.tail s) : D (D x)^2 = 1 := by
  let t := (powMonoidHom 2).comp ((D).comp D)
  apply R.cut_kill hs t D (fun y => (map_pow D (D (D y)) 2).symm) _ _ _ x
  · change (D^[2] (q R.a))^2 = 1
    have h := R.cut_asq hs
    have h' := congrArg (D^[2-s]) h
    rw [iter_pow, ← Function.iterate_add_apply, Nat.sub_add_cancel hs,
      Function.iterate_fixed (map_one _)] at h'
    exact h'
  · change (D^[2] (q R.b))^2 = 1
    rw [R.cut_b hs, one_pow]
  · change D (D (q R.c))^2 = 1
    rw [R.cut_c hs, map_one, one_pow]

def frob (hs : s ≤ 2) : (B ⧸ R.tail s) →* (B ⧸ R.tail s) :=
  R.diff hs * MonoidHom.id _

theorem frob_delta : delta (R.frob hs) = D := by
  ext x
  exact mul_div_cancel_right (D x) x

theorem cut_frob (x : B) : q (R.φ x) = R.frob hs (q x) := by
  change q (R.φ x) = D (q x) * q x
  rw [← R.cut_delta, ← map_mul, delta_apply, div_mul_cancel]

theorem frob_norm (x : B ⧸ R.tail s) :
    let f := R.frob hs
    f^[4] x = x ∧ (x * f x * f (f x) * f (f (f x)))^2 = 1 := by
  apply norm_short x (R.frob hs) R.cut_exp
  · rw [R.frob_delta hs]
    exact R.cut_nil hs
  · rw [R.frob_delta hs]
    exact R.cut_sq_nil hs

end Regular

end UnitDistance.MixedTower.Local

