module

public import UnitDistance.MixedTower.Local.Strings

@[expose] public section

/-!
# The Frobenius module and its two quotients

The sizes of the graded Artin images determine the module once we know
normal generation. In particular, no normal-basis choices are needed.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local
open Strings

/-- An octic Frobenius module at the fourth-power level. -/
structure Regular (B : Type) [CommGroup B] where
  φ : B →* B
  a : B
  b : B
  c : B
  card : Nat.card B = 33554432
  exp : ∀ x : B, x^4 = 1
  b2 : b^2 = 1
  c2 : c^2 = 1
  fixed : φ c = c
  cyclic : ∀ x, φ^[8] x = x
  gen : ∀ H : Subgroup B, a ∈ H → b ∈ H → c ∈ H → H ≤ H.comap φ → H = ⊤

namespace Regular
variable {B : Type} [CommGroup B] (R : Regular B)
local notation "δ" => delta R.φ

theorem da : δ^[8] R.a = (δ^[4] R.a)^2 :=
  delta_eight _ R.φ R.exp (R.cyclic _)

theorem db : δ^[8] R.b = 1 := by
  rw [delta_eight _ R.φ R.exp (R.cyclic _), ← iter_pow, R.b2,
    Function.iterate_fixed (map_one _)]

theorem dc : δ R.c = 1 := by rw [delta_apply,R.fixed,div_self']

theorem generate :
    block δ R.a 8 ⊔ block δ R.b 8 ⊔ Subgroup.zpowers R.c = ⊤ := by
  let H := block δ R.a 8 ⊔ block δ R.b 8 ⊔ Subgroup.zpowers R.c
  have ha : block δ R.a 8 ≤ H := le_sup_left.trans le_sup_left
  have hb : block δ R.b 8 ≤ H := le_sup_right.trans le_sup_left
  have hc : Subgroup.zpowers R.c ≤ H := le_sup_right
  have h : H ≤ H.comap δ := by
    refine sup_le (sup_le (block_cycle _ _ _ ha ?_) (block_cycle _ _ _ hb ?_)) ?_
    · rw [R.da]
      exact H.pow_mem (ha (mem_block _ _ _ (by decide : 4 < 8))) _
    · rw [R.db]
      exact H.one_mem
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap, R.dc]
      exact H.one_mem
  refine R.gen H (ha (mem_block _ _ _ (by decide : 0 < 8)))
    (hb (mem_block _ _ _ (by decide : 0 < 8))) (hc (Subgroup.mem_zpowers _)) ?_
  intro x hx
  change R.φ x ∈ H
  rw [← div_mul_cancel (R.φ x) x]
  exact H.mul_mem (h hx) hx

def third := block δ R.b 8 ⊔ Subgroup.zpowers R.c
def second := block δ (R.a^2) 8 ⊔ R.third
def fourth := Subgroup.zpowers R.c

/-- Inertia relations to kill, with the central choice encoded by s = 1 or 2. -/
def tail (s : ℕ) : Subgroup B :=
  block δ (δ^[4] R.a) 4 ⊔ block δ ((δ^[s] R.a)^2) (4-s) ⊔ block δ (δ^[2] R.b) 6

variable {s : ℕ}

theorem tail_a : block δ (δ^[4] R.a) 4 ≤ R.tail s := le_sup_left.trans le_sup_left
theorem tail_sq : block δ ((δ^[s] R.a)^2) (4-s) ≤ R.tail s :=
  le_sup_right.trans le_sup_left
theorem tail_b : block δ (δ^[2] R.b) 6 ≤ R.tail s := le_sup_right

theorem tail_stable (hs : s ≤ 2) :
    R.tail s ≤ (R.tail s).comap δ := by
  have ha : (δ^[4] R.a)^2 ∈ R.tail s :=
    (R.tail s).pow_mem (R.tail_a (mem_block _ _ _ (by decide : 0 < 4))) _
  refine sup_le (sup_le (block_cycle _ _ _ R.tail_a ?_)
    (block_cycle _ _ _ R.tail_sq ?_)) (block_cycle _ _ _ R.tail_b ?_)
  · change δ^[8] R.a ∈ R.tail s
    rwa [R.da]
  · rw [iter_pow, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : s ≤ 4)]
    exact ha
  · change δ^[8] R.b ∈ R.tail s
    rw [R.db]
    exact (R.tail s).one_mem

theorem tail_card (s : ℕ) :
    Nat.card (R.tail s) ≤ 4^4 * 2^(4-s) * 2^6 := by
  let : Finite B := Nat.finite_of_card_ne_zero (R.card.trans_ne (by decide))
  apply (sup_card _ _).trans
  apply Nat.mul_le_mul
  · apply (sup_card _ _).trans
    apply Nat.mul_le_mul
    · exact block_card _ _ _ (by decide) (R.exp _)
    · exact block_card _ _ _ (by decide) (by rw [← pow_mul]; exact R.exp _)
  · exact block_card _ _ _ (by decide) (by rw [← iter_pow, R.b2,
      Function.iterate_fixed (map_one _)])

theorem mapped_block_card {C : Type} [CommGroup C] [Finite C]
    (d : B →* B) (x : B) (n : ℕ) (g : B →* C) {k : ℕ} (hk : 0 < k)
    (h : ∀ i < n, g (d^[i] x)^k = 1) :
    Nat.card ((block d x n).map g) ≤ k^n := by
  induction n generalizing x with
  | zero => simp [block]
  | succ n ih =>
    rw [block, Subgroup.map_sup, map_zpowers, pow_succ']
    apply (sup_card _ _).trans
    exact Nat.mul_le_mul (zpowers_card _ hk (h 0 (by omega)))
      (ih _ fun i hi => by rw [← Function.iterate_succ_apply]; exact h _ (by omega))

theorem mapped_gen {C : Type} [CommGroup C] (q : B →* C) (hq : Function.Surjective q) :
    (block δ R.a 8).map q ⊔ (block δ R.b 8).map q ⊔ Subgroup.zpowers (q R.c) = ⊤ := by
  rw [← map_zpowers, ← Subgroup.map_sup, ← Subgroup.map_sup, R.generate,
    Subgroup.map_top, MonoidHom.range_eq_top_of_surjective _ hq]

theorem second_card : 131072 ≤ Nat.card R.second := by
  let : Finite B := Nat.finite_of_card_ne_zero (R.card.trans_ne (by decide))
  let q := QuotientGroup.mk' R.second
  have h : (block δ R.a 8).map q = ⊤ := by
    have hg := R.mapped_gen q (QuotientGroup.mk'_surjective _)
    have hle : (block δ R.b 8).map q ⊔ Subgroup.zpowers (q R.c) ≤ ⊥ := by
      rw [← map_zpowers, ← Subgroup.map_sup, Subgroup.map_le_iff_le_comap,
        show Subgroup.comap q ⊥ = R.second from QuotientGroup.ker_mk' _]
      exact le_sup_right
    rwa [sup_assoc, bot_unique hle, sup_bot_eq] at hg
  have hi : R.second.index ≤ 2^8 := by
    rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← h]
    apply mapped_block_card _ _ _ _ (by decide)
    intro i hi
    rw [← map_pow, ← iter_pow]
    exact (QuotientGroup.eq_one_iff _).mpr
      ((show block δ (R.a^2) 8 ≤ R.second from le_sup_left) (mem_block _ _ _ hi))
  have hc := R.second.card_mul_index
  rw [R.card] at hc
  have hh := Nat.mul_le_mul_left (Nat.card R.second) hi
  rw [hc] at hh
  omega

theorem third_card : 512 ≤ Nat.card R.third := by
  let : Finite B := Nat.finite_of_card_ne_zero (R.card.trans_ne (by decide))
  have h := R.generate
  rw [sup_assoc] at h
  have ht := sup_card (block δ R.a 8) R.third
  have e : block δ R.a 8 ⊔ R.third = ⊤ := h
  rw [e, Subgroup.card_top, R.card] at ht
  have hh := ht.trans (Nat.mul_le_mul_right _ (block_card δ R.a 8 (by decide : 0 < 4)
    (R.exp _)))
  omega

theorem fourth_card : 2 ≤ Nat.card R.fourth := by
  let : Finite B := Nat.finite_of_card_ne_zero (R.card.trans_ne (by decide))
  have ht := sup_card (block δ R.b 8) R.fourth
  have hh := R.third_card.trans (ht.trans (Nat.mul_le_mul_right _
    (block_card δ R.b 8 (by decide : 0 < 2) R.b2)))
  omega

end Regular

end UnitDistance.MixedTower.Local

