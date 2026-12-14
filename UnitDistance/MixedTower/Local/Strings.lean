module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Finite strings of generators under a group endomorphism
-/

noncomputable section

namespace UnitDistance.MixedTower.Local
namespace Strings

variable {B C : Type} [CommGroup B] [CommGroup C]

/-- A finite block of iterates of an endomorphism. -/
def block (d : B →* B) (x : B) : ℕ → Subgroup B
  | 0 => ⊥
  | n+1 => Subgroup.zpowers x ⊔ block d (d x) n

variable (d : B →* B) (x : B) (n m : ℕ)

theorem block_le (H : Subgroup B) :
    block d x n ≤ H ↔ ∀ i < n, d^[i] x ∈ H := by
  induction n generalizing x with
  | zero => simp [block]
  | succ n ih =>
    rw [block, sup_le_iff, Subgroup.zpowers_le, ih]
    constructor
    · rintro ⟨h,ht⟩ (_|i) hi
      · exact h
      · rw [Function.iterate_succ_apply]
        exact ht _ (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact h _ (by omega)⟩

theorem mem_block {i : ℕ} (hi : i < n) : d^[i] x ∈ block d x n :=
  (block_le d x n _).mp le_rfl _ hi

theorem map_zpowers (f : B →* C) :
    (Subgroup.zpowers x).map f = Subgroup.zpowers (f x) := by
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
    exact Subgroup.mem_zpowers _
  · rw [Subgroup.zpowers_le]
    exact ⟨x,Subgroup.mem_zpowers _,rfl⟩

theorem block_map (f : B →* C) (e : C →* C) (he : ∀ x, f (d x) = e (f x)) :
    (block d x n).map f = block e (f x) n := by
  induction n generalizing x with
  | zero => simp [block]
  | succ n ih => rw [block, Subgroup.map_sup, map_zpowers, ih, he, block]

theorem block_add :
    block d x (n+m) = block d x n ⊔ block d (d^[n] x) m := by
  induction n generalizing x with
  | zero => simp [block]
  | succ n ih =>
    rw [Nat.succ_add, block, ih, show block d x (n+1) = Subgroup.zpowers x ⊔ block d (d x) n from rfl, sup_assoc, Function.iterate_succ_apply]

theorem block_cycle {H : Subgroup B} (hl : block d x n ≤ H)
    (he : d^[n] x ∈ H) : block d x n ≤ H.comap d := by
  rw [block_le]
  intro i hi
  change d (d^[i] x) ∈ H
  rw [← Function.iterate_succ_apply' d]
  exact (show i.succ < n ∨ i.succ = n by omega).elim
    (fun h => hl (mem_block _ _ _ h)) fun h => by rw [h]; exact he

theorem block_nil (h : d^[n] x = 1) :
    block d x (n+m) = block d x n := by
  rw [block_add, sup_eq_left, h, block_le]
  intro i _
  rw [Function.iterate_fixed (map_one d)]
  exact Subgroup.one_mem _

theorem iter_pow (k : ℕ) : d^[n] (x^k) = (d^[n] x)^k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_pow]

section
variable [Finite B]

theorem sup_card (H J : Subgroup B) :
    Nat.card ↥(H ⊔ J) ≤ Nat.card H * Nat.card J := by
  have h := H.relIndex_mul_card (H ⊔ J)
  rw [inf_eq_left.mpr le_sup_left, Subgroup.relIndex_sup_left] at h
  rw [← h, mul_comm]
  apply Nat.mul_le_mul_left
  exact (Nat.le_mul_of_pos_right _ (Nat.card_pos (α := ↥(H ⊓ J)))).trans_eq
    (H.relIndex_mul_card J)

theorem zpowers_card {k : ℕ} (hk : 0 < k) (h : x^k = 1) :
    Nat.card (Subgroup.zpowers x) ≤ k := by
  let : Fintype B := Fintype.ofFinite B
  classical
  rw [Nat.card_eq_fintype_card]
  exact card_zpowers_le _ hk.ne' h

theorem block_card {k : ℕ} (hk : 0 < k) (h : x^k = 1) :
    Nat.card (block d x n) ≤ k^n := by
  induction n generalizing x with
  | zero => simp [block]
  | succ n ih =>
    rw [block, pow_succ']
    exact (sup_card _ _).trans (Nat.mul_le_mul (zpowers_card _ hk h)
      (ih _ (by rw [← map_pow, h, map_one])))

end

variable (φ : B →* B)

/-- The difference operator corresponding to a Frobenius action. -/
def delta : B →* B := φ / MonoidHom.id B

theorem delta_apply : delta φ x = φ x / x := rfl

private theorem twice (e σ : B →* B) (h : ∀ x, x^4 = (1:B))
    (hc : ∀ x, d (e x) = e (d x)) (hs : ∀ x, σ x = x * e x ^ 2 * d x) :
    σ (σ x) = x * d x ^ 2 * d (d x) := by
  rw [hs x, map_mul, map_mul, map_pow, hs x, hs (e x), hs (d x), hc,
    mul_pow, mul_pow, ← pow_mul, h, mul_one]
  calc
    _ = x * d x ^ 2 * d (d x) * ((e x)^2)^2 * ((e (d x))^2)^2 := by
      simp only [pow_two]
      ac_rfl
    _ = _ := by rw [← pow_mul, ← pow_mul, h, h, mul_one, mul_one]

theorem action_sq :
    φ (φ x) = x * delta φ x ^ 2 * delta φ (delta φ x) := by
  have h (y : B) : φ y = delta φ y * y := (div_mul_cancel _ _).symm
  rw [h x, map_mul, h (delta φ x), h x, pow_two]
  ac_rfl

theorem action_four (h : ∀ x, x^4 = (1:B)) :
    φ^[4] x = x * delta φ (delta φ x) ^ 2 * (delta φ)^[4] x :=
  twice ((delta φ).comp (delta φ)) x (delta φ) (φ.comp φ) h (fun _ => rfl)
    (fun y => action_sq y φ)

theorem action_eight (h : ∀ x, x^4 = (1:B)) :
    φ^[8] x = x * ((delta φ)^[4] x) ^ 2 * (delta φ)^[8] x := by
  let e := (delta φ).comp (delta φ)
  let ψ := φ.comp φ
  exact twice (e.comp e) x e (ψ.comp ψ) h (fun _ => rfl)
    (fun y => action_four y φ h)

theorem delta_eight (h : ∀ x, x^4 = (1:B)) (hφ : φ^[8] x = x) :
    (delta φ)^[8] x = ((delta φ)^[4] x)^2 := by
  rw [action_eight x φ h, mul_assoc, mul_eq_left] at hφ
  apply mul_left_cancel (a := ((delta φ)^[4] x)^2)
  rw [hφ, ← pow_two, ← pow_mul]
  exact (h _).symm

theorem norm_short (h : ∀ x, x^4 = (1:B))
    (ht : ∀ x, (delta φ)^[4] x = 1)
    (hs : ∀ x, (delta φ (delta φ x))^2 = 1) :
    φ^[4] x = x ∧ (x * φ x * φ (φ x) * φ (φ (φ x)))^2 = 1 := by
  have hp (y : B) : φ (φ y)^2 = y^2 := by
    rw [action_sq, mul_pow, mul_pow, ← pow_mul, h, hs, mul_one, mul_one]
  constructor
  · rw [action_four x φ h, ht, hs, mul_one, mul_one]
  · rw [mul_pow, mul_pow, mul_pow, hp, hp]
    calc
      _ = (x^2)^2 * ((φ x)^2)^2 := by simp only [pow_two]; ac_rfl
      _ = _ := by rw [← pow_mul, ← pow_mul, h, h, one_mul]

end Strings

end UnitDistance.MixedTower.Local

