module

public import UnitDistance.MixedTower.Sieve.Local

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

/-!
# Frobenius tests at small prime powers

A modular frame gives all eight signed frames. The strong tables use
21 rounds of squaring. The weaker nonsquare test uses 23 rounds for exponents
below eight million.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open UnitDistance.MixedTower.Sieve NumberField UnitDistance.NumberFieldAnalysis

namespace Checks

variable {R : Type} [CommRing R]

def power (x : R) (n : ℕ) : ℕ → R
  | 0 => 1
  | k+1 =>
    let y := power x (n / 2) k
    if n % 2 = 0 then y * y else y * y * x

theorem power_eq (x : R) (n k : ℕ) (h : n < 2^k) : power x n k = x^n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    simp [power,show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at h
    rw [power,ih (n/2) (by omega)]
    split
    · rw [← pow_add]; congr 1; omega
    · rw [← pow_add,← pow_succ]; congr 1; omega

abbrev Q (p : ℕ) (t : ℕ) := QuadraticAlgebra (ZMod p) (t : ZMod p) 0

def Test (q : ℕ) (i r u v : R) (n : ℕ) : Prop :=
  Groups.squareTest n = true ∧ ∀ j : Fin 11, power (rad j i r u v) (q / 2) 21 =
    if Groups.bits n j = 0 then 1 else -1

instance [DecidableEq R] (q : ℕ) (i r u v : R) (n : ℕ) : Decidable (Test q i r u v n) := by
  unfold Test
  infer_instance

def Signed (q : ℕ) (i r u v : R) (labels : Bool → Bool → Bool → ℕ) : Prop :=
  ∀ a b c : Bool, Test q (sgn a i) (sgn b r) (sgn c (if b then v else u))
    (sgn (a ^^ b ^^ c) (if b then u else v)) (labels a b c)

instance [DecidableEq R] (q : ℕ) (i r u v : R) (labels : Bool → Bool → Bool → ℕ) :
    Decidable (Signed q i r u v labels) := by
  unfold Signed
  infer_instance

def table (n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) : Bool → Bool → Bool → ℕ
  | false, false, false => n0
  | false, false, true => n1
  | false, true, false => n2
  | false, true, true => n3
  | true, false, false => n4
  | true, false, true => n5
  | true, true, false => n6
  | true, true, true => n7


variable {F : Type} [Field F] [Fintype F]

theorem square_eval_bound {k : ℕ} (f : R →+* F) (hc : ringChar F ≠ 2)
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q / 2 < 2^k)
    {x : R} {b : ZMod 2} (h : power x (q / 2) k = if b = 0 then 1 else -1) :
    f x ≠ 0 ∧ (IsSquare (f x) ↔ b = 0) := by
  have h2 : 2 ≤ q := hcard ▸ Fintype.one_lt_card
  rw [power_eq _ _ _ hq] at h
  have hp := congrArg f h
  rw [map_pow] at hp
  have hn : f x ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega)] at hp
    split at hp <;> simp at hp
  refine ⟨hn,?_⟩
  rw [FiniteField.isSquare_iff hc hn,hcard,hp]
  split
  · simp_all
  · rename_i h
    rw [map_neg,map_one]
    exact iff_of_false (fun he => Ring.two_ne_zero hc (by linear_combination -he)) h

theorem square_eval (f : R →+* F) (hc : ringChar F ≠ 2)
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q < 3500000)
    {x : R} {b : ZMod 2} (h : power x (q / 2) 21 = if b = 0 then 1 else -1) :
    f x ≠ 0 ∧ (IsSquare (f x) ↔ b = 0) :=
  square_eval_bound f hc hcard (by norm_num; omega) h

theorem not_square (f : R →+* F) (hc : ringChar F ≠ 2)
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q < 3500000)
    {x : R} (h : power x (q / 2) 21 = -1) : ¬ IsSquare (f x) := by
  have h' := square_eval f hc hcard hq (x := x) (b := 1) (by simpa using h)
  exact fun hs => one_ne_zero (h'.2.mp hs)

theorem not_square_gap (f : R →+* F) (hc : ringChar F ≠ 2)
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q < 16000000)
    {x : R} (h : power x (q / 2) 23 = -1) : ¬ IsSquare (f x) := by
  have h' := square_eval_bound (k := 23) f hc hcard (by norm_num; omega) (x := x) (b := 1) (by simpa using h)
  exact fun hs => one_ne_zero (h'.2.mp hs)

theorem signed_eval {p : ℕ} [CharP F p] (hp : 5 < p) (f : R →+* F)
    {q : ℕ} (hcard : Fintype.card F = q) (hq : q < 3500000)
    {i r u v : R} (h : Frame i r u v) {labels : Bool → Bool → Bool → ℕ}
    (ht : Signed q i r u v labels)
    {i' r' u' v' : F} (h' : Frame i' r' u' v') :
    ∃ n, Groups.squareTest n = true ∧ ∀ j, rad j i' r' u' v' ≠ 0 ∧
      (IsSquare (rad j i' r' u' v') ↔ Groups.bits n j = 0) := by
  obtain ⟨⟨a,b,c⟩,hi,hr,hu⟩ := frame_signs (h.map f) h'
  change i' = sgn a (f i) at hi
  change r' = sgn b (f r) at hr
  change u' = sgn c (if b then f v else f u) at hu
  have hv : v' = sgn (a ^^ b ^^ c) (if b then f u else f v) := by
    apply mul_left_cancel₀ (frame_nonzero hp h').2.2.1
    rw [h'.uv,hi,hr,hu]
    have hh := (h.map f).uv
    cases a <;> cases b <;> cases c <;> simp [sgn] <;> first
      | linear_combination hh
      | linear_combination -hh
  refine ⟨labels a b c,(ht a b c).1,fun j => ?_⟩
  have e := square_eval f (by rw [ringChar.eq F p]; omega) hcard hq ((ht a b c).2 j)
  rw [map_rad] at e
  rw [hi,hr,hu,hv]
  simpa only [sgn,apply_ite f,map_neg] using e

theorem qmap {p : ℕ} [Fact p.Prime] [CharP F p] (hp : 5 < p)
    (hcard : Fintype.card F = p^2) (t : ℕ) : Nonempty (Q p t →+* F) := by
  let f := ZMod.castHom (dvd_refl p) F
  have hs : IsSquare (f (t : ZMod p)) := by
    by_cases ht : (t : ZMod p) = 0
    · rw [ht,map_zero]
      exact ⟨0,by simp⟩
    have hz := (map_ne_zero f).mpr ht
    rw [FiniteField.isSquare_iff (by rw [ringChar.eq F p]; omega) hz,hcard]
    have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have he : (p^2)/2 = (p-1)*((p+1)/2) := by
      obtain ⟨k,hk⟩ := ho
      rw [show p-1=2*k by omega,show (p+1)/2=k+1 by omega,hk]
      have : (2*k+1)^2 = 2*(2*k*(k+1)) + 1 := by ring
      omega
    rw [he,pow_mul,← map_pow,ZMod.pow_card_sub_one_eq_one ht,map_one,one_pow]
  obtain ⟨x,hx⟩ := hs
  exact ⟨qeval f x (by rw [map_zero,zero_mul,zero_add,hx,sq])⟩

end Checks
end UnitDistance.MixedTower.Base
