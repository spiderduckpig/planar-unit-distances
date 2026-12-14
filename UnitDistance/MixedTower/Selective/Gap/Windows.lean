module

public import UnitDistance.MixedTower.Sieve.Tables
public import UnitDistance.MixedTower.Selective.Gap.Exceptions

@[expose] public section
set_option autoImplicit false

/-!
# Screening degree-one norms in the extended interval

Use 23 bits in the exponent. The no-certificate case is accepted precisely
when the candidate is in the finite list charged in the Euler estimate.
-/

namespace UnitDistance.MixedTower.Selective.Gap
open Sieve (power power_cast power_ne_neg_one checkFrame Frame checkFrame_sound value value_cast
  Split Reject cast_sub_one congruence)

def symbol (p a : ℕ) := power p a 23 ((p - 1) / 2)

theorem symbol_cast {p a : ℕ} (h : p < 16777216) :
    (symbol p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) :=
  power_cast p a _ _ (by omega)

theorem nonsquare {p a : ℕ} [Fact p.Prime] (hp : 7 < p) (hb : p < 16000000)
    (h : symbol p a = p - 1) : ¬IsSquare (a : ZMod p) := by
  intro hs
  apply power_ne_neg_one (by omega) hs
  rw [← symbol_cast (by omega : p < 16777216), h, cast_sub_one (by omega)]

def ok (p : ℕ) : Reject → Bool
  | .one => decide (p ∈ exceptions)
  | .factor d => 1 < d && d < p && p % d == 0
  | .root r => r*r % p == 15 % p && symbol p (45 + 12 * r) == p - 1
  | .row j i r u v => checkFrame p i r u v && symbol p (value p i r u v j) == p - 1

theorem sound {p : ℕ} (hp : p.Prime) (hl : 7 < p) (hb : p < 16000000)
    (c : Reject) (hc : ok p c) (hne : p ∉ exceptions) (hs : Split (ZMod p)) : False := by
  let : Fact p.Prime := ⟨hp⟩
  cases c with
  | one => exact hne (of_decide_eq_true hc)
  | factor d =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hc.2) with h|h <;> omega
  | root r =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at hc
    have hr : (r : ZMod p) ^ 2 = 15 := by
      simpa [sq, ZMod.natCast_mod] using congrArg (Nat.cast : ℕ → ZMod p) hc.1
    exact nonsquare hl hb hc.2 (by simpa using hs.root _ hr)
  | row j i r u v =>
    simp only [ok, Bool.and_eq_true, beq_iff_eq] at hc
    apply nonsquare hl hb hc.2
    rw [value_cast _ _ _ _ _ hp.pos]
    exact hs.rows _ _ _ _ (checkFrame_sound hc.1) j

def Clear (p : ℕ) : Prop :=
  p.Prime → 7 < p → p < 16000000 → p ∉ exceptions → Split (ZMod p) → False

def Window (a b : ℕ) : Prop :=
  ∀ n : ℕ, a ≤ n → n < b → Clear (120 * n + 1) ∧ Clear (120 * n + 49)

theorem Window.join {a b c : ℕ} (h : Window a b) (k : Window b c) : Window a c := by
  intro n hn hn'
  by_cases hb : n < b
  · exact h _ hn hb
  · exact k _ (by omega) hn'

def block (b : ℕ) : ℕ → List (Reject × Reject) → Bool
  | a, [] => b ≤ a
  | a, c :: cs =>
    ok (120 * a + 1) c.1 && ok (120 * a + 49) c.2 &&
    block b (a+1) cs

theorem window {a b : ℕ} (cs : List (Reject × Reject)) (h : block b a cs) :
    Window a b := by
  induction cs generalizing a with
  | nil =>
    simp only [block, decide_eq_true_eq] at h
    intro n _ _
    omega
  | cons c cs ih =>
    simp only [block, Bool.and_eq_true] at h
    intro n hn hn'
    rcases hn.eq_or_lt with rfl | hlt
    · exact ⟨fun hp hl hb => sound hp hl hb _ h.1.1,
             fun hp hl hb => sound hp hl hb _ h.1.2⟩
    · exact ih h.2 n hlt hn'

theorem clear_of_window (hw : Window 29167 133334) (p : ℕ) : Clear p := by
  intro hp hl hb hne hs
  by_cases ho : p < 3500000
  · exact Sieve.exclude_prime p hp hl ho hs
  let : Fact p.Prime := ⟨hp⟩
  rcases congruence hl hs.m1 hs.m2 hs.p3 hs.p5 with hr|hr
  · have H := (hw (p / 120) (by omega) (by omega)).1
    rw [show 120 * (p / 120) + 1 = p by omega] at H
    exact H hp hl hb hne hs
  · have H := (hw (p / 120) (by omega) (by omega)).2
    rw [show 120 * (p / 120) + 49 = p by omega] at H
    exact H hp hl hb hne hs

end UnitDistance.MixedTower.Selective.Gap
