module

public import UnitDistance.MixedTower.Sieve.Prime

@[expose] public section

/-!
# Combining exclusions on arithmetic progressions
-/

namespace UnitDistance.MixedTower.Sieve

/-- No prime strictly between 7 and the cutoff with full splitting. -/
def Clear (p : ℕ) : Prop :=
  p.Prime → 7 < p → p < 3500000 → Split (ZMod p) → False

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
    Reject.ok (120 * a + 1) c.1 && Reject.ok (120 * a + 49) c.2 &&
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
    · exact ⟨fun hp hl hb => Reject.sound hp hl hb _ h.1.1,
             fun hp hl hb => Reject.sound hp hl hb _ h.1.2⟩
    · exact ih h.2 n hlt hn'

theorem clear_of_window (hw : Window 0 29167) (p : ℕ) : Clear p := by
  intro hp hl hb hs
  let : Fact p.Prime := ⟨hp⟩
  rcases congruence hl hs.m1 hs.m2 hs.p3 hs.p5 with hr|hr
  · have H := (hw (p / 120) (by omega) (by omega)).1
    rw [show 120 * (p / 120) + 1 = p by omega] at H
    exact H hp hl hb hs
  · have H := (hw (p / 120) (by omega) (by omega)).2
    rw [show 120 * (p / 120) + 49 = p by omega] at H
    exact H hp hl hb hs

end UnitDistance.MixedTower.Sieve
