module

public import UnitDistance.MixedTower.Sieve.DegreeOne
public import UnitDistance.MixedTower.Interface.Range
public import UnitDistance.MixedTower.Base.SmallIdeals

@[expose] public section
set_option maxHeartbeats 1300000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# From the residue tests to a gap in prime norms

A nonzero elementary label forces relative order at least two.
The quadratic detector forces relative order divisible by four when
even the square of the base norm is too small. The base census rules
out all fourth powers in the target interval.
-/

noncomputable section
namespace UnitDistance.MixedTower.Sieve

open Interface
variable {B : Type} [Field B] [NumberField B] {D : Base.Data B}
  {R : Rows D} (s : Stage R)

theorem floor_norm (D : Base.Data B) (v : Base.Place B) (hv : v ∉ Base.S B) :
    49 ≤ v.asIdeal.absNorm := by
  by_contra! hn
  have := v.isPrime
  have h := Base.census ⟨v.asIdeal.absNorm,by omega⟩
    (D.small_candidate _ v.ne_bot hv (by omega))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

abbrev code (D : Base.Data B) (v : Base.Place B) :=
  D.χ (restrict v (Base.Seven.frob v))

structure Higher (D : Base.Data B) : Prop where
  nonzero : ∀ (w : Base.Place B), w ∉ Base.S B → ∀ {p d : ℕ},
    p.Prime → 7 < p → 1 < d → w.asIdeal.absNorm = p^d → p^d < 3500000 → code D w ≠ 1
  quadratic : ∀ (w : Base.Place B), w ∉ Base.S B → ∀ {p d : ℕ},
    p.Prime → 7 < p → 0 < d → w.asIdeal.absNorm = p^d → (p^d)^2 < 3500000 →
    ∃ n, (code D w).toAdd = Groups.bits n ∧ Groups.squareTest n = true

theorem frobenius_bound (h : Higher D) (v : Base.Place B) (hv : v ∉ Base.S B)
    (p d : ℕ) (hp : p.Prime) (hl : 7 < p) (hd : 0 < d) (he : v.asIdeal.absNorm = p^d) :
    3500000 ≤ (p^d) ^ Nat.card (s.decomp v).range := by
  have hq : 49 ≤ p^d := he ▸ floor_norm D v hv
  let g := restrict v (Base.Seven.frob v)
  let n := Nat.card (s.decomp v).range
  have ho : orderOf (s.m g) ∣ n :=
    (s.decomp v).range.orderOf_dvd_natCard ⟨Base.Seven.frob v,rfl⟩
  have hn : 0 < n := Nat.card_pos
  have hq' : 0 < p^d := by omega
  by_cases h1 : 3500000 ≤ p^d
  · exact h1.trans ((pow_one _).symm.le.trans (Nat.pow_le_pow_right hq' hn))
  have hnz : D.χ g ≠ 1 := by
    by_cases h2 : d = 1
    · subst d
      rw [pow_one] at he h1
      exact D.degree_one v hv hp hl (by omega) he
    exact h.nonzero v hv hp hl (by omega : 1 < d) he (by omega)
  have hn2 : 2 ≤ n := by
    by_contra! hn'
    rw [show n = 1 by omega] at ho
    exact s.nontrivial _ hnz (by simpa using (orderOf_dvd_iff_pow_eq_one.mp ho))
  by_cases h2 : 3500000 ≤ (p^d)^2
  · exact h2.trans (Nat.pow_le_pow_right hq' hn2)
  obtain ⟨k,hk,hs⟩ := h.quadratic v hv hp hl hd he (lt_of_not_ge h2)
  have hn4 : 4 ≤ n := Nat.le_of_dvd hn ((s.order_four hs g hk).trans ho)
  exact (show 3500000 ≤ 49^4 by decide).trans
    ((Nat.pow_le_pow_left hq 4).trans (Nat.pow_le_pow_right hq' hn4))

end UnitDistance.MixedTower.Sieve
