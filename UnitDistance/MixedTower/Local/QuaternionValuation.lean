module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Valuations in the quaternion system

We work directly with pairs of roots in a normal closure. In particular,
we never have to solve a translated equation by Hensel lifting. In the
multiplicative convention `v x > 1` means that `x` has a pole. For a
uniformizer π of the base, v(π)² = v(2).
-/

namespace UnitDistance.MixedTower.Local.Quaternion

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation F Γ} {π x y x' y' : F}

structure Roots (π x y : F) : Prop where
  first : x^4 - x = π⁻¹
  second : y^2 - y = x^3

structure Base (v : Valuation F Γ) (π : F) : Prop where
  pos : 0 < v π
  small : v π < 1
  two : v 2 = v π ^ 2

variable (b : Base v π) (p : Roots π x y) (q : Roots π x' y')

include b in
theorem Base.two_small : v 2 < 1 := by
  rw [b.two]
  exact pow_lt_one₀ zero_le b.small (by decide)

lemma val_large {a : F} {n : ℕ} (hn : 1 < n) (ha : 1 < v (a^n - a)) :
    1 < v a ∧ v (a^n-a) = v a ^ n := by
  have h : 1 < v a := by
    by_contra! h
    have hl : v (a^n) ≤ 1 := by
      rw [map_pow]
      exact pow_le_one₀ zero_le h
    exact (v.map_sub_le hl h).not_gt ha
  refine ⟨h, ?_⟩
  have hp : v a < v (a^n) := by
    rw [map_pow]
    exact lt_self_pow₀ h hn
  rw [v.map_sub_eq_of_lt_left hp, map_pow]

include b p

theorem Roots.x_value : 1 < v x ∧ v x ^ 4 = (v π)⁻¹ := by
  have h : 1 < v (x^4-x) := by
    rw [p.first, map_inv₀]
    exact one_lt_inv₀ b.pos |>.mpr b.small
  obtain ⟨ha, he⟩ := val_large (by decide : 1 < 4) h
  rw [p.first, map_inv₀] at he
  exact ⟨ha, he.symm⟩

theorem Roots.y_value : 1 < v y ∧ v y ^ 2 = v x ^ 3 := by
  have h : 1 < v (y^2-y) := by
    rw [p.second, map_pow]
    exact one_lt_pow₀ (p.x_value b).1 (by decide)
  obtain ⟨ha, he⟩ := val_large (by decide : 1 < 2) h
  rw [p.second, map_pow] at he
  exact ⟨ha, he.symm⟩

theorem Roots.y_le : v y ≤ v x ^ 2 := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le
  rw [(p.y_value b).2, ← pow_mul]
  exact pow_le_pow_right₀ (p.x_value b).1.le (by decide)

theorem Roots.scale :
    ∃ t : Γ, 1 < t ∧ v x = t^2 ∧ v y = t^3 ∧ v π * t^8 = 1 ∧ v (x/y) = t⁻¹ := by
  have hx := (p.x_value b).1
  have hn := (zero_lt_one.trans hx).ne'
  let t := v y / v x
  have he : v x = t ^ 2 := by
    unfold t
    rw [div_pow, (p.y_value b).2, show 3 = 1+2 from rfl, pow_add, pow_one,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have ht : 1 < t := lt_of_pow_lt_pow_left₀ 2 zero_le (by rw [one_pow, ← he]; exact hx)
  refine ⟨t, ht, he, ?_, ?_, ?_⟩
  · rw [pow_succ, ← he]
    exact (mul_div_cancel₀ _ hn).symm
  · rw [show 8 = 2 * 4 from rfl, pow_mul, ← he, (p.x_value b).2, mul_inv_cancel₀ b.pos.ne']
  · rw [map_div₀, show t = v y / v x from rfl, inv_div]

theorem Roots.two_mul_lt {z : F} {n : ℕ} (hn : n < 8) (hz : v z ≤ v x ^ n) :
    v (2*z) < 1 := by
  have hp := pow_lt_pow_right₀ (p.x_value b).1 hn
  rw [map_mul, b.two]
  calc
    _ < v π ^ 2 * v x ^ 8 :=
      mul_lt_mul_of_pos_left (hz.trans_lt hp) (pow_pos b.pos _)
    _ = 1 := by
      rw [show 8 = 4 * 2 from rfl, pow_mul, (p.x_value b).2, ← mul_pow, mul_inv_cancel₀ b.pos.ne',
        one_pow]

include q

theorem Roots.same_x_value : v x' = v x := by
  apply (pow_left_inj₀ zero_le zero_le (by decide : (4:ℕ) ≠ 0)).mp
  rw [(q.x_value b).2, (p.x_value b).2]

theorem Roots.same_y_value : v y' = v y := by
  apply (pow_left_inj₀ zero_le zero_le (by decide : (2:ℕ) ≠ 0)).mp
  rw [(q.y_value b).2, (p.y_value b).2, p.same_x_value b q]

/-- A nonzero quartic translation has a cubical residue of one with
additional precision for multiplying by the pole `x²`. -/
theorem Roots.delta_cube (h : x' ≠ x) :
    ∃ z : F, (x'-x)^3 - 1 = 2*z ∧ v z ≤ v x^3 := by
  have he : x'^3+x'^2*x+x'*x^2+x^3 = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination q.first - p.first
  refine ⟨x'*x^2 - 2*(x'^2*x) - x^3, ?_, ?_⟩
  · linear_combination he
  · refine v.map_sub_le (v.map_sub_le ?_ ?_) ?_
    · rw [map_mul, map_pow, p.same_x_value b q, ← pow_succ']
    · rw [map_mul, map_mul, map_pow, p.same_x_value b q, ← pow_succ]
      exact mul_le_of_le_one_left zero_le b.two_small.le
    · rw [map_pow]

theorem Roots.delta_unit (h : x' ≠ x) : v (x'-x) = 1 := by
  obtain ⟨z, hz, hzb⟩ := p.delta_cube b q h
  have hu : v ((x'-x)^3-1) < v 1 := by
    rw [hz, map_one]
    exact p.two_mul_lt b (by decide) hzb
  have hh := v.map_eq_of_sub_lt hu
  rw [map_pow, map_one] at hh
  exact (pow_left_inj₀ zero_le zero_le (by decide : (3:ℕ) ≠ 0)).mp (by rwa [one_pow])

theorem Roots.delta_le : v (x'-x) ≤ 1 := by
  by_cases h : x' = x
  · simp [h]
  · exact (p.delta_unit b q h).le

theorem Roots.delta_four_mul_lt :
    v (((x'-x)^4 - (x'-x)) * x^2) < 1 := by
  by_cases h : x' = x
  · simp [h]
  obtain ⟨z, hz, hzb⟩ := p.delta_cube b q h
  have he : ((x'-x)^4 - (x'-x)) * x^2 = 2 * ((x'-x) * z * x^2) := by
    linear_combination (x'-x)*x^2 * hz
  rw [he]
  apply p.two_mul_lt b (by decide : 5 < 8)
  rw [map_mul, map_mul, map_pow, p.delta_unit b q h, one_mul, show 5 = 3+2 from rfl, pow_add]
  exact mul_le_mul_of_nonneg_right hzb zero_le

theorem Roots.delta_four : v ((x'-x)^4 - (x'-x)) < 1 := by
  have hh := p.delta_four_mul_lt b q
  rw [map_mul, map_pow] at hh
  exact lt_of_le_of_lt (le_mul_of_one_le_right zero_le
    (one_le_pow₀ (p.x_value b).1.le)) hh

/-- The second translation, corrected by the pole term. -/
def corr (x y x' y' : F) : F := y'-y-(x'-x)^2*x

theorem Roots.corr_as :
    v ((corr x y x' y')^2 - corr x y x' y' - (x'-x)^3) < 1 := by
  let d := x'-x
  let e := corr x y x' y'
  have hx := (p.x_value b).1
  have h1 : v (d^2*x) ≤ v x := by
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (p.delta_le b q))
  have h2 : v (y'-y) ≤ v x ^ 2 := v.map_sub_le
    (by rw [p.same_y_value b q]; exact p.y_le b) (p.y_le b)
  have h3 : v e ≤ v x ^ 2 :=
    v.map_sub_le h2 (h1.trans (lt_self_pow₀ hx (by decide)).le)
  have hr : e^2 - e - d^3 =
      2 * (2*(d^2*x) + d*x^2) - (d^4-d)*x^2 - 2*(y*(y'-y)) - 2*(d^2*x*e) := by
    unfold e corr d
    linear_combination q.second - p.second
  change v (e^2 - e - d^3) < 1
  rw [hr]
  refine v.map_sub_lt (v.map_sub_lt (v.map_sub_lt ?_ (p.delta_four_mul_lt b q)) ?_) ?_
  · apply p.two_mul_lt b (by decide : 2 < 8)
    apply v.map_add_le
    · rw [map_mul]
      exact (mul_le_of_le_one_left zero_le b.two_small.le).trans
        (h1.trans (lt_self_pow₀ hx (by decide)).le)
    · rw [map_mul, map_pow]
      exact mul_le_of_le_one_left zero_le (p.delta_le b q)
  · apply p.two_mul_lt b (by decide : 4 < 8)
    rw [map_mul, show 4 = 2+2 from rfl, pow_add]
    exact mul_le_mul (p.y_le b) h2 zero_le zero_le
  · apply p.two_mul_lt b (by decide : 3 < 8)
    rw [map_mul, pow_succ' (v x)]
    exact mul_le_mul h1 h3 zero_le zero_le

theorem Roots.corr_le : v (corr x y x' y') ≤ 1 := by
  let e := corr x y x' y'
  have he : v (e^2-e) ≤ 1 := by
    rw [← sub_add_cancel (e^2-e) ((x'-x)^3)]
    refine v.map_add_le (p.corr_as b q).le ?_
    rw [map_pow]
    exact pow_le_one₀ zero_le (p.delta_le b q)
  by_contra! h
  change 1 < v e at h
  have hh : v e < v (e^2) := by rw [map_pow]; exact lt_self_pow₀ h (by decide)
  rw [v.map_sub_eq_of_lt_left hh] at he
  exact (h.trans hh).not_ge he

theorem Roots.corr_four : v ((corr x y x' y')^4 - corr x y x' y') < 1 := by
  let e := corr x y x' y'
  let c := (x'-x)^3
  have he : v e ≤ 1 := p.corr_le b q
  have hc : v c ≤ 1 := by
    unfold c
    rw [map_pow]
    exact pow_le_one₀ zero_le (p.delta_le b q)
  have hcc : v (c * (c+1)) < 1 := by
    by_cases h : x' = x
    · simp [c, h]
    obtain ⟨z, hz, hzb⟩ := p.delta_cube b q h
    have hu : v (c-1) < 1 := by
      change v ((x'-x)^3-1) < 1
      rw [hz]
      exact p.two_mul_lt b (by decide) hzb
    rw [map_mul, show c+1 = (c-1)+2 by ring]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) (v.map_add_lt hu b.two_small)
  change v (e^4-e) < 1
  rw [show e^4-e = (e^2-e-c)*(e^2+e+c+1) + c*(c+1) + 2*(e*c) by ring]
  refine v.map_add_lt (v.map_add_lt ?_ hcc) ?_
  · have hl : v (e^2+e+c+1) ≤ 1 := by
      refine v.map_add_le (v.map_add_le (v.map_add_le ?_ he) hc) (by simp)
      rw [map_pow]
      exact pow_le_one₀ zero_le he
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hl) (p.corr_as b q)
  · rw [map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le ((mul_le_of_le_one_left zero_le he).trans hc))
      b.two_small

theorem Roots.y_diff (h : x' ≠ x) : v (y'-y) = v x := by
  have hc := p.corr_le b q
  have hv : v ((x'-x)^2*x) = v x := by rw [map_mul, map_pow, p.delta_unit b q h, one_pow, one_mul]
  have hi : v ((y'-y) - (x'-x)^2*x) < v ((x'-x)^2*x) := hc.trans_lt (by rw [hv]; exact (p.x_value b).1)
  exact (v.map_eq_of_sub_lt hi).trans hv

theorem Roots.y_diff_unit (h : x' = x) (hy : y' ≠ y) : v (y'-y) = 1 := by
  subst x'
  have hsum : y'+y = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
    linear_combination q.second - p.second
  have hsmall : v (2*y) < 1 := p.two_mul_lt b (by decide) (p.y_le b)
  rw [show y'-y=1-2*y by linear_combination hsum]
  exact v.map_one_sub_of_lt hsmall

/-- The noncentral displacement has valuation two, measured in `x/y`. -/
theorem Roots.move_two (h : x' ≠ x) :
    v (x'/y' - x/y) = v (x/y) ^ 2 := by
  have hy : y ≠ 0 := by
    intro he
    have hh := (p.y_value b).1
    simp [he] at hh
  have hy' : y' ≠ 0 := by
    intro he
    have hh := (q.y_value b).1
    simp [he] at hh
  have hu : v ((x'-x)*y) < v (x*(y'-y)) := by
    rw [map_mul, map_mul, p.delta_unit b q h, one_mul, p.y_diff b q h, ← pow_two]
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [(p.y_value b).2, ← pow_mul]
    exact pow_lt_pow_right₀ (p.x_value b).1 (by decide)
  rw [div_sub_div _ _ hy' hy, show x'*y - y'*x = (x'-x)*y - x*(y'-y) by ring, map_div₀,
    v.map_sub_eq_of_lt_right hu, map_mul, map_mul, p.y_diff b q h, p.same_y_value b q,
    map_div₀, div_pow, pow_two, pow_two]

/-- The nontrivial central displacement has valuation four. -/
theorem Roots.move_four (h : x' = x) (hy : y' ≠ y) :
    v (x'/y' - x/y) = v (x/y) ^ 4 := by
  have hn : y ≠ 0 := by
    intro he
    have hh := (p.y_value b).1
    simp [he] at hh
  have hn' : y' ≠ 0 := by
    intro he
    have hh := (q.y_value b).1
    simp [he] at hh
  have hu := p.y_diff_unit b q h hy
  subst x'
  rw [div_sub_div _ _ hn' hn, show x*y - y'*x = -(x*(y'-y)) by ring, map_div₀, v.map_neg,
    map_mul, hu, mul_one, map_mul, p.same_y_value b q, ← pow_two, map_div₀, div_pow]
  have hn0 := (zero_lt_one.trans (p.y_value b).1).ne'
  apply (div_eq_div_iff (pow_ne_zero _ hn0) (pow_ne_zero _ hn0)).mpr
  rw [show 4 = 2 * 2 from rfl, pow_mul (v y), (p.y_value b).2]
  rw [← pow_mul, ← pow_succ', ← pow_add]

end UnitDistance.MixedTower.Local.Quaternion

