module

public import UnitDistance.MixedTower.Analytic.Charge
public import UnitDistance.MixedTower.Selective.Gap.Exceptions

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2600000

/-!
# Charging the exceptional prime norms against the Euler budget

As in `MixedTower.Analytic.Charge` we first deduct the cost of the small
norms and use a comparison at the cutoff. For an exceptional norm below
the cutoff only the excess over its cost at this rate is added back.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberFieldAnalysis Sqrt241.Numerics Octic.Critical

theorem euler_tail {q : ℕ} (hq : 16000000 ≤ q) {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog q s ≤ cost q / 66300 := by
  have hn : 16000000 ≤ (q:ℝ) := by exact_mod_cast hq
  have hr : 4000 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    norm_num
    exact hq
  have hl : 663/40 ≤ Real.log q := by
    have h := log_ge_of_le_logLo (y := 16000000) (lo := 663/40)
      (by norm_num) (by decide +kernel)
    push_cast at h
    exact h.trans (Real.log_le_log (by norm_num) hn)
  have hm : 66300 ≤ Real.log q * (Real.sqrt q+1) := by
    nlinarith
  have hpos : 0 < Real.sqrt q-1 := by linarith
  have heq : (q:ℝ)-1 = (Real.sqrt q-1)*(Real.sqrt q+1) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]
  refine (euler_upper (by omega : 1 < q) hs).trans ?_
  rw [cost, heq]
  have hp : 0 < Real.sqrt q+1 := by positivity
  field_simp
  nlinarith

private theorem factor {q : ℕ} (hq : 1 < q) {s : ℝ} (hs : 1 ≤ s)
    (v : ℚ) (h : -v ≤ logLo (1-(q : ℚ)⁻¹)) : primeEulerLog q s ≤ (v:ℝ) := by
  refine (primeEulerLog_antitone_exponent hq zero_lt_one hs).trans ?_
  have ht : (1:ℚ) < q := by exact_mod_cast hq
  have hl := log_ge_of_le_logLo (sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)) h
  push_cast at hl
  rw [primeEulerLog,Real.rpow_neg_one]
  linarith

theorem small_euler {s : ℝ} (hs : 1 ≤ s) :
    primeEulerLog 81 s / 32 + primeEulerLog 25 s / 16 +
    primeEulerLog 2401 s / 4 + 6 * primeEulerLog 256 s / 32768 ≤ 3044444/1000000000 := by
  have h3 := factor (q := 81) (by decide) hs (1242253/10^8) (by decide +kernel)
  have h5 := factor (q := 25) (by decide) hs (4082201/10^8) (by decide +kernel)
  have h7 := factor (q := 2401) (by decide) hs (41659/10^8) (by decide +kernel)
  have h2 := factor (q := 256) (by decide) hs (391391/10^8) (by decide +kernel)
  push_cast at h3 h5 h7 h2
  linarith

private theorem compare {A B : ℕ → ℝ} (S : Finset ℕ)
    (ha : Summable A) (hb : Summable B)
    (h : ∀ q, q ∉ S → A q ≤ B q / 66300) :
    (∑' q, A q) - ∑ q ∈ S, A q ≤ ((∑' q, B q) - ∑ q ∈ S, B q) / 66300 := by
  rw [← ha.sum_add_tsum_subtype_compl S, ← hb.sum_add_tsum_subtype_compl S,
    add_sub_cancel_left, add_sub_cancel_left, ← tsum_div_const]
  exact Summable.tsum_le_tsum (fun q => h q.1 q.2) (ha.subtype _)
    ((hb.subtype _).div_const _)


private def lowLog (q : ℕ) : ℚ := if q < 8000000 then 15 else 1589/100

private def excess (q : ℕ) : ℚ :=
  max 0 (1 / ((q : ℚ)-1) - lowLog q / Nat.sqrt q / 66300)

private theorem excess_sum :
    ∑ q ∈ exceptions.toFinset, (excess q : ℝ) ≤ 11/10000000 := by
  have h : ∑ q ∈ exceptions.toFinset, excess q ≤ 11/10000000 := by
    rw [List.sum_toFinset excess (show exceptions.Nodup by decide +kernel)]
    decide +kernel
  have hr : (↑(∑ q ∈ exceptions.toFinset, excess q) : ℝ) ≤ ↑(11/10000000 : ℚ) :=
    Rat.cast_le.mpr h
  push_cast at hr
  exact hr

private theorem lowLog_le {q : ℕ} (hq : 3500000 ≤ q) : (lowLog q : ℝ) ≤ Real.log q := by
  unfold lowLog
  split
  · have h := log_ge_of_le_logLo (y := 3500000) (lo := 15)
      (by norm_num) (by decide +kernel)
    push_cast at h ⊢
    exact h.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hq))
  · rename_i he
    have h := log_ge_of_le_logLo (y := 8000000) (lo := 1589/100)
      (by norm_num) (by decide +kernel)
    push_cast at h ⊢
    exact h.trans (Real.log_le_log (by norm_num) (by exact_mod_cast Nat.le_of_not_lt he))

private theorem excess_bound {q : ℕ} (hq : 3500000 ≤ q) {s : ℝ} (hs : 1 ≤ s)
    {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1) :
    b * primeEulerLog q s - b * cost q / 66300 ≤ (excess q : ℝ) := by
  have hpos : 0 < Real.sqrt q - 1 := by
    rw [sub_pos,Real.lt_sqrt (by norm_num)]
    norm_num
    omega
  have hfloor : Real.sqrt q - 1 ≤ Nat.sqrt q := by
    rw [sub_le_iff_le_add,Real.sqrt_le_iff]
    exact ⟨by positivity,by exact_mod_cast (Nat.lt_succ_sqrt' q).le⟩
  have hlo : (lowLog q : ℝ) / Nat.sqrt q ≤ cost q :=
    div_le_div₀ (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) (lowLog_le hq) hpos hfloor
  have hmax : 1 / ((q:ℝ)-1) - (lowLog q : ℝ) / Nat.sqrt q / 66300 ≤ (excess q : ℝ) := by
    unfold excess
    push_cast
    exact le_max_right _ _
  have hn : (0:ℝ) ≤ excess q := Rat.cast_nonneg.mpr (le_max_left _ _)
  rw [mul_div_assoc,← mul_sub]
  refine le_trans (b := b * (excess q : ℝ)) (mul_le_mul_of_nonneg_left ?_ hb.1)
    (mul_le_of_le_one_left hn hb.2)
  exact (sub_le_sub (euler_upper (by omega : 1 < q) hs)
    (div_le_div_of_nonneg_right hlo (by norm_num))).trans hmax

private def exceptionalIndices := exceptions.toFinset.image (fun q => q-2)

private theorem exceptional_bound (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (∑ q ∈ exceptionalIndices, beta q * primeEulerLog (q+2) s) -
      (∑ q ∈ exceptionalIndices, beta q * cost (q+2)) / 66300 ≤ 11/10000000 := by
  have hf (q : ℕ) (hq : q ∈ exceptions.toFinset) :=
    (exceptions_floor q (List.mem_toFinset.mp hq)).1
  have hi : Set.InjOn (fun q : ℕ => q-2) (exceptions.toFinset : Set ℕ) := by
    intro x hx y hy he
    have := hf x hx
    have := hf y hy
    dsimp at he
    omega
  rw [Finset.sum_div,← Finset.sum_sub_distrib,exceptionalIndices,Finset.sum_image hi]
  refine le_trans (Finset.sum_le_sum ?_) excess_sum
  intro q hq
  have hq' : 2 ≤ q := by have := hf q hq; omega
  rw [Nat.sub_add_cancel hq', Nat.cast_sub hq', Nat.cast_ofNat, sub_add_cancel]
  exact excess_bound (hf q hq) hs (hb _)

theorem charge (beta : ℕ → ℝ) (hb : ∀ q, beta q ∈ Set.Icc (0:ℝ) 1)
    (h3 : beta 79 = 1/32) (h25 : beta 23 = 1/16)
    (h7 : beta 2399 = 1/4) (h2 : beta 254 ≤ 6/32768)
    (hsparse : ∀ q, q+2 < 16000000 → q+2 ≠ 81 → q+2 ≠ 25 → q+2 ≠ 2401 →
      q+2 ≠ 256 → q+2 ∉ exceptions → beta q = 0)
    (hsum : Summable (fun q : ℕ => beta q*cost (q+2)))
    (hcap : (∑' q : ℕ, beta q*cost (q+2)) ≤ 381/1000)
    {s : ℝ} (hs : 1 < s) :
    (∑' q, beta q*primeEulerLog (q+2) s) < 304970/100000000 := by
  have hg (q : ℕ) := primeEulerLog_nonneg (q := q+2) (by omega) (zero_lt_one.trans hs)
  have ha : Summable (fun q => beta q*primeEulerLog (q+2) s) := by
    apply (summable_primeEulerLog_all_norms hs).of_nonneg_of_le
    · exact fun q => mul_nonneg (hb q).1 (hg q)
    · exact fun q => mul_le_of_le_one_left (hg q) (hb q).2
  have he := compare ({79,23,2399,254} ∪ exceptionalIndices) ha hsum (by
    intro q hq
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
    by_cases hqt : q+2 < 16000000
    · have hn : q+2 ∉ exceptions := fun h => hq (.inr
        (Finset.mem_image.mpr ⟨q+2,List.mem_toFinset.mpr h,by omega⟩))
      rw [hsparse q hqt (by omega) (by omega) (by omega) (by omega) hn]
      simp
    · have ht := euler_tail (q := q+2) (by omega) hs.le
      push_cast at ht
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left ht (hb q).1)
  have hd : Disjoint ({79,23,2399,254} : Finset ℕ) exceptionalIndices := by
    rw [Finset.disjoint_left]
    intro q hq h
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    have := (exceptions_floor p (List.mem_toFinset.mp hp)).1
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    omega
  rw [Finset.sum_union hd,Finset.sum_union hd] at he
  have hex := exceptional_bound beta hb hs.le
  norm_num [Finset.sum_insert,h3,h25,h7] at he hex
  have h₂ := mul_le_mul_of_nonneg_right h2 (hg 254)
  norm_num at h₂
  linarith [hcap, Analytic.small_cost, small_euler hs.le,
    mul_nonneg (hb 254).1 (cost_pos (q := 256) (by norm_num)).le]

end UnitDistance.MixedTower.Selective
