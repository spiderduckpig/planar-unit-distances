module

public import UnitDistance.RelativeResiduePrimeBudget

@[expose] public section
set_option backward.privateInPublic true

/-!
# The signed-kernel transfer for the relative residue

This is the limit argument of the signed-kernel proposition in
`papers/0.043171/sections/analytic.tex`. It uses the existing unconditional
prime-budget theorem for actual number fields. The signed kernel, the selected
prime frequencies and the finite floor estimates are separate inputs.

The sign of an individual coefficient is unrestricted. The comparison at a
residue-degree floor is made only after combining the Euler weights into one
nonnegative decreasing function.
-/

noncomputable section
open NumberField Filter Topology
open scoped BigOperators

namespace UnitDistance.NumberFieldAnalysis

/-- A finite linear combination of logarithmic Euler weights. -/
def signedEulerWeight {ι : Type*} [Fintype ι] (sigma c : ι → ℝ) (q : ℕ) : ℝ :=
  ∑ i, c i * primeEulerLog q (sigma i)

/-- Sum the actual combined weight, with no restriction on the signs of `c`. -/
theorem hasSum_signedEulerWeight {ι α : Type*} [Fintype ι]
    (sigma c : ι → ℝ) (q : α → ℕ) (weight : α → ℝ)
    (hsum : ∀ i, Summable (fun a => weight a * primeEulerLog (q a) (sigma i))) :
    HasSum (fun a => weight a * signedEulerWeight sigma c (q a))
      (∑ i, c i * ∑' a, weight a * primeEulerLog (q a) (sigma i)) := by
  classical
  have h (J : Finset ι) :
      HasSum (fun a => ∑ i ∈ J, c i * (weight a * primeEulerLog (q a) (sigma i)))
        (∑ i ∈ J, c i * ∑' a, weight a * primeEulerLog (q a) (sigma i)) := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      simpa only [Finset.sum_insert hi] using ((hsum i).hasSum.mul_left (c i)).add ih
  simpa only [signedEulerWeight, Finset.mul_sum, mul_left_comm] using h Finset.univ

/-- The three pointwise requirements and the sign of the budget multiplier. -/
structure SignedPrimeKernel (qmin : ℕ) (k : ℕ → ℝ) (b : ℝ) : Prop where
  nonneg : ∀ q ≥ qmin, 0 ≤ k q
  antitone : AntitoneOn k (Set.Ici qmin)
  majorizes : ∀ q ≥ qmin, primeEulerLog q 1 ≤ k q + b * primeBudgetWeight q
  multiplier_nonneg : 0 ≤ b

/-- The local comparison for the unramified primes, expressed in terms of
the actual residue degree and a lower floor. -/
theorem SignedPrimeKernel.div_degree_le_floor {qmin q f f₀ : ℕ} {k : ℕ → ℝ} {b : ℝ}
    (hk : SignedPrimeKernel qmin k b) (hq : 1 ≤ q) (hf₀ : 0 < f₀)
    (hf : f₀ ≤ f) (hmin : qmin ≤ q ^ f₀) :
    k (q ^ f) / (f : ℝ) ≤ k (q ^ f₀) / (f₀ : ℝ) := by
  have hpow := Nat.pow_le_pow_right hq hf
  have hcast : (f₀ : ℝ) ≤ f := by exact_mod_cast hf
  have hpos : (0 : ℝ) < f₀ := by exact_mod_cast hf₀
  calc
    _ ≤ k (q ^ f₀) / (f : ℝ) :=
      div_le_div_of_nonneg_right (hk.antitone hmin (hmin.trans hpow) hpow)
        (hpos.le.trans hcast)
    _ ≤ _ := div_le_div_of_nonneg_left (hk.nonneg _ hmin) hpos hcast

/-- The boundary Euler sum of the free primes is summable. The finite-subset
version of the hypotheses permits passing to the limit of the prime counts
without assuming convergence of their signed kernel sums. -/
theorem signedPrimeBudget_tsum_le {α : Type*}
    (q : α → ℕ) (free : α → ℝ) {qmin : ℕ} {k : ℕ → ℝ} {b B S : ℝ}
    (hk : SignedPrimeKernel qmin k b) (hq : ∀ a, 1 < q a)
    (hfree : ∀ a, 0 ≤ free a) (hsupport : ∀ a, 0 < free a → qmin ≤ q a)
    (hB : ∀ J : Finset α, ∑ a ∈ J, free a * primeBudgetWeight (q a) ≤ B)
    (hS : ∀ J : Finset α, ∑ a ∈ J, free a * k (q a) ≤ S) :
    Summable (fun a => free a * primeEulerLog (q a) 1) ∧
      (∑' a, free a * primeEulerLog (q a) 1) ≤ S + b * B := by
  have hterm (a : α) : free a * primeEulerLog (q a) 1 ≤
      free a * k (q a) + b * (free a * primeBudgetWeight (q a)) := by
    rcases (hfree a).eq_or_lt with hz | hp
    · simp [← hz]
    · have h := mul_le_mul_of_nonneg_left (hk.majorizes _ (hsupport a hp)) (hfree a)
      convert h using 1
      ring
  have hnonneg (a : α) : 0 ≤ free a * primeEulerLog (q a) 1 :=
    mul_nonneg (hfree a) (primeEulerLog_nonneg (hq a) zero_lt_one)
  have hbound (J : Finset α) : ∑ a ∈ J, free a * primeEulerLog (q a) 1 ≤ S + b * B := by
    calc
      _ ≤ ∑ a ∈ J, (free a * k (q a) + b * (free a * primeBudgetWeight (q a))) :=
        Finset.sum_le_sum fun a _ => hterm a
      _ = (∑ a ∈ J, free a * k (q a)) + b * (∑ a ∈ J, free a * primeBudgetWeight (q a)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add (hS J) (mul_le_mul_of_nonneg_left (hB J) hk.multiplier_nonneg)
  exact ⟨summable_of_sum_le hnonneg hbound, Real.tsum_le_of_sum_le hnonneg hbound⟩

section Family

variable (Ks Fs : ℕ → Type*)
  [∀ n, Field (Ks n)] [∀ n, NumberField (Ks n)]
  [∀ n, Field (Fs n)] [∀ n, NumberField (Fs n)]
  [∀ n, Algebra (Fs n) (Ks n)]

/-- The signed-kernel bound for an actual quadratic number-field family.

`selected q` counts the selected primes of norm `q + 2`, divided by the
absolute degree. `hsmall` says all primes below the cutoff are selected, and
`hfloor` bounds each finite subtotal of the free-prime kernel contribution.
The convergence of the prime counts, the prime budget and the passage to the
actual relative residue are proved here, rather than assumed as inputs. -/
theorem eventual_normalized_log_relativeResidue_lt_of_signed_kernel
    (hquad : ∀ n, Module.finrank (Fs n) (Ks n) = 2)
    (hdegree : Tendsto (fun n => Module.finrank ℚ (Ks n)) atTop atTop)
    (hcomplex : ∀ᶠ n in atTop, InfinitePlace.nrRealPlaces (Ks n) = 0)
    {ell T b S : ℝ} {qmin : ℕ} {k : ℕ → ℝ}
    (hdisc : ∀ᶠ n in atTop, Real.log (rootDiscriminant (Ks n)) ≤ ell)
    (hcomp : ∀ eta : ℝ, 0 < eta → ∀ᶠ n in atTop,
      relativeCompletedReal (Ks n) (Fs n) ell 1 ≤
        relativeCompletedReal (Ks n) (Fs n) ell (1 + eta))
    (hk : SignedPrimeKernel qmin k b) (selected : ℕ →₀ ℝ)
    (hselected : ∀ q, ∀ᶠ n in atTop, selected q ≤ normalizedPrimeNormCount (Ks n) (q + 2))
    (hsmall : ∀ q, q + 2 < qmin → ∀ᶠ n in atTop,
      normalizedPrimeNormCount (Ks n) (q + 2) = selected q)
    (hfloor : ∀ J : Finset ℕ, ∀ᶠ n in atTop,
      (∑ q ∈ J, (normalizedPrimeNormCount (Ks n) (q + 2) - selected q) * k (q + 2)) ≤ S)
    (hceiling : (∑' q, selected q * primeEulerLog (q + 2) 1) + S +
      b * ((ell - Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 -
        ∑' q, selected q * primeBudgetWeight (q + 2)) < T) :
    ∀ᶠ n in atTop, Real.log (relativeResidue (Ks n) (Fs n)) /
      (Module.finrank ℚ (Fs n) : ℝ) < T := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      T ≤ Real.log (relativeResidue (Ks n) (Fs n)) / (Module.finrank ℚ (Fs n) : ℝ) := by
    simpa only [not_lt] using Filter.not_eventually.mp hnot
  obtain ⟨ns, hns, hbad⟩ := Filter.exists_seq_forall_of_frequently hfreq
  obtain ⟨beta, phi, hphi, hbeta, hcounts, hbudget, hEuler⟩ :=
    exists_subsequence_actual_tsfasmanVladut_prime_budget (fun n => Ks (ns n))
      (hdegree.comp hns) (hns.eventually hcomplex) (hns.eventually hdisc)
  have hsub : Tendsto (fun n => ns (phi n)) atTop atTop := hns.comp hphi.tendsto_atTop
  let free : ℕ → ℝ := fun q => beta q - selected q
  have hsel_le (q : ℕ) : selected q ≤ beta q :=
    ge_of_tendsto (hcounts q) (hsub.eventually (hselected q))
  have hfree (q : ℕ) : 0 ≤ free q := sub_nonneg.mpr (hsel_le q)
  have hsupport (q : ℕ) (hq : 0 < free q) : qmin ≤ q + 2 := by
    by_contra! hqmin
    have hs := (hsub.eventually (hsmall q hqmin)).mono fun n h => le_of_eq h
    have hle : beta q ≤ selected q := le_of_tendsto (hcounts q) hs
    exact (not_lt_of_ge (sub_nonpos.mpr hle)) hq
  have hselSum (f : ℕ → ℝ) : Summable (fun q => selected q * f q) := by
    refine summable_of_ne_finset_zero (s := selected.support) fun q hq => ?_
    rw [Finsupp.notMem_support_iff.mp hq, zero_mul]
  have hselB := hselSum (fun q => primeBudgetWeight (q + 2))
  have hfreeB : Summable (fun q => free q * primeBudgetWeight (q + 2)) := by
    simpa only [free, sub_mul] using hbudget.1.sub hselB
  have hfreeB_le : (∑' q, free q * primeBudgetWeight (q + 2)) ≤
      (ell - Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 -
        ∑' q, selected q * primeBudgetWeight (q + 2) := by
    simp only [free, sub_mul, hbudget.1.tsum_sub hselB]
    exact sub_le_sub_right hbudget.2 _
  have hpos (q : ℕ) : 1 < q + 2 := by omega
  have hB (J : Finset ℕ) : (∑ q ∈ J, free q * primeBudgetWeight (q + 2)) ≤ _ :=
    (hfreeB.sum_le_tsum J (fun q _ => mul_nonneg (hfree q)
      (primeBudgetWeight_nonneg (by exact_mod_cast hpos q)))).trans hfreeB_le
  have hS (J : Finset ℕ) : (∑ q ∈ J, free q * k (q + 2)) ≤ S := by
    apply le_of_tendsto _ (hsub.eventually (hfloor J))
    exact tendsto_finsetSum J (fun q _ => ((hcounts q).sub_const (selected q)).mul_const _)
  obtain ⟨hfreeE, hfreeE_le⟩ := signedPrimeBudget_tsum_le (fun q : ℕ => q + 2) free
    hk hpos hfree hsupport (by simpa only [Nat.cast_add, Nat.cast_ofNat] using hB) hS
  have hselE := hselSum (fun q => primeEulerLog (q + 2) 1)
  have hsplit : (fun q : ℕ => beta q * primeEulerLog (q + 2) 1) =
      fun q => selected q * primeEulerLog (q + 2) 1 + free q * primeEulerLog (q + 2) 1 := by
    funext q
    dsimp [free]
    ring
  have hE : Summable (fun q : ℕ => beta q * primeEulerLog (q + 2) 1) :=
    hsplit.symm ▸ hselE.add hfreeE
  have hbound : (∑' q : ℕ, beta q * primeEulerLog (q + 2) 1) < T := by
    rw [hsplit, hselE.tsum_add hfreeE]
    linarith
  have hgood := eventual_normalized_log_relativeResidue_lt_of_eventual_comparison
    (fun n => Ks (ns (phi n))) (fun n => Fs (ns (phi n)))
    (fun n => hquad (ns (phi n))) ell
    (fun eta => ∑' q : ℕ, beta q * primeEulerLog (q + 2) (1 + eta))
    (fun eta heta => hsub.eventually (hcomp eta heta))
    (fun eta heta => ?_) (tendsto_primeEulerLog_tsum_boundary (fun q : ℕ => q + 2)
      beta hpos (fun q => (hbeta q).1) hE) hbound
  · obtain ⟨n, hn⟩ := hgood.exists
    exact (not_lt_of_ge (hbad (phi n))) hn
  · have he := hEuler (1 + eta) (by linarith)
    convert he using 1
    funext n
    have hd := Module.finrank_mul_finrank ℚ (Fs (ns (phi n))) (Ks (ns (phi n)))
    rw [hquad] at hd
    have hdreal : (2 : ℝ) * Module.finrank ℚ (Fs (ns (phi n))) =
        Module.finrank ℚ (Ks (ns (phi n))) := by
      exact_mod_cast (by omega : 2 * Module.finrank ℚ (Fs (ns (phi n))) =
        Module.finrank ℚ (Ks (ns (phi n))))
    simp only [hdreal, Complex.ofReal_add, Complex.ofReal_one]

end Family

end UnitDistance.NumberFieldAnalysis
