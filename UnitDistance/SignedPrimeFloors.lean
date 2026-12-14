module

public import UnitDistance.SignedPrimeBudget

@[expose] public section
set_option backward.privateInPublic true

/-!
# Actual prime fibers in the signed-kernel argument

An explicit set of selected base primes partitions the primes of each extension.
For the other primes, lower bounds on residue degree give a uniform bound on the
combined kernel sum. The comparison uses the fundamental identity for each fiber;
it does not need Galoisness or unramifiedness at those primes.
-/

noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped BigOperators

namespace UnitDistance.NumberFieldAnalysis

section Local

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

set_option linter.deprecated false in
/-- If every residue degree in the fiber is at least `f₀`, its cardinality
times `f₀` is bounded by the relative degree. -/
theorem primeFiber_card_mul_le_of_floor (p : HeightOneSpectrum (𝓞 F)) (f₀ : ℕ)
    (hf : ∀ P : PrimeFiber F K p, f₀ ≤ P.1.asIdeal.inertiaDeg (𝓞 F)) :
    Fintype.card (PrimeFiber F K p) * f₀ ≤ Module.finrank F K := by
  let : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  have hsum : (∑ P : PrimeFiber F K p,
      p.asIdeal.ramificationIdx' P.1.asIdeal * p.asIdeal.inertiaDeg' P.1.asIdeal) =
      Module.finrank F K := by
    calc
      _ = ∑ Q : ↥(IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 K)),
          p.asIdeal.ramificationIdx' Q.1 * p.asIdeal.inertiaDeg' Q.1 :=
        Fintype.sum_equiv (primeFiberEquiv F K p) _ _ (fun _ => rfl)
      _ = ∑ Q ∈ IsDedekindDomain.primesOverFinset p.asIdeal (𝓞 K),
          p.asIdeal.ramificationIdx' Q * p.asIdeal.inertiaDeg' Q :=
        Finset.sum_coe_sort _ (fun Q : Ideal (𝓞 K) =>
          p.asIdeal.ramificationIdx' Q * p.asIdeal.inertiaDeg' Q)
      _ = _ := Ideal.sum_ramification_inertia (𝓞 K) F K p.ne_bot
  rw [← hsum]
  calc
    _ = ∑ _P : PrimeFiber F K p, f₀ := by simp
    _ ≤ _ := Finset.sum_le_sum fun P _ => by
      let : P.1.asIdeal.IsPrime := P.1.isPrime
      let : P.1.asIdeal.IsMaximal := P.1.isPrime.isMaximal P.1.ne_bot
      let := primeFiber_liesOver F K p P
      have he : 0 < p.asIdeal.ramificationIdx' P.1.asIdeal := by
        rw [Ideal.ramificationIdx'_eq_ramificationIdx p.asIdeal P.1.asIdeal p.ne_bot]
        exact Ideal.ramificationIdx_pos P.1.asIdeal (𝓞 F)
      rw [Ideal.inertiaDeg'_eq_inertiaDeg]
      exact (hf P).trans (Nat.le_mul_of_pos_left _ he)

theorem primeFiber_norm_ge_floor (p : HeightOneSpectrum (𝓞 F)) (P : PrimeFiber F K p)
    {f₀ : ℕ} (hf : f₀ ≤ P.1.asIdeal.inertiaDeg (𝓞 F)) :
    p.asIdeal.absNorm ^ f₀ ≤ P.1.asIdeal.absNorm := by
  let : P.1.asIdeal.IsPrime := P.1.isPrime
  let := primeFiber_liesOver F K p P
  rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal P.1.asIdeal]
  exact Nat.pow_le_pow_right (primeIdeal_absNorm_gt_one F p).le hf

/-- The normalized term for a hypothetical fiber at its residue-degree floor. -/
def floorContribution (k : ℕ → ℝ) (p : HeightOneSpectrum (𝓞 F)) (f₀ : ℕ) : ℝ :=
  k (p.asIdeal.absNorm ^ f₀) / ((Module.finrank ℚ F : ℝ) * f₀)

theorem normalized_primeFiber_signed_weight_le_floor
    {qmin : ℕ} {k : ℕ → ℝ} {b : ℝ} (hk : SignedPrimeKernel qmin k b)
    (p : HeightOneSpectrum (𝓞 F)) {f₀ : ℕ} (hf₀ : 0 < f₀)
    (hmin : qmin ≤ p.asIdeal.absNorm ^ f₀)
    (hf : ∀ P : PrimeFiber F K p, f₀ ≤ P.1.asIdeal.inertiaDeg (𝓞 F)) :
    (∑ P : PrimeFiber F K p, k P.1.asIdeal.absNorm) / (Module.finrank ℚ K : ℝ) ≤
      floorContribution F k p f₀ := by
  have hfpos : (0 : ℝ) < f₀ := by exact_mod_cast hf₀
  have hF : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hK : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hrel : (0 : ℝ) < Module.finrank F K := by exact_mod_cast Module.finrank_pos
  have hdeg : (Module.finrank ℚ K : ℝ) =
      (Module.finrank ℚ F : ℝ) * (Module.finrank F K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F K).symm
  have hcard : (Fintype.card (PrimeFiber F K p) : ℝ) * f₀ ≤ Module.finrank F K := by
    exact_mod_cast primeFiber_card_mul_le_of_floor F K p f₀ hf
  have hsum : (∑ P : PrimeFiber F K p, k P.1.asIdeal.absNorm) ≤
      (Module.finrank F K : ℝ) / f₀ * k (p.asIdeal.absNorm ^ f₀) := by
    calc
      _ ≤ ∑ _P : PrimeFiber F K p, k (p.asIdeal.absNorm ^ f₀) := by
        apply Finset.sum_le_sum
        intro P _
        have hn := primeFiber_norm_ge_floor F K p P (hf P)
        exact hk.antitone hmin (hmin.trans hn) hn
      _ = (Fintype.card (PrimeFiber F K p) : ℝ) * k (p.asIdeal.absNorm ^ f₀) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hfpos).mpr hcard) (hk.nonneg _ hmin)
  calc
    _ ≤ ((Module.finrank F K : ℝ) / f₀ * k (p.asIdeal.absNorm ^ f₀)) /
        (Module.finrank ℚ K : ℝ) := div_le_div_of_nonneg_right hsum hK.le
    _ = _ := by
      rw [floorContribution, hdeg]
      field_simp

end Local

section Sums

variable (F K : Type*) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (selected : Finset (HeightOneSpectrum (𝓞 F)))

/-- The free primes of the base. -/
abbrev FreeBasePrime := {p : HeightOneSpectrum (𝓞 F) // p ∉ selected}

/-- Primes of the extension lying above a free prime of the base. -/
abbrev FreeExtensionPrime := {P : HeightOneSpectrum (𝓞 K) // P.under (𝓞 F) ∉ selected}

/-- The selected part of the actual normalized count at norm `q`. -/
def selectedPrimeNormCount (q : ℕ) : ℝ :=
  (Nat.card {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∈ selected} : ℝ) /
    (Module.finrank ℚ K : ℝ)

omit [NumberField F] in
theorem selectedPrimeNormCount_le (q : ℕ) :
    selectedPrimeNormCount F K selected q ≤ normalizedPrimeNormCount K q := by
  have hle : Nat.card {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∈ selected} ≤
      Nat.card (PrimeNormFiber K q) := Nat.card_le_card_of_injective _ Subtype.val_injective
  unfold selectedPrimeNormCount normalizedPrimeNormCount primeNormCount
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (Nat.cast_nonneg _)

omit [NumberField F] in
theorem normalizedPrimeNormCount_sub_selected (q : ℕ) :
    normalizedPrimeNormCount K q - selectedPrimeNormCount F K selected q =
      (Nat.card {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∉ selected} : ℝ) /
        (Module.finrank ℚ K : ℝ) := by
  classical
  let : Fintype (PrimeNormFiber K q) := Fintype.ofFinite _
  have h := Fintype.card_subtype_compl (fun P : PrimeNormFiber K q => P.1.under (𝓞 F) ∈ selected)
  have hle : Fintype.card {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∈ selected} ≤
      Fintype.card (PrimeNormFiber K q) := Fintype.card_le_of_injective _ Subtype.val_injective
  unfold normalizedPrimeNormCount selectedPrimeNormCount primeNormCount
  simp only [Nat.card_eq_fintype_card]
  rw [h, Nat.cast_sub hle, sub_div]

variable {F K selected}

/-- Below the cutoff every prime is selected, when the stated floors hold. -/
theorem primeNormCount_eq_selected_of_lt
    (floor : FreeBasePrime F selected → ℕ) {qmin q : ℕ} (hq : q < qmin)
    (hmin : ∀ p, qmin ≤ p.1.asIdeal.absNorm ^ floor p)
    (hf : ∀ (p : FreeBasePrime F selected) (P : PrimeFiber F K p.1),
      floor p ≤ P.1.asIdeal.inertiaDeg (𝓞 F)) :
    normalizedPrimeNormCount K q = selectedPrimeNormCount F K selected q := by
  have : IsEmpty {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∉ selected} := ⟨fun P => by
    let p : FreeBasePrime F selected := ⟨P.1.1.under (𝓞 F), P.2⟩
    let Q : PrimeFiber F K p.1 := ⟨P.1.1, rfl⟩
    have hn := (hmin p).trans (primeFiber_norm_ge_floor F K p.1 Q (hf p Q))
    change qmin ≤ P.1.1.asIdeal.absNorm at hn
    rw [P.1.2] at hn
    omega⟩
  have he := normalizedPrimeNormCount_sub_selected F K selected q
  simp only [Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at he
  exact sub_eq_zero.mp he

variable (F K selected)

/-- The floor sum `Y_fl(s)` from the paper, indexed by actual base primes. -/
def signedFloorSum (floor : FreeBasePrime F selected → ℕ) (s : ℝ) : ℝ :=
  ∑' p, floorContribution F (fun q => primeEulerLog q s) p.1 (floor p)

theorem summable_floorContribution (floor : FreeBasePrime F selected → ℕ)
    (hf₀ : ∀ p, 0 < floor p) {s : ℝ} (hs : 1 < s) :
    Summable (fun p => floorContribution F (fun q => primeEulerLog q s) p.1 (floor p)) := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ F from Module.finrank_pos)
  have hsum := (dedekindZeta_log_hasSum F hs).summable.comp_injective
    (i := (Subtype.val : FreeBasePrime F selected → HeightOneSpectrum (𝓞 F))) Subtype.val_injective
  apply hsum.of_nonneg_of_le
  · intro p
    have hp := primeIdeal_absNorm_gt_one F p.1
    have hq := Nat.le_self_pow (hf₀ p).ne' p.1.asIdeal.absNorm
    exact div_nonneg (primeEulerLog_nonneg (hp.trans_le hq) (by linarith)) (by positivity)
  · intro p
    have hp := primeIdeal_absNorm_gt_one F p.1
    have hq := Nat.le_self_pow (hf₀ p).ne' p.1.asIdeal.absNorm
    have hf : (1 : ℝ) ≤ floor p := by exact_mod_cast (hf₀ p)
    have hden : (1 : ℝ) ≤ (Module.finrank ℚ F : ℝ) * floor p := by
      simpa using mul_le_mul hd hf (by norm_num) (by positivity)
    calc
      _ ≤ primeEulerLog (p.1.asIdeal.absNorm ^ floor p) s :=
        div_le_self (primeEulerLog_nonneg (hp.trans_le hq) (by linarith)) hden
      _ ≤ _ := primeEulerLog_antitone hp hq (by linarith)

theorem hasSum_signed_floorContribution {ι : Type*} [Fintype ι] (sigma c : ι → ℝ)
    (hs : ∀ i, 1 < sigma i) (floor : FreeBasePrime F selected → ℕ)
    (hf₀ : ∀ p, 0 < floor p) :
    HasSum (fun p => floorContribution F (signedEulerWeight sigma c) p.1 (floor p))
      (∑ i, c i * signedFloorSum F selected floor (sigma i)) := by
  simpa only [floorContribution, div_eq_inv_mul, signedFloorSum] using
    hasSum_signedEulerWeight sigma c (fun p : FreeBasePrime F selected => p.1.asIdeal.absNorm ^ floor p)
      (fun p => ((Module.finrank ℚ F : ℝ) * floor p)⁻¹) (fun i => by
        simpa only [floorContribution, div_eq_inv_mul] using
          summable_floorContribution F selected floor hf₀ (hs i))

/-- Regrouping by the base prime of a free prime in the extension. -/
private def freePrimeFiberEquiv (p : FreeBasePrime F selected) :
    {P : FreeExtensionPrime F K selected //
      (⟨P.1.under (𝓞 F), P.2⟩ : FreeBasePrime F selected) = p} ≃ PrimeFiber F K p.1 where
  toFun P := ⟨P.1.1, congrArg Subtype.val P.2⟩
  invFun P := ⟨⟨P.1, by rw [P.2]; exact p.2⟩, Subtype.ext P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regrouping by norm of a free prime in the extension. -/
private def freePrimeNormFiberEquiv (q : ℕ) :
    {P : FreeExtensionPrime F K selected // P.1.asIdeal.absNorm = q} ≃
      {P : PrimeNormFiber K q // P.1.under (𝓞 F) ∉ selected} where
  toFun P := ⟨⟨P.1.1, P.2⟩, P.1.2⟩
  invFun P := ⟨⟨P.1.1, P.2⟩, P.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The normalized sum over primes above unselected base primes. -/
def freeKernelMass (k : ℕ → ℝ) : ℝ :=
  (∑' P : FreeExtensionPrime F K selected, k P.1.asIdeal.absNorm) / (Module.finrank ℚ K : ℝ)

omit [NumberField F] in
private theorem freeKernelMass_hasSum_by_norm {k : ℕ → ℝ}
    (hsum : Summable (fun P : FreeExtensionPrime F K selected => k P.1.asIdeal.absNorm)) :
    HasSum (fun q : ℕ => (normalizedPrimeNormCount K q - selectedPrimeNormCount F K selected q) * k q)
      (freeKernelMass F K selected k) := by
  have hn := (hsum.hasSum.tsum_fiberwise
    (fun P : FreeExtensionPrime F K selected => P.1.asIdeal.absNorm)).div_const (Module.finrank ℚ K : ℝ)
  refine hn.congr_fun (fun q => ?_)
  rw [normalizedPrimeNormCount_sub_selected]
  symm
  change ((∑' P : {P : FreeExtensionPrime F K selected // P.1.asIdeal.absNorm = q},
    k P.1.1.asIdeal.absNorm) / (Module.finrank ℚ K : ℝ)) = _
  rw [tsum_congr (fun P => congrArg k P.2), tsum_const, nsmul_eq_mul,
    Nat.card_congr (freePrimeNormFiberEquiv F K selected q)]
  exact (div_mul_eq_mul_div _ _ _).symm

private theorem freeKernelMass_hasSum_by_base {k : ℕ → ℝ}
    (hsum : Summable (fun P : FreeExtensionPrime F K selected => k P.1.asIdeal.absNorm)) :
    HasSum (fun p : FreeBasePrime F selected =>
      (∑ P : PrimeFiber F K p.1, k P.1.asIdeal.absNorm) / (Module.finrank ℚ K : ℝ))
      (freeKernelMass F K selected k) := by
  have hbase := (hsum.hasSum.tsum_fiberwise
    (fun P : FreeExtensionPrime F K selected => (⟨P.1.under (𝓞 F), P.2⟩ : FreeBasePrime F selected))).div_const
      (Module.finrank ℚ K : ℝ)
  refine hbase.congr_fun (fun p => ?_)
  have hp := ((freePrimeFiberEquiv F K selected p).tsum_eq
    (fun P : PrimeFiber F K p.1 => k P.1.asIdeal.absNorm)).symm
  rw [tsum_fintype] at hp
  exact congrArg (fun x : ℝ => x / (Module.finrank ℚ K : ℝ)) hp

set_option maxHeartbeats 800000 in
/-- Each finite subtotal of the actual free-prime kernel sum is bounded by
the same signed combination of floor sums. -/
theorem finite_freePrime_signed_weight_le_floors {ι : Type*} [Fintype ι]
    (sigma c : ι → ℝ) (hs : ∀ i, 1 < sigma i)
    {qmin : ℕ} {b : ℝ} (hk : SignedPrimeKernel qmin (signedEulerWeight sigma c) b)
    (floor : FreeBasePrime F selected → ℕ) (hf₀ : ∀ p, 0 < floor p)
    (hmin : ∀ p, qmin ≤ p.1.asIdeal.absNorm ^ floor p)
    (hf : ∀ (p : FreeBasePrime F selected) (P : PrimeFiber F K p.1),
      floor p ≤ P.1.asIdeal.inertiaDeg (𝓞 F)) (J : Finset ℕ) :
    (∑ q ∈ J, (normalizedPrimeNormCount K (q + 2) - selectedPrimeNormCount F K selected (q + 2)) *
      signedEulerWeight sigma c (q + 2)) ≤ ∑ i, c i * signedFloorSum F selected floor (sigma i) := by
  let k := signedEulerWeight sigma c
  have hSall (i : ι) : Summable (fun P : FreeExtensionPrime F K selected =>
      primeEulerLog P.1.asIdeal.absNorm (sigma i)) :=
    (dedekindZeta_log_hasSum K (hs i)).summable.comp_injective
      (i := (Subtype.val : FreeExtensionPrime F K selected → HeightOneSpectrum (𝓞 K)))
      Subtype.val_injective
  have hs₁ : Summable (fun P : FreeExtensionPrime F K selected => k P.1.asIdeal.absNorm) := by
    simpa only [one_mul] using (hasSum_signedEulerWeight sigma c
      (fun P : FreeExtensionPrime F K selected => P.1.asIdeal.absNorm) (fun _ => 1)
      (fun i => by simpa only [one_mul] using hSall i)).summable
  have hn := freeKernelMass_hasSum_by_norm F K selected hs₁
  have hnonneg (q : ℕ) : 0 ≤ (normalizedPrimeNormCount K q - selectedPrimeNormCount F K selected q) * k q := by
    by_cases hq : q < qmin
    · rw [primeNormCount_eq_selected_of_lt (K := K) floor hq hmin hf, sub_self, zero_mul]
    · exact mul_nonneg (sub_nonneg.mpr (selectedPrimeNormCount_le F K selected q))
        (hk.nonneg _ (Nat.le_of_not_gt hq))
  have hbase := freeKernelMass_hasSum_by_base F K selected hs₁
  have hpoint (p : FreeBasePrime F selected) :
      (∑ P : PrimeFiber F K p.1, k P.1.asIdeal.absNorm) / (Module.finrank ℚ K : ℝ) ≤
        floorContribution F k p.1 (floor p) :=
    normalized_primeFiber_signed_weight_le_floor F K hk p.1 (hf₀ p) (hmin p) (hf p)
  calc
    _ ≤ freeKernelMass F K selected k := by
      have h := (hn.summable.sum_le_tsum (J.image (· + 2)) (fun q _ => hnonneg q)).trans_eq hn.tsum_eq
      have hi : Set.InjOn (fun q : ℕ => q + 2) J := fun _ _ _ _ h => Nat.add_right_cancel h
      rw [Finset.sum_image hi] at h
      exact h
    _ ≤ _ := hasSum_le hpoint hbase (hasSum_signed_floorContribution F selected sigma c hs floor hf₀)

end Sums

end UnitDistance.NumberFieldAnalysis
