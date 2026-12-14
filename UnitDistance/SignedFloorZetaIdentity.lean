module

public import UnitDistance.SignedPrimeFloors
public import UnitDistance.NonGaloisPrimeTypes

@[expose] public section
set_option backward.privateInPublic true

/-!
# Exact zeta identities for the signed floor sums

The selected prime fibers and the changes to the residue-degree floors are
subtracted as equalities, before combining the different abscissae. This is
the arithmetic identity behind `dh:floor-sum` in the manuscript. The actual
local types and the finite list of changed floors are explicit inputs.
-/

noncomputable section
open NumberField IsDedekindDomain
open scoped BigOperators

namespace UnitDistance.NumberFieldAnalysis

variable (B E : Type*) [Field B] [NumberField B] [Field E] [NumberField E] [Algebra B E]

/-- The actual degree-normalized Euler logarithm above one base prime. -/
def normalizedEulerFiber (p : HeightOneSpectrum (𝓞 B)) (s : ℝ) : ℝ :=
  (∑ P : PrimeFiber B E p, primeEulerLog P.1.asIdeal.absNorm s) / (Module.finrank ℚ E : ℝ)

theorem normalizedEulerFiber_hasSum {s : ℝ} (hs : 1 < s) :
    HasSum (fun p => normalizedEulerFiber B E p s)
      (Real.log (dedekindZeta E s).re / (Module.finrank ℚ E : ℝ)) := by
  have h := ((dedekindZeta_log_hasSum E hs).tsum_fiberwise
    (HeightOneSpectrum.under (𝓞 B))).div_const (Module.finrank ℚ E : ℝ)
  change HasSum (fun p : HeightOneSpectrum (𝓞 B) =>
    (∑' P : PrimeFiber B E p, primeEulerLog P.1.asIdeal.absNorm s) / (Module.finrank ℚ E : ℝ)) _ at h
  simpa only [normalizedEulerFiber, tsum_fintype] using h

theorem normalizedEulerFiber_eq_unramified_floor
    (p : HeightOneSpectrum (𝓞 B)) (s : ℝ) {f : ℕ} (hf : 0 < f)
    (ht : ∀ P : PrimeFiber B E p,
      P.1.asIdeal.ramificationIdx (𝓞 B) = 1 ∧ P.1.asIdeal.inertiaDeg (𝓞 B) = f) :
    normalizedEulerFiber B E p s = floorContribution B (fun q => primeEulerLog q s) p f := by
  have hnorm (P : PrimeFiber B E p) : P.1.asIdeal.absNorm = p.asIdeal.absNorm ^ f := by
    let : P.1.asIdeal.IsPrime := P.1.isPrime
    let := primeFiber_liesOver B E p P
    rw [← Ideal.absNorm_pow_inertiaDeg p.asIdeal P.1.asIdeal, (ht P).2]
  have hc := primeFiber_card_mul_of_uniform B E p 1 f ht
  rw [one_mul] at hc
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have hcard : (Fintype.card (PrimeFiber B E p) : ℝ) = (Module.finrank B E : ℝ) / f :=
    (eq_div_iff hf'.ne').mpr (by exact_mod_cast hc)
  have hdeg : (Module.finrank ℚ E : ℝ) = (Module.finrank ℚ B : ℝ) * (Module.finrank B E : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ B E).symm
  have hB : (0 : ℝ) < Module.finrank ℚ B := by exact_mod_cast Module.finrank_pos
  have hrel : (0 : ℝ) < Module.finrank B E := by exact_mod_cast Module.finrank_pos
  unfold normalizedEulerFiber floorContribution
  simp only [hnorm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard, hdeg]
  field_simp

variable (selected : Finset (HeightOneSpectrum (𝓞 B)))

/-- Removing the selected fibers from the comparison field's actual zeta
value leaves its free-prime floor sum. -/
theorem signedFloorSum_eq_zeta_sub_selected {s : ℝ} (hs : 1 < s)
    (f : FreeBasePrime B selected → ℕ) (hf : ∀ p, 0 < f p)
    (ht : ∀ (p : FreeBasePrime B selected) (P : PrimeFiber B E p.1),
      P.1.asIdeal.ramificationIdx (𝓞 B) = 1 ∧ P.1.asIdeal.inertiaDeg (𝓞 B) = f p) :
    signedFloorSum B selected f s = Real.log (dedekindZeta E s).re / (Module.finrank ℚ E : ℝ) -
      ∑ p ∈ selected, normalizedEulerFiber B E p s := by
  have h := normalizedEulerFiber_hasSum B E hs
  have hp := h.summable.sum_add_tsum_subtype_compl selected
  rw [h.tsum_eq] at hp
  have he : (∑' p : FreeBasePrime B selected, normalizedEulerFiber B E p.1 s) =
      signedFloorSum B selected f s := by
    exact tsum_congr fun p => normalizedEulerFiber_eq_unramified_floor B E p.1 s (hf p) (ht p)
  rw [he] at hp
  linarith

/-- Replacing the floors at finitely many free primes subtracts exactly the
sum of their individual differences. Equality is needed for signed weights. -/
theorem signedFloorSum_eq_sub_corrections {s : ℝ} (hs : 1 < s)
    (f g : FreeBasePrime B selected → ℕ) (hf : ∀ p, 0 < f p) (hg : ∀ p, 0 < g p)
    (J : Finset (FreeBasePrime B selected)) (hJ : ∀ p ∉ J, f p = g p) :
    signedFloorSum B selected g s = signedFloorSum B selected f s -
      ∑ p ∈ J, (floorContribution B (fun q => primeEulerLog q s) p.1 (f p) -
        floorContribution B (fun q => primeEulerLog q s) p.1 (g p)) := by
  let D (p : FreeBasePrime B selected) :=
    floorContribution B (fun q => primeEulerLog q s) p.1 (f p) -
      floorContribution B (fun q => primeEulerLog q s) p.1 (g p)
  have h : (∑' p, D p) = ∑ p ∈ J, D p := tsum_eq_sum (s := J) (fun p hp => by
    dsimp only [D]
    rw [hJ p hp, sub_self])
  dsimp only [D] at h
  rw [(summable_floorContribution B selected f hf hs).tsum_sub
    (summable_floorContribution B selected g hg hs)] at h
  unfold signedFloorSum
  linarith

end UnitDistance.NumberFieldAnalysis
