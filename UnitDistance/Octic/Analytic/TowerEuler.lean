module

public import UnitDistance.SignedFloorZetaIdentity
public import UnitDistance.Sqrt241.Analytic.Fibers
public import UnitDistance.Octic.Analytic.Euler

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-!
# Local monotonicity in a tower of number fields

No normality of the middle field over the rationals is needed. The finite
loss is computed on fibers over B before summing the Euler logarithm.
-/

noncomputable section
open NumberField IsDedekindDomain
namespace UnitDistance.Octic.Credit
open NumberFieldAnalysis Sqrt241.Analytic

variable (B N K : Type*) [Field B] [NumberField B] [Field N] [NumberField N]
  [Field K] [NumberField K] [Algebra B N] [Algebra B K] [Algebra N K] [IsScalarTower B N K]

omit [NumberField B] [NumberField N] [NumberField K] in
theorem under_under (P : HeightOneSpectrum (𝓞 K)) :
    (P.under (𝓞 N)).under (𝓞 B) = P.under (𝓞 B) := by
  apply HeightOneSpectrum.ext
  exact Ideal.under_under (A := 𝓞 B) (B := 𝓞 N) P.asIdeal

def regroup (p : HeightOneSpectrum (𝓞 B)) :
    (Σ P : PrimeFiber B N p, PrimeFiber N K P.1) ≃ PrimeFiber B K p where
  toFun x := ⟨x.2.1, by rw [← under_under B N K,x.2.2,x.1.2]⟩
  invFun P := ⟨⟨P.1.under (𝓞 N),(under_under B N K P.1).trans P.2⟩,⟨P.1,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨P,hP⟩,Q,hQ⟩
    change Q.under (𝓞 N) = P at hQ
    subst P
    rfl
  right_inv := fun _ => rfl

theorem local_mono (p : HeightOneSpectrum (𝓞 B)) {s : ℝ} (hs : 0 < s) :
    normalizedEulerFiber B K p s ≤ normalizedEulerFiber B N p s := by
  have hn : (0 : ℝ) < Module.finrank ℚ N := by exact_mod_cast Module.finrank_pos
  have hrel : (0 : ℝ) < Module.finrank N K := by exact_mod_cast Module.finrank_pos
  have hdeg : (Module.finrank ℚ K : ℝ) =
      (Module.finrank ℚ N : ℝ) * (Module.finrank N K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ N K).symm
  have ha : (∑ Q : PrimeFiber B K p, primeEulerLog Q.1.asIdeal.absNorm s) ≤
      (Module.finrank N K : ℝ) * ∑ P : PrimeFiber B N p, primeEulerLog P.1.asIdeal.absNorm s := by
    calc
      _ = ∑ x : Σ P : PrimeFiber B N p, PrimeFiber N K P.1,
          primeEulerLog x.2.1.asIdeal.absNorm s :=
        (Fintype.sum_equiv (regroup B N K p) _ _ (fun _ => rfl)).symm
      _ ≤ _ := by
        rw [Fintype.sum_sigma,Finset.mul_sum]
        exact Finset.sum_le_sum fun P _ => primeFiber_log_sum_le N K P.1 hs
  unfold normalizedEulerFiber
  rw [hdeg]
  exact (div_le_div_of_nonneg_right ha (mul_pos hn hrel).le).trans (le_of_eq (by field_simp))

theorem local_floor (p : HeightOneSpectrum (𝓞 B)) {s : ℝ} (hs : 0 < s)
    {f : ℕ} (hf : 0 < f)
    (ht : ∀ P : PrimeFiber B K p, f ≤ P.1.asIdeal.inertiaDeg (𝓞 B)) :
    normalizedEulerFiber B K p s ≤ floorContribution B (fun q => primeEulerLog q s) p f := by
  have hfpos : (0 : ℝ) < f := by exact_mod_cast hf
  have hB : (0 : ℝ) < Module.finrank ℚ B := by exact_mod_cast Module.finrank_pos
  have hrel : (0 : ℝ) < Module.finrank B K := by exact_mod_cast Module.finrank_pos
  have hdeg : (Module.finrank ℚ K : ℝ) =
      (Module.finrank ℚ B : ℝ) * (Module.finrank B K : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ B K).symm
  have hc : (Fintype.card (PrimeFiber B K p) : ℝ) * f ≤ Module.finrank B K := by
    exact_mod_cast primeFiber_card_mul_le_of_floor B K p f ht
  have hn := Nat.one_lt_pow hf.ne' (primeIdeal_absNorm_gt_one B p)
  unfold normalizedEulerFiber floorContribution
  rw [hdeg]
  calc
    _ ≤ ((Module.finrank B K : ℝ) / f * primeEulerLog (p.asIdeal.absNorm^f) s) /
        ((Module.finrank ℚ B : ℝ) * Module.finrank B K) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ∑ _ : PrimeFiber B K p, primeEulerLog (p.asIdeal.absNorm^f) s :=
          Finset.sum_le_sum fun P _ =>
            primeEulerLog_antitone hn (primeFiber_norm_ge_floor B K p P (ht P)) hs
        _ = (Fintype.card (PrimeFiber B K p) : ℝ) *
            primeEulerLog (p.asIdeal.absNorm^f) s := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hfpos).mpr hc)
          (primeEulerLog_nonneg hn hs)
    _ = _ := by field_simp

def truncated (S : Finset (HeightOneSpectrum (𝓞 B))) (s : ℝ) : ℝ :=
  Real.log (dedekindZeta K s).re / (Module.finrank ℚ K : ℝ) -
    ∑ p ∈ S, normalizedEulerFiber B K p s

theorem finite_drop {S J : Finset (HeightOneSpectrum (𝓞 B))} (hd : Disjoint S J)
    {s : ℝ} (hs : 1 < s) :
    truncated B K S s ≤ truncated B N S s -
      ∑ p ∈ J, (normalizedEulerFiber B N p s - normalizedEulerFiber B K p s) := by
  classical
  have h := (normalizedEulerFiber_hasSum B N hs).sub (normalizedEulerFiber_hasSum B K hs)
  have hle := h.summable.sum_le_tsum (S ∪ J) fun p _ =>
    sub_nonneg.mpr (local_mono B N K p (by linarith : 0 < s))
  rw [h.tsum_eq,Finset.sum_union hd,Finset.sum_sub_distrib] at hle
  unfold truncated
  linarith

end UnitDistance.Octic.Credit
