-- Adapted from UnitDistance.Sqrt241.Geometry.FixedBaseBridge (see lean/NOTICE).
module

public import UnitDistance.MixedTower.Geometry.ArithmeticSequence
public import UnitDistance.MixedTower.Geometry.SIntegerWitnessGraph
public import UnitDistance.MixedTower.Geometry.RateCore
public import UnitDistance.Sqrt241.Geometry.GaloisFixedField
public import UnitDistance.MixedTower.Geometry.WitnessPrimePairs
public import UnitDistance.Sqrt241.Geometry.ImaginaryQuadraticContinuation
public import UnitDistance.MixedTower.Arithmetic.Conjugation
public import UnitDistance.MixedTower.Analytic.Residue
public import UnitDistance.MixedTower.Selective.Bounds
public import UnitDistance.MixedTower.Numerics.Margin
public import UnitDistance.Research.Benchmark
public import UnitDistance.RelativeHeckeRightHalfPlane
public import UnitDistance.HeckeQuadraticContinuation
public import UnitDistance.GaloisConjugationFixedField

@[expose] public section
set_option backward.privateInPublic true


/-!
# Arithmetic layers of the mixed tower imply the planar sequence bound

No normality assumption over ℚ or fixed base field is needed. The
Gaussian budget controls the relative residue directly.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

open NumberField NumberField.InfinitePlace Filter
open scoped Classical BigOperators

namespace UnitDistance.MixedTower

namespace SIntegerCRT
open UnitDistance.RelativeIdealCosets UnitDistance.RelativeUnits UnitDistance.NumberFieldAnalysis

/-- A family with residue cap `U` reaches the target whenever `U` is below
the threshold `Witness.ceiling` and the margin is positive. -/
theorem target_of_witnessFields_of_residueCap
    (hmargin : ∀ θ : ℝ, Witness.thetaMin ≤ θ →
      0 < Witness.margin θ - 4 * Witness.epsilon)
    (Fs Ks : ℕ → Type) (Ss : ℕ → Type*)
    [∀ j, Field (Fs j)] [∀ j, Field (Ks j)]
    [∀ j, NumberField (Fs j)] [∀ j, NumberField (Ks j)]
    [∀ j, Algebra (Fs j) (Ks j)]
    [∀ j, Algebra.IsQuadraticExtension (Fs j) (Ks j)]
    [∀ j, IsTotallyComplex (Ks j)] [∀ j, Fintype (Ss j)]
    (ι : (j : ℕ) → Ks j ≃ₐ[Fs j] Ks j)
    (D : (j : ℕ) → PrimePairFamily (ι j) (Ss j)) (v : (j : ℕ) → Ss j → Fin 4)
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Fs j)) atTop atTop)
    (hunr : ∀ᶠ j in atTop, FiniteUnramified (Fs j) (Ks j))
    (hι : ∀ᶠ j in atTop, ι j ≠ 1)
    (hb : ∀ᶠ j in atTop, 0 < nrRealPlaces (Fs j))
    (hQ : ∀ᶠ j in atTop, ∀ s,
      (Ideal.absNorm ((D j).prime (s, false)).asIdeal : ℝ) = Witness.residueCard (v j s))
    (hmultiplicity : ∀ᶠ j in atTop, ∀ a,
      (Fintype.card {s // v j s = a} : ℝ) *
        ((Witness.effectiveIndex a : ℝ) * Witness.residueDegree a) = Module.finrank ℚ (Fs j))
    (hdisc : ∀ᶠ j in atTop, Real.log (rootDiscriminant (Fs j)) ≤ Witness.logRD)
    (U : ℝ)
    (hresidue : ∀ᶠ j in atTop,
      Real.log (relativeResidue (Ks j) (Fs j)) /
        (Module.finrank ℚ (Fs j) : ℝ) ≤ U)
    (hsignature : ∀ᶠ j in atTop, Witness.thetaMin ≤ signatureRatio (Fs j))
    (hU : U < Witness.ceiling) : Target := by
  have hd : Tendsto (fun j => (Module.finrank ℚ (Fs j) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hdegree
  have hepsilon : 0 < Witness.epsilon := by norm_num [Witness.epsilon]
  have hlarge : ∀ᶠ j in atTop,
      4 * Witness.mixedEnergyVarianceConstant ≤
        Witness.epsilon^2 * (Module.finrank ℚ (Fs j) : ℝ) := by
    filter_upwards [tendsto_atTop.mp hd
      (4 * Witness.mixedEnergyVarianceConstant / Witness.epsilon^2)] with j hj
    have h := (div_le_iff₀ (sq_pos_of_pos hepsilon)).mp hj
    simpa only [mul_comm] using h
  apply target_of_eventual_exponential_graphs _ hd
    (sub_pos.mpr hU) (show 0 < (2 : ℝ)^(3 + increment) by positivity)
  filter_upwards [hunr, hι, hb, hQ, hmultiplicity, hdisc, hresidue,
    hsignature, hlarge] with j hu hi hb hq hm hdiscj hres hs hl
  obtain ⟨V, _, hV⟩ := witnessSInteger_exponential_graph hu hi hb (D j) (v j)
    hq hm hdiscj hepsilon hl
  refine ⟨V, le_trans ?_ hV⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (degree_pos_real (F := Fs j)).le
  exact MixedTower.RelativeUnits.fixedBaseGap_le_arithmeticRate hmargin
    (F := Fs j) (K := Ks j) hdiscj hres hs

end SIntegerCRT

open NumberField.ComplexEmbedding NumberFieldAnalysis RelativeIdealCosets
open Research

theorem improves_of_target (h : Target) : ImprovesChenWang (104482417 / 100000000) := by
  refine ⟨by decide +kernel, ?_⟩
  unfold SequenceLowerBound
  push_cast
  exact h

theorem improves_of_layers (Ks : ℕ → Type)
    [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (φ : ∀ j, Ks j →+* ℂ) (c : ∀ j, Gal(Ks j/ℚ))
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (h : ∀ j, Selective.Output (Ks j) (φ j) (c j))
    (hz : ∀ j, Octic.Critical.OnLine (Ks j)) :
    ImprovesChenWang (104482417 / 100000000) := by
  apply improves_of_target
  have hc := fun j => (h j).conj
  choose a i r b ha hi hr hb using fun j => (h j).roots
  have hc1 (j : ℕ) : c j ≠ 1 :=
    (isConj_ne_one_iff (hc j)).mpr (no_real (i j) (hi j) (φ j))
  let Fs : ℕ → Type := fun j => GaloisConjugation.fixedField (Ks j) (c j)
  let : ∀ j, Algebra (Fs j) (Ks j) := fun _ => by
    dsimp only [Fs]
    infer_instance
  have hquad (j : ℕ) : Module.finrank (Fs j) (Ks j) = 2 :=
    GaloisConjugation.relativeDegree_eq_two (φ j) (c j) (hc j) (hc1 j)
  let : ∀ j, Algebra.IsQuadraticExtension (Fs j) (Ks j) := fun j => ⟨hquad j⟩
  let : ∀ j, IsTotallyComplex (Ks j) := fun j => complex (i j) (hi j)
  let ι : ∀ j, Ks j ≃ₐ[Fs j] Ks j := fun j =>
    Sqrt241.GaloisConjugation.fixedAutomorphism (c j)
  have hι : ∀ j, ι j ≠ 1 := fun j => fixed_ne_one (c j) (hc1 j)
  have htrim (j : ℕ) : ∃ T : Selective.Depth.TrimData (ι j), T.Good Witness.effectiveIndex := by
    refine Selective.Depth.exists_trim_of_counts (ι j) (hι j) ?_
      ((h j).fixed_dvd (Fs j) (hquad j)) (h j).lower
    intro w
    exact Witness.moves (φ j) (c j) (hc j) (a j) (i j) (r j) (b j)
      (ha j) (hi j) (hr j) (hb j) w
  choose T hT using htrim
  have hdegreeF : Tendsto (fun j => Module.finrank ℚ (Fs j)) atTop atTop :=
    GaloisConjugation.fixedField_degree_tendsto Ks φ c hc hc1 hdegree
  have hunr (j : ℕ) : FiniteUnramified (Fs j) (Ks j) :=
    unramified (φ j) (c j) (hc j) (hc1 j) (r j) (i j) (hr j) (hi j)
  have hdisc (j : ℕ) : Real.log (rootDiscriminant (Fs j)) ≤ Witness.logRD := by
    rw [← rootDiscriminant_eq_of_finiteUnramified (Fs j) (Ks j) (hunr j)]
    exact (h j).disc
  have hcomp : ∀ eta : ℝ, 0 < eta → ∀ᶠ j in atTop,
      relativeCompletedReal (Ks j) (Fs j) Witness.logRD 1 ≤
        relativeCompletedReal (Ks j) (Fs j) Witness.logRD (1 + eta) := by
    intro eta heta
    refine .of_forall fun j => ?_
    obtain ⟨L, hL, hfactor⟩ :=
      entire (φ j) (c j) (hc j) (hc1 j) (r j) (i j) (hr j) (hi j)
    exact relativeCompletedReal_monotoneOn_of_unramified_entire_factor
      (Ks j) (Fs j) (hquad j) (hunr j) hL hfactor (hdisc j)
      (by simp) (by change 1 ≤ 1 + eta; linarith) (by linarith)
  have hres := Analytic.residue Ks Fs hquad hdegree
    (fun j => IsTotallyComplex.nrRealPlaces_eq_zero (Ks j))
    (fun j => (h j).disc) (fun j => (h j).upper) (fun j => (h j).sparse) hz hcomp
  refine SIntegerCRT.target_of_witnessFields_of_residueCap ?_ Fs Ks
    (fun j => (T j).index) ι (fun j => (T j).D) (fun j => (T j).v) hdegreeF
    (.of_forall hunr) (.of_forall hι)
    (.of_forall fun j => GaloisConjugation.nrRealPlaces_pos (φ j) (c j) (hc j))
    (.of_forall fun j => (hT j).norm) (.of_forall fun j => (hT j).multiplicity)
    (.of_forall hdisc) (304971/100000000) (hres.mono fun _ h' => h'.le)
    (.of_forall fun j => (h j).sig)
    (by norm_num [Witness.ceiling])
  · intro θ hθ
    exact lt_trans (by norm_num) (Witness.Bounds.uniform_margin θ hθ)

end UnitDistance.MixedTower
