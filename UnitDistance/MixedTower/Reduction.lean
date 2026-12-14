module

public import UnitDistance.MixedTower.Transfer
public import UnitDistance.MixedTower.Zeta.Completion
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

@[expose] public section
set_option backward.privateInPublic true

set_option autoImplicit false
set_option maxHeartbeats 1500000

/-!
# The mixed tower reduction with the critical-line theorem

The instantiation of critical_line_of_comparison is the one in
openai/math, lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean.
See third-party/openai-math for the exact revision and the local port.
-/

noncomputable section
open NumberField Filter
namespace UnitDistance.MixedTower

open OAI.NumberTheory.ExtendedRiemannHypothesis in
theorem online (K : Type) [Field K] [NumberField K] : Octic.Critical.OnLine K := by
  have h := critical_line_of_comparison Primes.primeTarget hasDigitPrimes
    arithmeticBound gainLowerBound
  obtain ⟨g,hd,h1,hg,hz⟩ := h K
  exact Zeta.online K hd h1 hg hz

theorem improves_of_arithmetic (Ks : ℕ → Type)
    [∀ j, Field (Ks j)] [∀ j, NumberField (Ks j)]
    (φ : ∀ j, Ks j →+* ℂ) (c : ∀ j, Gal(Ks j/ℚ))
    (hdegree : Tendsto (fun j => Module.finrank ℚ (Ks j)) atTop atTop)
    (h : ∀ j, Selective.Output (Ks j) (φ j) (c j)) :
    Research.ImprovesChenWang (104482417 / 100000000) :=
  improves_of_layers Ks φ c hdegree h (fun j => online (Ks j))

end UnitDistance.MixedTower
