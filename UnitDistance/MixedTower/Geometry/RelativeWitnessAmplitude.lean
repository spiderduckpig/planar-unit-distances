-- Adapted from UnitDistance.Sqrt241.Geometry.RelativeWitnessAmplitude (see lean/NOTICE).
module

public import UnitDistance.RelativeWitnessAmplitude
public import UnitDistance.MixedTower.Geometry.RelativeArithmeticAmplitude
public import UnitDistance.MixedTower.Geometry.TensorFiniteFunctional
public import UnitDistance.MixedTower.Target
public import UnitDistance.MixedTower.Witness

@[expose] public section
set_option backward.privateInPublic true

/-! Copy of `UnitDistance.RelativeWitnessAmplitude` for the witness `UnitDistance.MixedTower.Witness`:
only its witness-dependent declarations, moved to `UnitDistance.MixedTower`;
generic declarations are used from the original. -/
set_option autoImplicit false


/-! # Exact arithmetic amplitude of the actual finite-shell witness -/

noncomputable section
open NumberField NumberField.InfinitePlace
namespace UnitDistance.MixedTower.RelativeUnits
open UnitDistance.NumberFieldAnalysis

variable {F K : Type} [Field F] [Field K] [NumberField F] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [IsTotallyComplex K]
  {S : Type*} [Fintype S]

theorem witnessArithmeticAmplitude_eq_exp (hunr : FiniteUnramified F K)
    (ι : K ≃ₐ[F] K) (hι : ι ≠ 1) (hb : 0 < nrRealPlaces F)
    (v : S → Fin 4)
    (hmultiplicity : ∀ a, (Fintype.card {s // v s = a} : ℝ)*
      ((Witness.effectiveIndex a : ℝ)*Witness.residueDegree a) = Module.finrank ℚ F)
    (ε : ℝ) :
    arithmeticAmplitude ι (Witness.tensorFiniteFunctional v) ε =
      Real.exp ((Module.finrank ℚ F:ℝ)*arithmeticRate F K Witness.finiteProfit ε)/
        (2:ℝ)^(3+increment) := by
  rw [arithmeticAmplitude_eq_exp hunr ι hι hb (Witness.tensorFiniteFunctional_pos v),
    Witness.log_tensorFiniteFunctional_div_degree v (RelativeUnits.degree_pos_real (F := F)).ne' hmultiplicity]


end UnitDistance.MixedTower.RelativeUnits
