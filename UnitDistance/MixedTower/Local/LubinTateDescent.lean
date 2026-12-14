module

public import UnitDistance.MixedTower.Local.Descent
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveUniformizer

@[expose] public section

/-!
# Invariance of the primitive polynomial under the unramified action
-/

noncomputable section

namespace UnitDistance.MixedTower.Local
open LubinTate Polynomial LocalFieldTheory LocalFieldTheory.DiscreteValuationField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    {F : LocalField L}
    {π : F.valuationSubring}

theorem level_minpoly_fixed
    (hπ : F.toCompleteDVF.valuation.IsUniformizer (π : L))
    (σ : Gal(L/K)) (h : σ (π : L) = π) (n : ℕ) :
    (minpoly L (standardLubinTateLevelPowerBasis hπ n).gen).map σ.toRingHom =
      minpoly L (standardLubinTateLevelPowerBasis hπ n).gen := by
  let j := algebraMap F.valuationSubring L
  have hc : σ.toRingHom (j π) = j π := h
  have he : ((standardLubinTatePolynomialIterate F π n).map j).map σ.toRingHom =
      (standardLubinTatePolynomialIterate F π n).map j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show standardLubinTatePolynomialIterate F π (n+1) =
        (standardLubinTatePolynomial F π).comp (standardLubinTatePolynomialIterate F π n)
          from Function.iterate_succ_apply' _ _ _, Polynomial.map_comp, Polynomial.map_comp, ih]
      simp only [standardLubinTatePolynomial, Polynomial.map_add, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_mul, Polynomial.map_C, hc]
  rw [standardLubinTateLevelPowerBasis_minpoly, standardLubinTatePrimitivePolynomialOverField]
  change ((standardLubinTatePrimitivePolynomial F π n).map j).map σ.toRingHom = _
  simp only [standardLubinTatePrimitivePolynomial, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, hc, he]
  rfl

end UnitDistance.MixedTower.Local

