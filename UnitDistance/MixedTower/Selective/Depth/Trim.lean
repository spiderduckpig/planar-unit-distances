module

public import UnitDistance.MixedTower.Geometry.WitnessPrimePairs

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Choosing exact multiplicities from lower bounds for prime counts

Choose the required number of conjugate pairs independently at each norm.
Restricting the entire pairs preserves both conjugacy and distinctness.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField IsDedekindDomain
open UnitDistance.RelativeIdealCosets UnitDistance.NumberFieldAnalysis
open scoped Classical

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K]

structure TrimData (ι : K ≃ₐ[F] K) where
  index : Type
  fintype : Fintype index
  D : PrimePairFamily ι index
  v : index → Fin 4

attribute [instance] TrimData.fintype

structure TrimData.Good {ι : K ≃ₐ[F] K} (T : TrimData ι) (w : Fin 4 → ℝ) : Prop where
  norm : ∀ s, (Ideal.absNorm (T.D.prime (s,false)).asIdeal : ℝ) = Witness.residueCard (T.v s)
  multiplicity : ∀ a, (Fintype.card {s // T.v s = a} : ℝ) *
    (w a * Witness.residueDegree a) = Module.finrank ℚ F

private def fiberEquiv (m : Fin 4 → ℕ) (a : Fin 4) :
    {s : Σ b, Fin (m b) // s.1 = a} ≃ Fin (m a) where
  toFun s := s.2 ▸ s.1.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv s := by rcases s with ⟨⟨b,x⟩,h⟩; cases h; rfl
  right_inv x := rfl

theorem exists_trim (ι : K ≃ₐ[F] K) (hι : ι ≠ 1) (w : Fin 4 → ℝ)
    (hfree : ∀ a, ∀ P : PrimeNormFiber K (Witness.primeNorm a),
      conjugateIdeal ι P.1.asIdeal ≠ P.1.asIdeal)
    (hc : ∀ a, ∃ m : ℕ, (m : ℝ) * (w a * Witness.residueDegree a) = Module.finrank ℚ F ∧
      2 * m ≤ primeNormCount K (Witness.primeNorm a)) :
    ∃ T : TrimData ι, T.Good w := by
  choose m hm hc' using hc
  have h (a : Fin 4) :
      Nonempty (Fin (m a) ↪ NormPairIndex ι hι (Witness.primeNorm a)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin]
    have hk := hc' a
    rw [← normPairIndex_card_mul_two ι hι _ (hfree a)] at hk
    omega
  let f := fun a => Classical.choice (h a)
  let S := Σ a, Fin (m a)
  let e : S → Witness.ActualPrimePairIndex ι hι := fun s => ⟨s.1,f s.1 s.2⟩
  have he : Function.Injective e := by
    rintro ⟨a,x⟩ ⟨b,y⟩ hxy
    have hab : a = b := congrArg Sigma.fst hxy
    subst b
    have hxy' : f a x = f a y := (Sigma.mk.inj hxy).2.eq
    rw [(f a).injective hxy']
  let A := Witness.actualPrimePairs ι hι
  let D : PrimePairFamily ι S := {
    prime := fun p => A.prime (e p.1,p.2)
    partner := fun s => A.partner (e s)
    distinct := by
      intro x y hxy
      have hp : (e x.1,x.2) = (e y.1,y.2) := A.distinct hxy
      have hb := congrArg Prod.snd hp
      exact Prod.ext (he (congrArg Prod.fst hp)) hb }
  refine ⟨⟨S,inferInstance,D,Sigma.fst⟩,fun s => Witness.actualPrimePairs_norm ι hι (e s),?_⟩
  intro a
  change (Fintype.card {s : Σ b, Fin (m b) // s.1 = a} : ℝ) * _ = _
  rw [Fintype.card_congr (fiberEquiv m a),Fintype.card_fin]
  exact hm a

/-- Counts on the quadratic extension give a whole number of pairs in each row. -/
theorem trim_counts (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K] (hd : 2^21 ∣ Module.finrank ℚ F)
    (hc : ∀ a, (![1/32,1/16,1/4,321/2097152] : Fin 4 → ℝ) a ≤
      normalizedPrimeNormCount K (Witness.primeNorm a)) :
    ∀ a, ∃ m : ℕ, (m : ℝ) *
      ((![8,8,1,262144/321] : Fin 4 → ℝ) a * Witness.residueDegree a) =
        Module.finrank ℚ F ∧ 2 * m ≤ primeNormCount K (Witness.primeNorm a) := by
  obtain ⟨d,hd⟩ := hd
  have hdeg : Module.finrank ℚ K = Module.finrank ℚ F * 2 := by
    rw [← Module.finrank_mul_finrank ℚ F K,Algebra.IsQuadraticExtension.finrank_eq_two F K]
  have hp : 0 < (Module.finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  intro a
  let m := (![65536,131072,524288,321] : Fin 4 → ℕ) a * d
  refine ⟨m,?_,?_⟩
  · rw [hd]
    fin_cases a <;> norm_num [m,Witness.residueDegree] <;> ring
  · have h := (le_div_iff₀ hp).mp (hc a)
    rw [hdeg,hd] at h
    have he : ((2 * m : ℕ) : ℝ) = (![1/32,1/16,1/4,321/2097152] : Fin 4 → ℝ) a *
        ((2^21*d*2 : ℕ) : ℝ) := by
      fin_cases a <;> norm_num [m] <;> ring
    exact_mod_cast he.le.trans h

theorem exists_trim_of_counts (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)
    (hfree : ∀ a, ∀ P : PrimeNormFiber K (Witness.primeNorm a),
      conjugateIdeal ι P.1.asIdeal ≠ P.1.asIdeal)
    (hd : 2^21 ∣ Module.finrank ℚ F)
    (hc : ∀ a, (![1/32,1/16,1/4,321/2097152] : Fin 4 → ℝ) a ≤
      normalizedPrimeNormCount K (Witness.primeNorm a)) :
    ∃ T : TrimData ι, T.Good ![8,8,1,262144/321] :=
  exists_trim ι hι _ hfree (trim_counts F K hd hc)

end UnitDistance.MixedTower.Selective.Depth
