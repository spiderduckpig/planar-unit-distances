module

public import UnitDistance.MixedTower.Layers.Counts
public import UnitDistance.Octic.Analytic.TowerEuler
public import Mathlib.LinearAlgebra.Dimension.Localization

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Local hypotheses for a selected subfield

Count the ramified places upstairs. Each prime upstairs contributes one
to the count downstairs times the relative degree, with an additional
one when the relative ramification index is two. No normality of the
middle field over the base is needed.
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

structure Profile (K : Type) [Field K] [NumberField K] [Algebra B K] [Algebra K E]
    [IsScalarTower B K E] (s : Splitting B E) : Prop where
  two : ∀ i (P : PrimeFiber B E (s.dy i)), P.1.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
    (P.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∨
      Groups.quaternion i = true ∧ P.1.asIdeal.ramificationIdx (𝓞 K) = 2 ∧
      P.1.asIdeal ^ 10 ∣ differentIdeal (𝓞 K) (𝓞 E))
  many : ∀ i, Groups.quaternion i = true →
    Fintype.card (PrimeFiber B E (s.dy i)) ≤
      64 * (Finset.univ.filter (fun P : PrimeFiber B E (s.dy i) =>
        P.1.asIdeal.ramificationIdx (𝓞 K) = 2)).card
  odd : ∀ v : Place B, v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 ∨
      v.asIdeal.absNorm = 49 → ∀ P : PrimeFiber B E v,
      P.1.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ P.1.asIdeal.inertiaDeg (𝓞 K) = 1

def localDegree (K : Type) [Field K] [Algebra K E] (P : Place E) : ℕ :=
  P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K)

theorem degree_sum (v : Place K) :
    (∑ P : PrimeFiber K E v, localDegree K P.1) = Module.finrank K E := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  let e : PrimeFiber K E v ≃ v.asIdeal.primesOver (𝓞 E) :=
    { toFun := fun P => ⟨P.1.asIdeal, P.1.isPrime, primeFiber_liesOver K E v P⟩
      invFun := fun Q => by
        have := Q.2.2
        exact ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q.1⟩,
          HeightOneSpectrum.ext Q.2.2.over.symm⟩
      left_inv := fun P => by apply Subtype.ext; rfl
      right_inv := fun _ => rfl }
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E,
    ← Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 E)]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem fiber_sum (v : Place B) :
    (∑ P : PrimeFiber B E v, localDegree K P.1) =
      Fintype.card (PrimeFiber B K v) * Module.finrank K E := by
  calc
    _ = ∑ x : Σ Q : PrimeFiber B K v, PrimeFiber K E Q.1, localDegree K x.2.1 :=
      (Fintype.sum_equiv (Octic.Credit.regroup B K E v) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp only [degree_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul]

theorem descend_f {v : Place B} {d : ℕ}
    (hE : ∀ P : PrimeFiber B E v, P.1.asIdeal.inertiaDeg (𝓞 B) = d)
    (hK : ∀ P : PrimeFiber B E v, P.1.asIdeal.inertiaDeg (𝓞 K) = 1)
    (Q : PrimeFiber B K v) : Q.1.asIdeal.inertiaDeg (𝓞 B) = d := by
  have hn : Nonempty (PrimeFiber K E Q.1) := by
    by_contra! hem
    have hh := degree_sum (E := E) Q.1
    rw [Fintype.sum_empty] at hh
    exact (Module.finrank_pos (R := K) (M := E)).ne hh
  obtain ⟨P⟩ := hn
  let P' := Octic.Credit.regroup B K E v ⟨Q,P⟩
  have e : P.1.asIdeal.inertiaDeg (𝓞 K) = 1 := hK P'
  have he : P.1.asIdeal.absNorm = v.asIdeal.absNorm ^ d := by
    change P'.1.asIdeal.absNorm = _
    rw [norm_fiber P',hE]
  rw [norm_fiber P,e,pow_one,norm_fiber Q] at he
  exact Nat.pow_right_injective (primeIdeal_absNorm_gt_one B v) he

end UnitDistance.MixedTower.Selective.Arithmetic
