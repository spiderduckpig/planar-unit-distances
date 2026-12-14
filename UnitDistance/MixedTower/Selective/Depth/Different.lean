module

public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.Basic

@[expose] public section

/-!
# A congruence forces divisibility of the global different

If a group of automorphisms acts trivially modulo I, then the trace
of each element of the inverse ideal preserves the trace-zero part
of I. As soon as the group is nontrivial this gives an integrality
test on the trace. Passing to a cyclic subgroup handles a single
nonidentity automorphism.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField IsDedekindDomain IntermediateField
open scoped nonZeroDivisors Pointwise

variable {K E : Type} [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E] [IsGalois K E]

theorem trace_difference (I : Ideal (𝓞 E)) (hI : I ≠ ⊥)
    (h : ∀ σ : Gal(E/K), ∀ x : 𝓞 E, σ • x - x ∈ I)
    (d : E) (hd : d ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹)
    (x : 𝓞 E) (hx : x ∈ I) (ht : Algebra.trace K E (x : E) = 0) :
    ∃ y ∈ I, (y : E) = Algebra.trace K E d • (x : E) := by
  classical
  have hi (σ : Gal(E/K)) : σ⁻¹ • x ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem (h σ⁻¹ x) hx
  have aux (σ : Gal(E/K)) : ∃ z : 𝓞 E, (z : E) = d * σ⁻¹ (x:E) := by
    apply (FractionalIdeal.mem_one_iff (𝓞 E)⁰).mp
    apply (FractionalIdeal.mem_inv_iff (FractionalIdeal.coeIdeal_ne_zero.mpr hI)).mp hd
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨σ⁻¹ • x,hi σ,rfl⟩
  choose z hz using aux
  refine ⟨∑ σ : Gal(E/K), (σ • z σ - z σ), I.sum_mem (fun σ _ => h σ _),?_⟩
  have h0 : ∑ σ : Gal(E/K), σ⁻¹ (x:E) = 0 := by
    rw [Fintype.sum_equiv (Equiv.inv (Gal(E/K))) (fun σ => σ⁻¹ (x:E)) (fun σ => σ (x:E)) (fun _ => rfl),
      ← trace_eq_sum_automorphisms,ht,map_zero]
  change algebraMap (𝓞 E) E _ = _
  rw [map_sum,Algebra.smul_def,trace_eq_sum_automorphisms,Finset.sum_mul]
  calc
    _ = ∑ σ : Gal(E/K), (σ d * (x:E) - d * σ⁻¹ (x:E)) := by
      apply Finset.sum_congr rfl
      intro σ _
      change σ (z σ : E) - (z σ : E) = _
      rw [hz,map_mul]
      simp
    _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,h0,mul_zero,sub_zero]

theorem trace_integral (I : Ideal (𝓞 E)) (hI : I ≠ ⊥)
    (h : ∀ σ : Gal(E/K), ∀ x : 𝓞 E, σ • x - x ∈ I)
    (τ : Gal(E/K)) (hτ : τ ≠ 1)
    (d : E) (hd : d ∈ (I : FractionalIdeal (𝓞 E)⁰ E)⁻¹) :
    IsIntegral ℤ (Algebra.trace K E d) := by
  let j := (Algebra.linearMap (𝓞 E) E).restrictScalars ℤ
  let W := (I.restrictScalars ℤ).map j ⊓ LinearMap.ker ((Algebra.trace K E).restrictScalars ℤ)
  have hn : W ≠ ⊥ := by
    intro hw
    have ha (x : 𝓞 E) : τ (x:E) = x := by
      have hm : τ (x:E) - (x:E) ∈ W :=
        ⟨⟨τ • x - x,h τ x,rfl⟩,show Algebra.trace K E (τ (x:E) - (x:E)) = 0 by
          rw [map_sub,Algebra.trace_eq_of_algEquiv,sub_self]⟩
      rw [hw,Submodule.mem_bot] at hm
      exact sub_eq_zero.mp hm
    apply hτ
    apply AlgEquiv.ext
    intro x
    obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (𝓞 E) x
    rw [map_div₀,AlgEquiv.one_apply]
    exact congrArg₂ (· / ·) (ha a) (ha b)
  have hfg : W.FG :=
    (Submodule.FG.map j (IsNoetherian.noetherian (I.restrictScalars ℤ))).of_le inf_le_left
  apply isIntegral_of_smul_mem_submodule W hn hfg
  rintro _ ⟨⟨x,hx,rfl⟩,ht⟩
  refine ⟨trace_difference I hI h d hd x hx ht,?_⟩
  change Algebra.trace K E (Algebra.trace K E d • (x:E)) = 0
  rw [map_smul,show Algebra.trace K E (x:E) = 0 from ht,smul_zero]

theorem different_le (I : Ideal (𝓞 E)) (hI : I ≠ ⊥)
    (h : ∀ σ : Gal(E/K), ∀ x : 𝓞 E, σ • x - x ∈ I)
    (τ : Gal(E/K)) (hτ : τ ≠ 1) : differentIdeal (𝓞 K) (𝓞 E) ≤ I := by
  apply (differentialIdeal_le_iff (K := K) (L := E) hI).mpr
  rintro _ ⟨d,hd,rfl⟩
  exact Submodule.mem_one.mpr ⟨⟨_,trace_integral I hI h τ hτ d hd⟩,rfl⟩

theorem different_le_of_one (I : Ideal (𝓞 E)) (hI : I ≠ ⊥)
    (τ : Gal(E/K)) (hτ : τ ≠ 1) (h : ∀ x : 𝓞 E, τ • x - x ∈ I) :
    differentIdeal (𝓞 K) (𝓞 E) ≤ I := by
  let H := Subgroup.zpowers τ
  let F := fixedField H
  have hl : H ≤ I.inertia Gal(E/K) :=
    Subgroup.zpowers_le.mpr (Ideal.mem_inertia.mpr h)
  let e : H ≃* Gal(E/F) := subgroupEquivAlgEquiv H
  have he (σ : Gal(E/F)) (x : 𝓞 E) : σ • x - x ∈ I := by
    obtain ⟨g,rfl⟩ := e.surjective σ
    exact Ideal.mem_inertia.mp (hl g.property) x
  let s : H := ⟨τ,Subgroup.mem_zpowers _⟩
  have hs : e s ≠ 1 := by
    intro hz
    exact hτ (congrArg Subtype.val (e.injective (hz.trans (map_one e).symm)))
  have hd := different_le I hI he (e s) hs
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal (𝓞 K) (𝓞 F) (𝓞 E)]
  exact Ideal.mul_le_left.trans hd

theorem dvd_different (P : Ideal (𝓞 E)) (τ : Gal(E/K)) (hτ : τ ≠ 1)
    {n : ℕ} (hP : P ≠ ⊥) (h : ∀ x : 𝓞 E, τ • x - x ∈ P^n) :
    P^n ∣ differentIdeal (𝓞 K) (𝓞 E) := by
  apply Ideal.dvd_iff_le.mpr
  exact different_le_of_one _ (pow_ne_zero _ hP) τ hτ h

omit [IsGalois K E] in
theorem mem_inertia (P : Ideal (𝓞 E)) (τ : Gal(E/K)) {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ x : 𝓞 E, τ • x - x ∈ P^n) :
    τ ∈ P.inertia Gal(E/K) := by
  rw [Ideal.mem_inertia]
  exact fun x => Ideal.pow_le_self (by omega : n ≠ 0) (h x)

end UnitDistance.MixedTower.Selective.Depth

