module

public import UnitDistance.MixedTower.Base.Frattini
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality
public import UnitDistance.Sqrt241.Tower.ConjugationTransport
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.GaloisValuation.AbsoluteGalois.InfiniteGaloisCorrespondence
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Complex conjugation on the closure and the maximal pro-two extension

The preservation of the pro-two extension uses the semilinear transport
of admissibility from `Sqrt241.Tower.ConjugationTransport`.
-/

noncomputable section
open NumberField NumberField.ComplexEmbedding
open UnitDistance.Sqrt241.Tower UnitDistance.Sqrt241.ProP

namespace UnitDistance.MixedTower.Base

variable {B : Type} [Field B] [NumberField B]

omit [NumberField B] in
theorem S_stable (τ : B ≃+* B) :
    ∀ v w : IsDedekindDomain.HeightOneSpectrum (𝓞 B),
      (∀ x : 𝓞 B, x ∈ v.asIdeal ↔ RingOfIntegers.mapRingEquiv τ x ∈ w.asIdeal) →
        w ∉ S B → v ∉ S B := by
  intro v w hvw hw hv
  apply hw
  have h := (hvw 30).mp hv
  rwa [map_ofNat] at h

theorem omega_stable {τ₀ : B ≃+* B} {τ : AlgebraicClosure B ≃+* AlgebraicClosure B}
    (h : IsSemilinearOver τ₀ τ) {x : AlgebraicClosure B} (hx : x ∈ Omega B) :
    τ x ∈ Omega B := by
  have : Nonempty (FinitePExtension B 2 (S B)) := ⟨FinitePExtension.bot B 2 (S B)⟩
  have he := IntermediateField.coe_iSup_of_directed (FinitePExtension.directed B 2 (S B))
  change x ∈ ((⨆ E : FinitePExtension B 2 (S B), E.val.toIntermediateField :
    IntermediateField B (AlgebraicClosure B)) : Set (AlgebraicClosure B)) at hx
  rw [he,Set.mem_iUnion] at hx
  obtain ⟨E,hE⟩ := hx
  have := E.val.finiteDimensional
  have := E.val.isGalois
  let E' : FinitePExtension B 2 (S B) :=
    ⟨{ toIntermediateField := mapSemilinear h E.val.toIntermediateField
       finiteDimensional := finiteDimensional_mapSemilinear h _
       isGalois := isGalois_mapSemilinear h _ },
      isPGroup_mapSemilinear h _ E.property.1,
      isUnramifiedAtFinitePlacesOutside_mapSemilinear h _ (S_stable τ₀) E.property.2⟩
  exact le_maximalProPOutside E' (apply_mem_mapSemilinear h hE)

def semilinearEquiv {K K' L L' : Type} [Field K] [Field K'] [Field L] [Field L']
    [Algebra K L] [Algebra K' L'] (a : K ≃+* K') (b : L ≃+* L')
    (h : ∀ x : K, b (algebraMap K L x) = algebraMap K' L' (a x)) :
    Gal(L/K) ≃ₜ* Gal(L'/K') := by
  let g := LocalClassFieldTheory.semilinearGaloisGroupCongr K K' L L' a b h
  have h' (x : K') : b.symm (algebraMap K' L' x) = algebraMap K L (a.symm x) := by
    apply b.injective
    rw [b.apply_symm_apply,h,a.apply_symm_apply]
  exact
    { toMulEquiv := g
      continuous_toFun :=
        RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
          a b h g.toMonoidHom (fun _ => rfl)
      continuous_invFun :=
        RamificationTheory.Field.absoluteGaloisGroup.semilinear_conjugation_continuous
          a.symm b.symm h' g.symm.toMonoidHom (fun _ => rfl) }

namespace Data
variable (D : Data B)

theorem exists_embedding : ∃ f : AlgebraicClosure B →+* ℂ,
    ∀ x : B, f (algebraMap B _ (D.j x)) = star (f (algebraMap B _ x)) := by
  obtain ⟨B₀,_,_,D₀,s,hi,_,hu⟩ := exists_data
  let g : B →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨σ,hi',_,hu',_⟩ := D.frame_conjugate g.toRingHom (D₀.frame.map s.toRingHom)
  let q := g.comp σ.toAlgHom
  have hqi : q D.i = Complex.I := hi'.trans hi
  have hqu : q D.u = realU := hu'.trans hu
  let : Algebra B ℂ := q.toAlgebra
  let f : AlgebraicClosure B →ₐ[B] ℂ := IsAlgClosed.lift
  refine ⟨f.toRingHom,fun x => ?_⟩
  have hf (y : B) : f.toRingHom (algebraMap B _ y) = q y := f.commutes y
  rw [hf,hf,D.j_conj q hqi hqu]

def embedding := D.exists_embedding.choose

theorem exists_J :
    ∃ c : Gal(AlgebraicClosure B/ℚ), NumberField.ComplexEmbedding.IsConj D.embedding c := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure B) :=
    Algebra.IsAlgebraic.trans ℚ B (AlgebraicClosure B)
  have : IsGalois ℚ (AlgebraicClosure B) := by
    constructor
  obtain ⟨ν,hν⟩ := exists_comp_symm_eq_of_comp_eq (k := ℚ) D.embedding
    (conjugate D.embedding) (RingHom.ext_rat _ _)
  exact ⟨ν.symm,hν.symm⟩

def J : Gal(AlgebraicClosure B/ℚ) := D.exists_J.choose

theorem J_conj : NumberField.ComplexEmbedding.IsConj D.embedding D.J := D.exists_J.choose_spec

theorem J_sq (x : AlgebraicClosure B) : D.J (D.J x) = x :=
  isConj_apply_apply D.J_conj x

theorem J_base (x : B) :
    D.J (algebraMap B _ x) = algebraMap B _ (D.j x) := by
  apply D.embedding.injective
  exact (D.J_conj.eq _).trans (D.exists_embedding.choose_spec x).symm

theorem J_mem {x : AlgebraicClosure B} (hx : x ∈ Omega B) : D.J x ∈ Omega B :=
  omega_stable (τ₀ := D.j.toRingEquiv) (τ := D.J.toRingEquiv) D.J_base hx

def JΩ : Omega B ≃+* Omega B where
  toFun x := ⟨D.J x, D.J_mem x.property⟩
  invFun x := ⟨D.J x, D.J_mem x.property⟩
  left_inv x := Subtype.ext (D.J_sq x)
  right_inv x := Subtype.ext (D.J_sq x)
  map_mul' x y := Subtype.ext (map_mul D.J (x : AlgebraicClosure B) y)
  map_add' x y := Subtype.ext (map_add D.J (x : AlgebraicClosure B) y)

theorem JΩ_sq (x : Omega B) : D.JΩ (D.JΩ x) = x := D.JΩ.left_inv x

theorem JΩ_base (x : B) : D.JΩ (algebraMap B _ x) = algebraMap B _ (D.j x) :=
  Subtype.ext (D.J_base x)

def σ : Γ B ≃ₜ* Γ B :=
  semilinearEquiv D.j.toRingEquiv D.JΩ D.JΩ_base

theorem σ_apply (g : Γ B) (x : Omega B) : D.σ g x = D.JΩ (g (D.JΩ x)) := rfl

theorem σ_JΩ (g : Γ B) (x : Omega B) : D.σ g (D.JΩ x) = D.JΩ (g x) := by
  rw [D.σ_apply,D.JΩ_sq]

theorem σ_sq (g : Γ B) : D.σ (D.σ g) = g := by
  ext x
  rw [D.σ_apply,D.σ_JΩ,D.JΩ_sq]

end Data
end UnitDistance.MixedTower.Base
