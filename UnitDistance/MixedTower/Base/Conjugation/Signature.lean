module

public import UnitDistance.MixedTower.Base.Conjugation.Action
public import UnitDistance.MixedTower.Groups.SignatureThree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-!
# The signature estimate on stable finite layers

The centralizer calculation uses the three graded separation tests on the
ambient pro-two group. Its image in the rational automorphism group of
the layer suffices, even when that layer is not normal over ℚ.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open UnitDistance.ArithmeticProP

variable {B : Type} [Field B] [NumberField B] (U : OpenNormalSubgroup (Γ B))

abbrev stage := IntermediateField.fixedField (U : Subgroup (Γ B))

theorem stage_finite : FiniteDimensional B (stage U) :=
  (openNormalFiniteGaloisField B (Omega B) U).finiteDimensional

theorem stage_galois : IsGalois B (stage U) :=
  (openNormalFiniteGaloisField B (Omega B) U).isGalois

def stageHom : Γ B →* Gal(stage U/ℚ) :=
  let q := QuotientGroup.mk' (U : Subgroup (Γ B))
  let e := openNormalQuotientEquivFiniteGaloisField B (Omega B) U
  (AlgEquiv.restrictScalarsHom ℚ).comp (e.toMonoidHom.comp q)

theorem stageHom_apply (g : Γ B) (x : stage U) :
    (stageHom U g x : Omega B) = g (x : Omega B) :=
  openNormalQuotientEquivFiniteGaloisField_apply B (Omega B) U g x

theorem stageHom_mem {g : Γ B} (h : stageHom U g = 1) : g ∈ (U : Subgroup (Γ B)) := by
  have he : (stage U).fixingSubgroup = (U : Subgroup (Γ B)) :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨U,U.isClosed⟩ : ClosedSubgroup (Γ B))
  rw [← he,IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hh := stageHom_apply U g ⟨x,hx⟩
  rw [h] at hh
  exact hh.symm

namespace Data
variable (D : Data B) (hs : ∀ x ∈ U, D.σ x ∈ U)
include hs

theorem JΩ_stage {x : Omega B} (hx : x ∈ stage U) : D.JΩ x ∈ stage U := by
  rw [stage,IntermediateField.mem_fixedField_iff] at hx ⊢
  intro g hg
  rw [← D.σ_sq g,D.σ_JΩ,hx _ (hs _ hg)]

def stageConjRing : stage U ≃+* stage U where
  toFun x := ⟨D.JΩ x,D.JΩ_stage U hs x.property⟩
  invFun x := ⟨D.JΩ x,D.JΩ_stage U hs x.property⟩
  left_inv x := Subtype.ext (D.JΩ_sq x)
  right_inv x := Subtype.ext (D.JΩ_sq x)
  map_mul' x y := Subtype.ext (map_mul D.JΩ (x:Omega B) y)
  map_add' x y := Subtype.ext (map_add D.JΩ (x:Omega B) y)

def stageConj : Gal(stage U/ℚ) := (D.stageConjRing U hs).toRatAlgEquiv

theorem stageConj_apply (x : stage U) : (D.stageConj U hs x : Omega B) = D.JΩ x := rfl

theorem stageConj_base (x : B) :
    D.stageConj U hs (algebraMap B _ x) = algebraMap B _ (D.j x) :=
  Subtype.ext (D.JΩ_base x)

theorem stageConj_intertwine (g : Γ B) :
    D.stageConj U hs * stageHom U g = stageHom U (D.σ g) * D.stageConj U hs := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,D.stageConj_apply,
    stageHom_apply,stageHom_apply,D.stageConj_apply,D.σ_JΩ]

theorem stageConj_index {A : Groups.Dyadics} {L : Groups.Lifts}
    (h : Groups.Realizes L) (hn : Groups.Native A L)
    (φ : Γ B →* Groups.Test.Q A L) (hk : (U : Subgroup (Γ B)) ≤ φ.ker)
    (hc : ∀ x, Groups.Test.coord hn (φ x) = D.χ x) :
    67108864 ≤ (Subgroup.centralizer ({D.stageConj U hs} : Set Gal(stage U/ℚ))).index := by
  have : FiniteDimensional B (stage U) := stage_finite U
  have : FiniteDimensional ℚ (stage U) := Module.Finite.trans B (stage U)
  choose x hx using fun k : Fin 11 =>
    D.χ_surjective (Multiplicative.ofAdd (Groups.bits (2^k.val)))
  have hf (k : Fin 11) : (Groups.Test.coord hn (φ (x k))).toAdd = Groups.bits (2^k.val) := by
    rw [hc,hx]
    rfl
  let ψ := φ.comp D.σ.toMonoidHom
  have hg (k : Fin 11) : (Groups.Test.coord hn (ψ (x k))).toAdd = Groups.bits (Groups.J k) := by
    rw [show ψ (x k) = φ (D.σ (x k)) from rfl,hc]
    exact D.χ_σ_basis _ k (by rw [hx]; rfl)
  apply Groups.Orbit.index26 h hn x φ ψ hf hg (stageHom U)
  intro g hmem
  have he := D.stageConj_intertwine U hs g
  rw [(Subgroup.mem_centralizer_iff.mp hmem) _ (Set.mem_singleton _)] at he
  have hq := mul_right_cancel he
  have hm : g * (D.σ g)⁻¹ ∈ (U : Subgroup (Γ B)) := stageHom_mem U (by
    rw [map_mul,map_inv,hq,mul_inv_cancel])
  have hp : φ (g * (D.σ g)⁻¹) = 1 := hk hm
  rw [map_mul,map_inv,mul_inv_eq_one] at hp
  exact hp

theorem signature {A : Groups.Dyadics} {L : Groups.Lifts}
    (h : Groups.Realizes L) (hn : Groups.Native A L)
    (φ : Γ B →* Groups.Test.Q A L) (hk : (U : Subgroup (Γ B)) ≤ φ.ker)
    (hc : ∀ x, Groups.Test.coord hn (φ x) = D.χ x) :
    ∃ f : stage U →+* ℂ, ∃ c : Gal(stage U/ℚ),
      NumberField.ComplexEmbedding.IsConj f c ∧
      67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(stage U/ℚ))).index ∧
      ∀ x : B, c (algebraMap B _ x) = algebraMap B _ (D.j x) := by
  let f := D.embedding.comp ((Omega B).val.toRingHom.comp (stage U).val.toRingHom)
  refine ⟨f,D.stageConj U hs,?_,D.stageConj_index U hs h hn φ hk hc,D.stageConj_base U hs⟩
  apply RingHom.ext
  intro x
  exact (D.J_conj.eq (x : Omega B)).symm

end Data
end UnitDistance.MixedTower.Base
