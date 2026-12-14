module

public import UnitDistance.MixedTower.Selective.Field

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberField UnitDistance.NumberFieldAnalysis GroupAugmentation Octic Groups
open Interface Depth IntermediateField
open scoped Interface.Stage Pointwise commutatorElement Classical

attribute [local instance] Base.stage_finite Base.stage_galois
variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Stage R) (a : Base.Γ B)

/-!
# The signature bound after selective ramification

Test commutation on the field of the fourth dimension group. That field
is stable under every ambient automorphism over B, even when the selected
field itself is not. The first three graded tests distinguish all the
required translates on that common subfield.
-/

theorem fourth_stable (g : Gal(s.K/B)) (x : s.K)
    (hx : x ∈ IntermediateField.fixedField (fourth s)) :
    g x ∈ IntermediateField.fixedField (fourth s) := by
  apply (mem_fixedField_iff _ _).mpr
  intro τ hτ
  have hg : g⁻¹ * τ * g ∈ fourth s := by
    simpa only [inv_inv] using
      Subgroup.Normal.conj_mem (inferInstance : (fourth s).Normal) τ hτ g⁻¹
  have he := (mem_fixedField_iff _ _).mp hx _ hg
  simpa using congrArg g he

theorem commutation_test (t : Base.Γ B)
    (h : ∀ x ∈ IntermediateField.fixedField (fourth s), action s t (J s x) = J s (action s t x)) :
    close4 s.test (s.test.comp D.σ.toMonoidHom) t := by
  have hm : action s t * (action s (D.σ t))⁻¹ ∈ fourth s := by
    rw [← IntermediateField.fixingSubgroup_fixedField (fourth s),IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    let y := (action s (D.σ t))⁻¹ x
    have hy := fourth_stable s (action s (D.σ t))⁻¹ x hx
    have he : action s t y = action s (D.σ t) y := by
      apply (J s).injective
      rw [J_action s (D.σ t),D.σ_sq]
      exact (h y hy).symm
    change action s t y = x
    rw [he]
    simp [y]
  have hd : observer s (action s t * (action s (D.σ t))⁻¹) ∈
      dimensionSubgroup (ZMod 2) (Test.Q R.A s.L) 4 :=
    map_dimensionSubgroup_le _ _ (observer s) _ ⟨_,hm,rfl⟩
  have he (g : Base.Γ B) : observer s (action s g) = s.test g := observer_stage s g
  rw [map_mul,map_inv,he,he] at hd
  exact hd

open Groups.Orbit
theorem selected_signature (ha : Paired R a) :
    67108863/134217728 ≤ RelativeUnits.signatureRatio
      (GaloisConjugation.fixedField (selectedField s a) (selectedConj s a ha)) := by
  let K := selectedField s a
  obtain ⟨v,w,hv,hw⟩ := selected_roots s a
  obtain ⟨_,i,_,_,_,hi,_,_⟩ := Layers.roots D v w hv hw
  let : IsTotallyComplex K := MixedTower.complex i hi
  have hne : selectedConj s a ha ≠ 1 := (ComplexEmbedding.isConj_ne_one_iff
    (is_conj s a ha)).mpr (MixedTower.no_real i hi (selectedEmb s a))
  choose x hx using fun k : Fin 11 =>
    D.χ_surjective (Multiplicative.ofAdd (Groups.bits (2^k.val)))
  have hf (k : Fin 11) : (Test.coord s.C.hn (s.test (x k))).toAdd = bits (2^k.val) := by
    rw [s.test_read,hx]
    rfl
  let ψ := s.test.comp D.σ.toMonoidHom
  have hg (k : Fin 11) : (Test.coord s.C.hn (ψ (x k))).toAdd = bits (Groups.J k) := by
    rw [show ψ (x k) = s.test (D.σ (x k)) from rfl,s.test_read]
    exact D.χ_σ_basis _ k (by rw [hx]; rfl)
  let g := fun u : ParamThree => action s (wordThree x u)⁻¹
  refine Arithmetic.signature (B := B) (emb_conj s) (fun _ => rfl) hne g ?_
    (IntermediateField.fixedField (fourth s) : Set s.K) ?_ (fourth_stable s) ?_
  · norm_num [ParamThree,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  · intro y hy
    exact ⟨⟨y,contains_fourth s a hy⟩,rfl⟩
  intro u v huv
  refine separate4 s.C.h s.C.hn x s.test ψ hf hg u v (commutation_test s _ ?_)
  have he : action s ((wordThree x u)⁻¹ * wordThree x v) = g u * (g v)⁻¹ := by
    simp only [g,map_mul,map_inv,inv_inv]
  intro y hy
  rw [he]
  exact huv y hy

end UnitDistance.MixedTower.Selective
