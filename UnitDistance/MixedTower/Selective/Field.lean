module

public import UnitDistance.MixedTower.Selective.Finite
public import UnitDistance.MixedTower.Selective.Arithmetic.Signature

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberField UnitDistance.NumberFieldAnalysis GroupAugmentation Octic Groups
open Interface Depth IntermediateField
open scoped Interface.Stage Pointwise commutatorElement Classical

attribute [local instance] Base.stage_finite Base.stage_galois
variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Stage R) (a : Base.Γ B)

/-!
# Conjugation and square roots on the selected subfield

Transport the specified complex conjugation through the action on the
ambient finite Galois field. Stability uses the actual pair of local
involutions. The field cut out by the fourth dimension subgroup contains
the elementary field.
-/

abbrev action : Base.Γ B →* Gal(s.K/B) := (stageEquiv s).toMonoidHom.comp s.m

abbrev J := D.stageConj s.U s.stable

abbrev emb : s.K →+* ℂ :=
  D.embedding.comp ((Base.Omega B).val.toRingHom.comp s.K.val.toRingHom)

theorem emb_conj : ComplexEmbedding.IsConj (emb s) (J s) := by
  apply RingHom.ext
  intro x
  exact (D.J_conj.eq (x : Base.Omega B)).symm

theorem J_action (g : Base.Γ B) (x : s.K) :
    J s (action s g x) = action s (D.σ g) (J s x) :=
  DFunLike.congr_fun (D.stageConj_intertwine s.U s.stable g) x

theorem J_sq (x : s.K) : J s (J s x) = x :=
  Subtype.ext (D.JΩ_sq (x : Base.Omega B))

theorem proj_q (g : Base.Γ B) : proj s (s.C.q g) = action s g := by
  change stageEquiv s (s.p (s.C.q g)) = _
  rw [s.m_eq]
  rfl

theorem action_onto : Function.Surjective (action s) :=
  (stageEquiv s).surjective.comp (QuotientGroup.mk'_surjective _)

theorem sub_J (ha : Paired R a) {x : s.K} (hx : x ∈ selectedField s a) :
    J s x ∈ selectedField s a := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨g,rfl⟩ := s.C.onto y
  have hh := sub_stable s.C ha hy
  rw [involution_q] at hh
  have hf := (IntermediateField.mem_fixedField_iff _ _).mp hx _
    (show proj s (s.C.q (D.σ g)) ∈ finiteSub s a from ⟨_,hh,rfl⟩)
  rw [proj_q] at hf ⊢
  have hj := J_action s (D.σ g) x
  rw [D.σ_sq,hf] at hj
  exact hj.symm

def conjRing (ha : Paired R a) : selectedField s a ≃+* selectedField s a where
  toFun x := ⟨J s x,sub_J s a ha x.property⟩
  invFun x := ⟨J s x,sub_J s a ha x.property⟩
  left_inv x := Subtype.ext (J_sq s x)
  right_inv x := Subtype.ext (J_sq s x)
  map_mul' x y := Subtype.ext (map_mul (J s) (x:s.K) y)
  map_add' x y := Subtype.ext (map_add (J s) (x:s.K) y)

def selectedConj (ha : Paired R a) : Gal(selectedField s a/ℚ) := (conjRing s a ha).toRatAlgEquiv

abbrev selectedEmb := (emb s).comp (selectedField s a).val.toRingHom

theorem is_conj (ha : Paired R a) :
    ComplexEmbedding.IsConj (selectedEmb s a) (selectedConj s a ha) := by
  apply RingHom.ext
  intro x
  exact ((emb_conj s).eq (x : s.K)).symm

theorem contains_fourth : IntermediateField.fixedField (fourth s) ≤ selectedField s a := by
  intro x hx
  exact (mem_fixedField_iff _ _).mpr <| fun τ hτ =>
    (mem_fixedField_iff _ _).mp hx _ (finiteSub_fourth s a hτ)

theorem contains_elementary (x : D.elementary) :
    IntermediateField.inclusion s.elementary x ∈ IntermediateField.fixedField (fourth s) := by
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro τ hτ
  obtain ⟨g,rfl⟩ := action_onto s τ
  have ht : observer s (action s g) ∈ dimensionSubgroup (ZMod 2) (Test.Q R.A s.L) 4 :=
    map_dimensionSubgroup_le _ _ (observer s) _ ⟨_,hτ,rfl⟩
  have hl := label_fourth s.C.hn _ ht
  change Test.coord s.C.hn (observer s (stageEquiv s (s.m g))) = 1 at hl
  rw [observer_stage,s.test_read] at hl
  have hm : g ∈ D.elementary.fixingSubgroup := by rw [← D.χ_fixing]; exact hl
  apply Subtype.ext
  exact (Base.stageHom_apply s.U g _).trans
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hm _ x.property)

theorem selected_roots : ∃ x y : selectedField s a, x^2 = -2 ∧ y^2 = 3 := by
  let j := IntermediateField.inclusion s.elementary
  obtain ⟨x,hx⟩ := D.elementary_isSquare_neg_two
  obtain ⟨y,hy⟩ := D.elementary_isSquare_three
  refine ⟨⟨j x,contains_fourth s a (contains_elementary s x)⟩,
    ⟨j y,contains_fourth s a (contains_elementary s y)⟩,?_,?_⟩
  · apply (selectedField s a).val.injective
    rw [map_pow,map_neg,map_ofNat]
    change (j x)^2 = _
    rw [sq,← map_mul,← hx,map_neg,map_ofNat]
  · apply (selectedField s a).val.injective
    rw [map_pow,map_ofNat]
    change (j y)^2 = _
    rw [sq,← map_mul,← hy,map_ofNat]

end UnitDistance.MixedTower.Selective
