module

public import UnitDistance.MixedTower.Selective.Bounds
public import UnitDistance.MixedTower.Selective.Signature
public import UnitDistance.MixedTower.Selective.Profile
public import UnitDistance.MixedTower.Selective.Depth.Sparse
public import UnitDistance.MixedTower.Selective.Arithmetic.Sparse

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
# Arithmetic output for a single selected field

The extension E/B is Galois. Its intermediate field K is only required
to be stable under the chosen complex conjugation. All estimates below
refer to K and to its own absolute degree.
-/

theorem degree_dvd (h : 2^19 ≤ Module.finrank B (selectedField s a)) :
    2^22 ∣ Module.finrank ℚ (selectedField s a) := by
  rw [← Module.finrank_mul_finrank ℚ B (selectedField s a),D.degree,degree]
  obtain ⟨k,hk⟩ := s.two.index ((sub s.C a).map s.p.toMonoidHom)
  rw [degree,hk] at h
  have hk' := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  rw [hk,show 8 = 2^3 by decide,← pow_add]
  exact pow_dvd_pow _ (by omega)

theorem sparse_selected (h : Arithmetic.Profile (selectedField s a) (splitStage s)) :
    GapSparse (selectedField s a) := by
  let S := IntermediateField.fixedField (fourth s)
  let : Algebra S (selectedField s a) := (IntermediateField.inclusion (contains_fourth s a)).toRingHom.toAlgebra
  exact h.sparse_of_subfield_away D S (Depth.sparse s)

theorem output (ha : Paired R a) (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2))
    (h : 2^19 ≤ Module.finrank B (selectedField s a)) :
    Output (selectedField s a) (selectedEmb s a) (selectedConj s a ha) := by
  obtain ⟨x,y,hx,hy⟩ := selected_roots s a
  have hp := profile s a h₀ h₂
  have hh : Real.log (rootDiscriminant s.K) ≤ Witness.ambientLog :=
    Layers.log_rd D (splitStage s) (Layers.tame_bound (splitStage s)) (s.localData s.restriction).different
  exact ⟨is_conj s a ha,Layers.roots D x y hx hy,selected_signature s a ha,
    degree_dvd s a h,sparse_selected s a hp,hp.bounds D hh⟩

end UnitDistance.MixedTower.Selective
