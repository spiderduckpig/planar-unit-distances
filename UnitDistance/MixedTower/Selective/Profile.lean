module

public import UnitDistance.MixedTower.Selective.Stabilizers
public import UnitDistance.MixedTower.Selective.Depth.Many
public import UnitDistance.MixedTower.Selective.Arithmetic.Bounds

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
# The four prime densities and the savings in the different

The lower bound for the number of nontrivial stabilizers and the
restriction on all possible stabilizers refer to the same subgroup.
In particular, one parameter controls both the 256 count and the
discriminant.
-/

abbrev splitStage : Layers.Splitting B s.K := (s.localData s.restriction).splitting

theorem profile (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2)) :
    Arithmetic.Profile (selectedField s a) (splitStage s) := by
  have hd : ∀ i, quaternion i = true → DeepRow (R.r i) := by
    intro i hi
    rcases (show i = 0 ∨ i = 2 from by fin_cases i <;> first | decide | contradiction) with rfl|rfl
    · exact h₀
    · exact h₂
  exact Arithmetic.of_stabilizers (splitStage s) (finiteSub s a)
    (two_stabilizer s a hd) (Depth.many s a) (odd_stabilizer s a)

theorem degree :
    Module.finrank B (selectedField s a) = ((sub s.C a).map s.p.toMonoidHom).index := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  unfold selectedField finiteSub proj
  rw [IntermediateField.fixingSubgroup_fixedField,← Subgroup.map_map]
  exact Subgroup.index_map_equiv _ (stageEquiv s)

end UnitDistance.MixedTower.Selective
