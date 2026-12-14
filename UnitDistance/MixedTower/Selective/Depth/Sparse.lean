module

public import UnitDistance.MixedTower.Selective.Arithmetic.Auxiliary
public import UnitDistance.MixedTower.Selective.Depth.Stage
public import UnitDistance.MixedTower.Selective.Coordinates
public import UnitDistance.MixedTower.Interface.RestrictionImage
public import UnitDistance.MixedTower.Base.Sieve.Frobenius
public import UnitDistance.MixedTower.Selective.Gap.DegreeOne

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-!
# The auxiliary subfield in each marked stage

The Frobenius element and its square can be tested after quotienting
by the fourth dimension subgroup. Use a decomposition prime attached
to the local map so both tests concern the same stabilizer.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth
open UnitDistance.NumberFieldAnalysis GroupAugmentation Interface
open UnitDistance.MixedTower.Groups
open scoped Pointwise Interface.Stage

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
    (s : Interface.Stage R)

attribute [local instance] Base.stage_finite Base.stage_galois

private theorem detector_fourth (g : Base.Γ B)
    (h : stageEquiv s (s.m g) ∈ dimensionSubgroup (ZMod 2) Gal(s.K/B) 4) :
    s.coord (s.m g) ∈ dimensionSubgroup (ZMod 2) (Test.Q R.A s.L) 4 := by
  let r := s.coord.comp (stageEquiv s).symm.toMonoidHom
  apply map_dimensionSubgroup_le (ZMod 2) _ r 4
  exact ⟨_,h,congrArg s.coord ((stageEquiv s).symm_apply_apply _)⟩

theorem sparse :
    ∀ q : ℕ, 1 < q → q < 16000000 → q.minFac ≠ 2 → q.minFac ≠ 3 →
      q.minFac ≠ 5 → q.minFac ≠ 7 → q ∉ exceptions →
      primeNormCount (IntermediateField.fixedField
        (dimensionSubgroup (ZMod 2) Gal(s.K/B) 4)) q = 0 := by
  apply Arithmetic.sparse_fixedField D (s.localData s.restriction).splitting
    (s.two.of_equiv (stageEquiv s))
  intro v hv p d hp h7 hd he
  obtain ⟨P,hP⟩ := stabilizer s v
  let g := Interface.restrict v (Base.Seven.frob v)
  refine ⟨P,stageEquiv s (s.m g),?_,?_,?_⟩
  · apply MulAction.mem_stabilizer_iff.mp
    rw [← hP]
    exact ⟨s.m g,⟨Base.Seven.frob v,rfl⟩,rfl⟩
  · intro hl hne hm
    have hz : D.χ g = 1 := by
      rw [← s.read]
      exact label_fourth s.C.hn _ (detector_fourth s g hm)
    by_cases hd1 : d = 1
    · subst d
      rw [pow_one] at he hl hne
      exact D.degree_one_gap v hv hp h7 hl hne he hz
    exact D.frob_nontrivial_gap v hv hp h7 (by omega : 1 < d) he hl
      (fun e => hne (e.symm ▸ first_exception)) (fun e => hne (e.symm ▸ second_exception)) hz
  · intro hl hm
    obtain ⟨n,hn,hs⟩ := D.frob_squareTest_gap v hv hp h7 hd he hl
    have hread : (Test.coord s.C.hn (s.coord (s.m g))).toAdd = bits n := by
      rw [s.read]
      exact hn
    apply square_fourth s.C.h s.C.hn hs _ hread
    rw [← map_pow,← map_pow]
    apply detector_fourth
    rwa [map_pow,map_pow]

end UnitDistance.MixedTower.Selective.Depth
