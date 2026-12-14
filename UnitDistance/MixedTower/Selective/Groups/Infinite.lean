module

public import UnitDistance.MixedTower.Selective.Groups.Cover

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical

open ProCGroups ProCGroups.ProC
variable {A : Dyadics} {L : Lifts}

/-- Killing the two selected local involutions under all conjugations in
the prescribed elementary line leaves infinitely many cosets. -/
theorem infinite (h : Realizes L) (hn : Native A L) (r : Fin 4 → Cut A L) :
    Infinite (Cut A L ⧸ N h hn r) := by
  by_contra hfin
  let _ : Finite (Cut A L ⧸ N h hn r) := not_infinite_iff_finite.mp hfin
  let _ : (N h hn r).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let B : OpenNormalSubgroup (Cut A L) :=
    { toSubgroup := (N h hn r).normalCore
      isOpen' := Subgroup.isOpen_of_isClosed_of_finiteIndex _
        ((N h hn r).normalCore_isClosed (N_closed h hn r)) }
  let C := B ⊓ OpenNormalSubgroup.ker (detector h hn).continuousProjection
  let H := (C : Subgroup (Cut A L))
  let p : Cut A L →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Layer.GroupAt C)) :=
    ⟨QuotientGroup.mk' H, by
      have hf : @Continuous (Layer.GroupAt C)
          (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Layer.GroupAt C)))
          (inferInstance : TopologicalSpace (Layer.GroupAt C))
          (ProfiniteGrp.ofFiniteGrp (FiniteGrp.of (Layer.GroupAt C))).toProfinite.toTop.str
          (fun x => x) := continuous_of_discreteTopology
      exact hf.comp QuotientGroup.continuous_mk⟩
  have hk : H ≤ (detector h hn).projection.ker := fun _ hx => hx.2
  let s : Sample h hn r (Layer.GroupAt C) :=
    { p := p
      onto := QuotientGroup.mk'_surjective _
      test := QuotientGroup.lift H (detector h hn).projection hk
      read := fun _ => rfl
      small := by
        change (QuotientGroup.mk' H).ker ≤ _
        rw [QuotientGroup.ker_mk']
        exact fun _ hx => (N h hn r).normalCore_le hx.1 }
  exact s.impossible

end UnitDistance.MixedTower.Selective
