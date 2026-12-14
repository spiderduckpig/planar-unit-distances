module

public import UnitDistance.MixedTower.Tame.Compact
public import UnitDistance.ProPOpenNormalStage
public import UnitDistance.HomKernelTransfer

@[expose] public section
set_option maxHeartbeats 500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A generating tame pair in the absolute group

Adjoin a unit radical to every finite test. Its stabilizer then picks
out the inertia direction consistently as the tests vary.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open ProCGroups.ProC ArithmeticProP Relations

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

theorem stage (T : Test Gal(Ω/K)) (r : Ω)
    (η : Gal(Ω/K) →ₜ* Multiplicative (ZMod 2))
    (hη : ∀ g, (η g).toAdd = 0 ↔ g r = r) :
    ∃ (E : FiniteGaloisIntermediateField K Ω) (res : Gal(Ω/K) →* Gal(E/K)),
      Function.Surjective res ∧ (∀ g (x : E), ((res g x : E) : Ω) = g (x : Ω)) ∧
      res.ker ≤ T.ρ.toMonoidHom.ker ∧ r ∈ E.toIntermediateField ∧ IsPGroup 2 Gal(E/K) := by
  classical
  let p := T.ρ.prod η
  let U := OpenNormalSubgroup.ker p
  let E := openNormalFiniteGaloisField K Ω U
  let e := openNormalQuotientEquivFiniteGaloisField K Ω U
  let m := QuotientGroup.mk' (U : Subgroup Gal(Ω/K))
  let res := e.toMonoidHom.comp m
  have hs : Function.Surjective res := by
    intro z
    obtain ⟨b,rfl⟩ := e.surjective z
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup Gal(Ω/K)) b
    exact ⟨g,rfl⟩
  have ha (g) (x : E) : ((res g x : E) : Ω) = g (x : Ω) :=
    openNormalQuotientEquivFiniteGaloisField_apply K Ω U g x
  have hk : res.ker ≤ T.ρ.toMonoidHom.ker := by
    intro g hg
    have hm : g ∈ (U : Subgroup Gal(Ω/K)) :=
      (QuotientGroup.eq_one_iff g).mp <| e.injective ((show res g = 1 from hg).trans e.map_one.symm)
    exact congrArg Prod.fst (show p g = 1 from hm)
  have hm : r ∈ E.toIntermediateField := by
    rw [show E.toIntermediateField = IntermediateField.fixedField (U : Subgroup Gal(Ω/K)) from rfl,
      IntermediateField.mem_fixedField_iff]
    intro g hg
    exact (hη g).mp (congrArg Prod.snd (show p g = 1 from hg))
  have hpη : IsPGroup 2 (Multiplicative (ZMod 2)) :=
    IsPGroup.of_card (n := 1) (by change Nat.card (ZMod 2) = _; rw [Nat.card_zmod,pow_one])
  have hp : IsPGroup 2 (Gal(Ω/K) ⧸ (U : Subgroup Gal(Ω/K))) :=
    ((prod_two T.hp hpη).to_subgroup p.toMonoidHom.range).of_equiv
      (QuotientGroup.quotientKerEquivRange p.toMonoidHom).symm
  exact ⟨E,res,hs,ha,hk,hm,hp.of_equiv e⟩

end UnitDistance.MixedTower.Tame
