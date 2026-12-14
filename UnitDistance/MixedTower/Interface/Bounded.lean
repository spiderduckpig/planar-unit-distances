module

public import UnitDistance.MixedTower.Base.Conjugation.Transport
public import UnitDistance.MixedTower.Local.Bounds
public import UnitDistance.MixedTower.Relations.Marked
public import UnitDistance.ProPOpenNormalStage

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Ramification bounds on a finite local quotient

Identify the subextension by its kernel. This makes it possible to
transport one realization to its conjugate prime without making any
additional choices of local generators.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Relations ArithmeticProP LocalFieldTheory
open scoped ValuativeRel

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {G : Type} [Group G] [Finite G] {Q : Bool}

def Bounded (δ : Gal(AlgebraicClosure K/K) →ₜ* Disc G) (Q : Bool) : Prop :=
  ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
    (_ : IsGalois K E), E.fixingSubgroup = δ.toMonoidHom.ker ∧ Local.LocalBounds K E Q

theorem Bounded.bounds [CharZero K] {δ : Gal(AlgebraicClosure K/K) →ₜ* Disc G} (b : Bounded δ Q)
    (F : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K F] [IsGalois K F]
    (hf : F.fixingSubgroup = δ.toMonoidHom.ker) : Local.LocalBounds K F Q := by
  obtain ⟨E,hE,hG,he,h⟩ := b
  have e : F = E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F,hf,← he,
      InfiniteGalois.fixedField_fixingSubgroup]
  subst F
  exact h

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {v w : Base.Place B}

theorem transport_bounds (T : Base.Transport D v w)
    {δ : Abs v →ₜ* Disc G} (b : Bounded δ Q)
    (δ' : Abs w →ₜ* Disc G) (ht : ∀ x, δ' (T.aut x) = δ x) :
    Bounded δ' Q := by
  classical
  obtain ⟨E,hE,hG,hk,hb⟩ := b
  let U := ProCGroups.ProC.OpenNormalSubgroup.ker δ'
  let F := openNormalFiniteGaloisField (Base.completion w)
    (AlgebraicClosure (Base.completion w)) U
  have hf : F.toIntermediateField.fixingSubgroup = δ'.toMonoidHom.ker :=
    InfiniteGalois.fixingSubgroup_fixedField
      (⟨U.toSubgroup,U.isClosed⟩ : ClosedSubgroup (Abs w))
  refine ⟨F.toIntermediateField,inferInstance,inferInstance,hf,?_⟩
  have hm (x) : T.extend x ∈ F.toIntermediateField ↔ x ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,hk,
      ← InfiniteGalois.fixedField_fixingSubgroup F.toIntermediateField,hf,
      IntermediateField.mem_fixedField_iff,IntermediateField.mem_fixedField_iff]
    constructor
    · intro h g hg
      apply T.extend.injective
      rw [← T.aut_apply]
      exact h (T.aut g) (show δ' (T.aut g) = 1 from (ht g).trans hg)
    · intro h g hg
      obtain ⟨g,rfl⟩ := T.aut.surjective g
      rw [T.aut_apply,h g (show δ g = 1 from (ht g).symm.trans hg)]
  let f : E →+* F.toIntermediateField :=
    { toFun := fun x => ⟨T.extend x,(hm x).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul T.extend x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add T.extend x.val y.val) }
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := T.extend.surjective y
    exact ⟨⟨x,(hm x).mp (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  exact hb.transport T.localMap (RingEquiv.ofBijective f ⟨f.injective,hs⟩)
    (fun x => Subtype.ext (T.extend_base x))
    (Local.valuation_le_one_iff_of_continuous T.localMap T.continuous T.continuous_symm)

end UnitDistance.MixedTower.Interface
