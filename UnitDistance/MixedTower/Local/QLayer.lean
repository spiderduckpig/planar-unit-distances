module

public import UnitDistance.MixedTower.Local.QuaternionDescent
public import UnitDistance.MixedTower.Local.QuaternionPower
public import UnitDistance.MixedTower.Local.FiniteSymbol
public import UnitDistance.MixedTower.Local.Level

@[expose] public section

/-!
# Quaternion layer with its four-element quotient
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalFieldTheory RamificationTheory.LocalField LocalClassFieldTheory
open LocalFieldTheory.IsNonarchimedeanLocalField Quaternion IntermediateField

variable (K L R : Type) [Field K] [Field L] [Field R] [Algebra K L] [Algebra L R]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional L R] [IsGalois L R]

structure QLayer (p : Lˣ) where
  primitive : ∃ P : PowerBasis L R, ∀ σ : Gal(L/K),
    (minpoly L P.gen).map σ.toRingHom = minpoly L P.gen
  X : IntermediateField L R
  abelian : IsAbelianGalois L X
  z : Gal(R/L)
  labels : letI := abelian
           Labels z (res L X R)
  uniformizer : letI := abelian
                abelianLocalArtinMonoidHom L X p = 1
  principal : letI := abelian
              ∀ u ∈ principalUnits L 2, unitArtin L X u = 1
  inertia : localUpperRamificationGroup L R 0 = ⊤
  after_one : ∀ r > (1 : ℝ), Nat.card (localUpperRamificationGroup L R r) ≤ 2
  after_half : ∀ r > (3/2 : ℝ), localUpperRamificationGroup L R r = ⊥

attribute [instance] QLayer.abelian

variable {K L R}

theorem qLayer_of_pair (π : Kˣ)
    (hp : (ValuativeRel.valuation L).IsUniformizer (algebraMap K L (π:K)))
    (h2 : ValuativeRel.valuation L 2 = ValuativeRel.valuation L (algebraMap K L (π:K))^2)
    (hc : Nat.card (localCompleteDVF L).residueField = 256)
    (p : Pair L R (algebraMap K L (π:K))) :
    Nonempty (QLayer K L R (Units.map (algebraMap K L) π)) := by
  let a : (localCompleteDVF L).valuationSubring := ⟨algebraMap K L π,hp.val_lt_one.le⟩
  have h : (localCompleteDVF L).valuation.IsUniformizer (a : L) := hp
  have b : Base (localCompleteDVF L).valuation (a : L) := ⟨h.val_pos,h.val_lt_one,h2⟩
  obtain ⟨hr,hi,ho,hh⟩ := upper_bounds L R p b h hc
  obtain ⟨z,hz,hzx,_⟩ := p.shape b h hc
  rw [IsGalois.card_aut_eq_finrank] at hr
  let X := adjoin L ({p.x} : Set R)
  let : IsGalois L X :=
    p.eqs.galois_first (b.extend (base := (localCompleteDVF L).toDVF)
      (chosenLocalExtensionCompleteDVF L R).toDVF)
      (fun σ => σ.commutes _) (fixFour_of_card
        (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension L R) hc)
  obtain ⟨q⟩ := p.quartic hr
  let : IsAbelianGalois L X := q.abelian
  have he : res L X R z = 1 := by
    rw [← MonoidHom.mem_ker, res, IntermediateField.restrictNormalHom_ker]
    apply fixes_adjoin
    simpa using hzx
  refine ⟨⟨⟨p.power hp.ne_zero,fun σ => p.power_fixed hr hp.ne_zero σ (σ.commutes _)⟩,
    X,inferInstance,z,⟨hz,?_,AlgEquiv.restrictNormalHom_surjective R,he⟩,?_,?_,?_,ho,hh⟩⟩
  · rw [IsGalois.card_aut_eq_finrank]
    exact q.degree
  · rw [← MonoidHom.mem_ker, abelianLocalArtinMonoidHom_ker]
    exact q.uniformizer_norm _ rfl hp h2
  · intro x hx
    change abelianLocalArtinMonoidHom L X (integerUnitsToFieldUnits L x) = 1
    rw [← MonoidHom.mem_ker, abelianLocalArtinMonoidHom_ker]
    exact q.principal_norm h rfl ⟨x,hx,rfl⟩
  · rw [local_upper_zero,hi]

theorem qLayer_exists [CharZero L] (π : Kˣ)
    (hp : (ValuativeRel.valuation L).IsUniformizer (algebraMap K L (π:K)))
    (h2 : ValuativeRel.valuation L 2 = ValuativeRel.valuation L (algebraMap K L (π:K))^2)
    (hr : Nat.card 𝓀[L] = 256) :
    ∃ (R : IntermediateField L (SeparableClosure L)) (_ : FiniteDimensional L R)
      (_ : IsGalois L R), Nonempty (QLayer K L R (Units.map (algebraMap K L) π)) := by
  have hc : Nat.card (localCompleteDVF L).residueField = 256 :=
    (LubinTate.standardLocalField_residueField_natCard L).trans hr
  have b : Base (localCompleteDVF L).valuation (algebraMap K L (π:K)) :=
    ⟨hp.val_pos,hp.val_lt_one,h2⟩
  obtain ⟨R,hf,hg,⟨p⟩⟩ := exists_pair (SeparableClosure L) hc b
  exact ⟨R,hf,hg,qLayer_of_pair π hp h2 hc p⟩

variable [Algebra K R] [IsScalarTower K L R] [FiniteDimensional K L]
    [FiniteDimensional K R] [IsGalois K L] {p : Lˣ} (d : QLayer K L R p)
include d

theorem QLayer.galois : IsGalois K R := by
  obtain ⟨P,hP⟩ := d.primitive
  exact galois_of_minpoly_fixed P hP

omit [FiniteDimensional K L] in
theorem QLayer.eighth (f : Gal(R/K)) (hf : (res K L R f)^8 = 1) :
    f^8 = 1 := by
  obtain ⟨P,hP⟩ := d.primitive
  obtain ⟨τ,hτ,hx⟩ := lift_of_minpoly_fixed P _ (hP (res K L R f))
  have ht := power_lift P hτ hx hf
  obtain ⟨x,h⟩ := inc_lift K L R (g := f * τ⁻¹) (by rw [map_mul,map_inv,hτ,mul_inv_cancel])
  have he : f = inc K L R x * τ := by rw [h,inv_mul_cancel_right]
  rw [he]
  apply twist_eight (inc K L R) τ (action K L R τ) _ ht d.labels
  · exact d.labels.square_action _ (conjOn_eight _ _ _ _ ht)
  · intro y
    rw [action_spec,inv_mul_cancel_right]

end UnitDistance.MixedTower.Local

