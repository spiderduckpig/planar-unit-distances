module

public import UnitDistance.MixedTower.Local.QLayer
public import UnitDistance.MixedTower.Local.QuaternionDeep
public import UnitDistance.MixedTower.Local.GradedLevel
public import UnitDistance.MixedTower.Local.Mix

@[expose] public section

/-!
# Squares in the joint quotient at upper level 3/2

Lift the quaternion coordinate at 3/2 and correct its abelian component
at level 2. At that level the quaternion projection is trivial.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open RamificationTheory.LocalField Quaternion

theorem joint_square_of_lift {I M H : Type} [Group I] [CommGroup M] [Group H]
    (Q : Bool) (p : I →* M) (u : I →* H) {A B : Subgroup I}
    (h : B ≤ A) (hs : A.map p ≤ B.map p) (hb : B.map u = ⊥)
    (x : I) (hp : (p x)^2 ∈ B.map p) (hu : (u x)^2 ∈ A.map u) :
    joint Q p u (x^2) ∈ A.map (joint Q p u) := by
  obtain ⟨y,hy,hey⟩ := hu
  obtain ⟨z,hz,hez⟩ := (B.map p).div_mem hp (hs (Subgroup.mem_map_of_mem p hy))
  have hzu : u z = 1 := by
    change u z ∈ (⊥ : Subgroup H)
    rw [← hb]
    exact Subgroup.mem_map_of_mem u hz
  refine ⟨z*y,A.mul_mem (h hz) hy,?_⟩
  cases Q <;> simp [joint,hez,hzu,hey]

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [ValuativeRel L] [UniformSpace L] [IsNonarchimedeanLocalField L]

theorem qLayer_exists_with_depth [CharZero L] (π : Kˣ)
    (hp : (ValuativeRel.valuation L).IsUniformizer (algebraMap K L (π:K)))
    (h2 : ValuativeRel.valuation L 2 = ValuativeRel.valuation L (algebraMap K L (π:K))^2)
    (hr : Nat.card 𝓀[L] = 256) :
    ∃ (R : IntermediateField L (SeparableClosure L)) (_ : FiniteDimensional L R)
      (_ : IsGalois L R), Nonempty (QLayer K L R (Units.map (algebraMap K L) π)) ∧
        ∀ x : Gal(R/L), x^2 ∈ localUpperRamificationGroup L R (3/2) := by
  have hc : Nat.card (localCompleteDVF L).residueField = 256 :=
    (LubinTate.standardLocalField_residueField_natCard L).trans hr
  have b : Base (localCompleteDVF L).valuation (algebraMap K L (π:K)) :=
    ⟨hp.val_pos,hp.val_lt_one,h2⟩
  obtain ⟨R,hf,hg,⟨p⟩⟩ := exists_pair (SeparableClosure L) hc b
  let a : (localCompleteDVF L).valuationSubring := ⟨algebraMap K L π,hp.val_lt_one.le⟩
  exact ⟨R,hf,hg,qLayer_of_pair π hp h2 hc p, p.square_half (π := a) b hp hc⟩

variable {T R N : Type} [Field T] [Field R] [Field N]
    [Algebra L T] [Algebra L R] [Algebra L N]
    [FiniteDimensional L T] [FiniteDimensional L R] [FiniteDimensional L N]
    [IsAbelianGalois L T] [IsGalois L R] [IsGalois L N]
    [Algebra T N] [Algebra R N] [IsScalarTower L T N] [IsScalarTower L R N]
    {M : Type} [CommGroup M]

theorem Level.joint_square {π : Lˣ} (l : Level K L T π)
    (h : QLayer K L R π) (D : GradeTwo L) (Q : Bool) (q : Gal(T/L) →* M)
    (h1 : ((principalUnits L 1).map (unitArtin L T)).map q = ⊤)
    (hs : ∀ σ : Gal(R/L), σ^2 ∈ localUpperRamificationGroup L R (3/2))
    (x : Gal(N/L)) :
    joint Q (q.comp (res L T N)) (res L R N) (x^2) ∈
      (localUpperRamificationGroup L N (3/2)).map (joint Q (q.comp (res L T N)) (res L R N)) := by
  let p := res L T N
  let U := (principalUnits L 2).map (unitArtin L T)
  have h2 : localUpperRamificationGroup L T 2 = U := by
    simpa using l.grades 1 (by decide)
  apply joint_square_of_lift Q (q.comp (res L T N)) (res L R N) (A := localUpperRamificationGroup L N (3/2))
    (B := localUpperRamificationGroup L N 2)
    (localUpperRamificationGroup_antitone L N (by norm_num))
  · rw [← Subgroup.map_map,← Subgroup.map_map, upper_restrict,upper_restrict,h2]
    exact Subgroup.map_mono (l.upper 1 (by decide) _ (by norm_num))
  · rw [upper_restrict,h.after_half 2 (by norm_num)]
  · rw [← Subgroup.map_map,upper_restrict,h2]
    have hx : q (p x) ∈ ((principalUnits L 1).map (unitArtin L T)).map q := by
      rw [h1]
      trivial
    obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := hx
    refine ⟨unitArtin L T (y^2),⟨_,D.square hy (by decide : 1 ≤ 1) (by decide),rfl⟩,?_⟩
    rw [map_pow,map_pow,he]
    rfl
  · rw [upper_restrict]
    exact hs _

end UnitDistance.MixedTower.Local

