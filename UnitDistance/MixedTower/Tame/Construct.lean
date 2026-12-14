module

public import UnitDistance.MixedTower.Tame.Row
public import UnitDistance.MixedTower.Tame.Absolute
public import UnitDistance.MixedTower.Local.ArtinLifts

@[expose] public section
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Absolute generators with the certified Kummer labels

At an odd prime use the sign of a nonsquare unit to pin down the
unramified character. The second independent bit comes from the
left inverse to the two global columns.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open Groups Interface UnitDistance.Sqrt241.Relation LocalFieldTheory
open scoped ValuativeRel

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B) (k : Fin 3)

theorem exists_row : Nonempty (Row D k) := by
  classical
  let v := D.tmPlace k
  let K := Base.completion v
  let u := D.tameUnit k
  let r := sqrtRoot (u : K)
  have hr : r ^ 2 = algebraMap K (AlgebraicClosure K) (u : K) := sqrtRoot_sq _
  have hr0 : r ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0)] at hr
    exact u.ne_zero ((algebraMap K _).injective (hr.symm.trans (map_zero _).symm))
  have hu : (localCompleteDVF K).valuation (u : K) = 1 :=
    (Valuation.isEquiv_iff_val_eq_one.mp (Base.compVal_equiv v)).mpr (D.tameUnit_val k)
  have hq : Nat.card (localCompleteDVF K).residueField = size k :=
    (Base.residue_card v).trans (D.tmPlace_norm k)
  obtain ⟨t,f,htr,hp⟩ := absolute_pair (size k) hq (size_odd k) hu r hr hr0
  obtain ⟨α,hα⟩ := Relations.root_char hr hr0
  obtain ⟨s,hs⟩ := Local.exists_hasArtin u
  obtain ⟨g,hg⟩ := Local.exists_hasArtin (D.tamePi k)
  have hy (j : Fin 2) : (readings D k (![s,g] j)).toAdd = bits (Groups.label (tame k) j) := by
    funext n
    exact Interface.label _ D _ _ _ (D.tm_label k hs hg j n)
  have hαt : α t = 1 := (hα t).mpr htr
  have hαs : α s = 1 := (hα s).mpr ((D.tm_tau k hs hg 0 r hr).mpr (by decide))
  have hαg : α g = onBit :=
    (cases_bit (α g)).resolve_left fun e => ((D.tm_tau k hs hg 1 r hr).mp ((hα g).mp e)) rfl
  let β := (bit 0).comp (projectMap D k)
  have hv (j : Fin 2) : β (![s,g] j) = bit 0 (Octic.Elementary.gen 2 j) := by
    apply congrArg (bit 0)
    exact (congrArg (projection k) (congrArg Multiplicative.ofAdd (hy j))).trans (project k j)
  have hβs : β s = onBit := (hv 0).trans (by decide +kernel)
  have hβg : β g = 1 := (hv 1).trans (by decide +kernel)
  obtain ⟨z,hz,hβt,hβz,hαz⟩ := hp.normalize α β hαt hαs hαg hβs
  refine ⟨⟨![t,z],hz,fun j => Eq.trans ?_ (hy j)⟩⟩
  funext n
  apply hz.compare α β hαt hαz hβt hβz ((bit n).comp (readings D k))
    (x := ![t,z] j) (y := ![s,g] j)
  · fin_cases j
    · exact hαt.trans hαs.symm
    · exact hαz.trans hαg.symm
  · fin_cases j
    · exact hβt.trans hβs.symm
    · exact hβz.trans hβg.symm

def row : Row D k := Classical.choice (exists_row D k)

end UnitDistance.MixedTower.Tame
