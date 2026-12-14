module

public import UnitDistance.MixedTower.Interface.Range
public import UnitDistance.MixedTower.Local.Realization

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Existence of the arithmetic tower

Choose the two dyadic models and transport them to the other two
places. All finite quotients used below retain the finite detector.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B)

theorem exists_dyadic (i : Fin 4) : Nonempty (DyRow D i) := by
  obtain ⟨E,hf,hg,P,s,b,ha,hb,hc,ht⟩ := (D.dyadic i).exists_realization (Groups.quaternion i)
  exact dyRow_of_field D i E P s b ha hb hc ht

theorem exists_rows : Nonempty (Rows D) := by
  obtain ⟨r⟩ := exists_dyadic D 0
  obtain ⟨s⟩ := exists_dyadic D 1
  exact rows_of_two r s (atSeven D)

theorem tower :
    ∃ (B : Type) (_ : Field B) (_ : NumberField B) (D : Base.Data B) (R : Rows D),
      ∀ n : ℕ, ∃ s : Stage R, n ≤ Module.finrank B s.K := by
  obtain ⟨B,hB,hN,D,_⟩ := Base.exists_data
  obtain ⟨R⟩ := exists_rows D
  refine ⟨B,hB,hN,D,R,fun n => ?_⟩
  obtain ⟨s,h⟩ := R.stages n
  exact ⟨s,s.index.symm ▸ h⟩

end UnitDistance.MixedTower.Interface
