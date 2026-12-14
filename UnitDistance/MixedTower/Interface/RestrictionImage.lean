module

public import UnitDistance.MixedTower.Interface.Sequence
public import UnitDistance.MixedTower.Local.AdicKernel

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Comparison with the adjoined local fields
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface.Stage

open Layers
attribute [local instance] Base.stage_finite Base.stage_galois

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D} (s : Stage R)

theorem restriction : s.Restriction where
  card v := Local.AdicKernel.card v s.K.val (Adjoined.galois v s.inclusion) s.m s.fixes
  fixed v := Local.AdicKernel.ker v s.K.val s.m s.fixes
  square i := Local.AdicKernel.square (D.tmPlace i) s.K.val
    (Adjoined.galois _ s.inclusion) s.m s.fixes (s.tm_square i)

end UnitDistance.MixedTower.Interface.Stage
