module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Image
public import Mathlib.Tactic.NormNum

@[expose] public section
set_option autoImplicit false

/-!
# Possible additional prime norms below sixteen million

The first two candidates are the squares of 1879 and 1999. All remaining
entries are degree-one candidates. No assumption that they occur is used.
-/

namespace UnitDistance.MixedTower.Selective

def exceptions : List ℕ := [
  3530641, 3996001, 4252681, 4854361, 5328049, 6544009,
  7728601, 8030569, 8165401, 8240809, 8926609, 9188401,
  9236449, 9284929, 10082089, 10353481, 11205289, 11423761,
  12037681, 12460081, 14868361, 15257761, 15312169, 15966529]

theorem exceptions_floor : ∀ q ∈ exceptions, 3500000 ≤ q ∧ q < 16000000 := by
  decide +kernel

theorem first_exception : 3530641 ∈ exceptions := by decide +kernel
theorem second_exception : 3996001 ∈ exceptions := by decide +kernel

end UnitDistance.MixedTower.Selective
