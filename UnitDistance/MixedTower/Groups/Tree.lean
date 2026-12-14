module

public import UnitDistance.MixedTower.Groups.Echelon

@[expose] public section

namespace UnitDistance.MixedTower.Groups.Binary

/-- A sparse read-only table for replaying elimination certificates. -/
inductive Tree where
  | empty
  | leaf (x : ℕ)
  | branch (l r : Tree)

def Tree.atKey : Tree → ℕ → ℕ
  | .empty, _ => 0
  | .leaf x, _ => x
  | .branch l r, k =>
    if k % 2 == 0 then l.atKey (k >>> 1) else r.atKey (k >>> 1)

end UnitDistance.MixedTower.Groups.Binary
