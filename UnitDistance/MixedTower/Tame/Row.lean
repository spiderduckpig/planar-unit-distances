module

public import UnitDistance.MixedTower.Tame.Obstruction
public import UnitDistance.MixedTower.Relations.Marked
public import UnitDistance.MixedTower.Interface.Restriction
public import UnitDistance.MixedTower.Base.Labels.Table

@[expose] public section
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The three tame rows

These two-bit projections are left inverses to the actual
two columns at each tame prime.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open Relations Groups Octic Interface

def size (k : Fin 3) : ℕ := if k = 0 then 9 else 5

theorem size_odd (k : Fin 3) : Odd (size k) := by
  unfold size
  split <;> norm_num

def mask (k : Fin 3) (i : Fin 2) : ℕ :=
  ![![272,16],![513,1],![1024,1]] k i

theorem masks : ∀ (k : Fin 3) (i j : Fin 2),
    dot (mask k i) (bits (label (tame k) j)) = if i = j then 1 else 0 := by
  decide +kernel

def projection (k : Fin 3) : Multiplicative V →* Elementary.D 2 where
  toFun x := Multiplicative.ofAdd fun i => dot (mask k i) x.toAdd
  map_one' := by apply Multiplicative.toAdd.injective; funext i; exact map_zero (dot (mask k i))
  map_mul' x y := by apply Multiplicative.toAdd.injective; funext i; exact map_add (dot (mask k i)) x.toAdd y.toAdd

theorem project (k : Fin 3) (j : Fin 2) :
    projection k (Multiplicative.ofAdd (bits (label (tame k) j))) = Elementary.gen 2 j := by
  apply Multiplicative.toAdd.injective
  funext i
  change dot (mask k i) (bits (label (tame k) j)) = (Elementary.gen 2 j).toAdd i
  rw [masks]
  fin_cases i <;> fin_cases j <;> decide +kernel

def bit {d : ℕ} (n : Fin d) : Elementary.D d →ₜ* Bit where
  toFun x := Multiplicative.ofAdd (x.toAdd n)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_of_discreteTopology

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B) (k : Fin 3)

abbrev readings := D.χ.comp (restrict (D.tmPlace k))

def projectMap : Abs (D.tmPlace k) →ₜ* Elementary.D 2 :=
  (⟨projection k, continuous_of_discreteTopology⟩ :
    Multiplicative V →ₜ* Elementary.D 2).comp (readings D k)

structure Row where
  x : Fin 2 → Abs (D.tmPlace k)
  pair : Pair (size k) (x 0) (x 1)
  reads : ∀ j, (readings D k (x j)).toAdd = bits (label (tame k) j)

variable {D k}

theorem Row.gen (r : Row D k) : Generates r.x :=
  (show ![r.x 0,r.x 1] = r.x by funext i; fin_cases i <;> rfl) ▸ r.pair.generates

def Row.map (_r : Row D k) (A : Dyadics) :
    Abs (D.tmPlace k) →ₜ* Disc (LocalGroup A (tame k)) :=
  (⟨projection k, continuous_of_discreteTopology⟩ :
    Multiplicative V →ₜ* Disc (LocalGroup A (tame k))).comp (readings D k)

theorem Row.letters (r : Row D k) (A : Dyadics) (i : Fin 2) :
    r.map A (r.x i) = localGen A (tame k) i := by
  change projection k (readings D k (r.x i)) = Elementary.gen 2 i
  exact (congrArg (projection k) (congrArg Multiplicative.ofAdd (r.reads i))).trans
    (project k i)

end UnitDistance.MixedTower.Tame
