module

public import UnitDistance.MixedTower.Interface.Twin
public import UnitDistance.MixedTower.Base.Seven.Table
public import UnitDistance.MixedTower.Tame.Construct

@[expose] public section
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The eleven decomposition maps as one input to the presentation
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface
open Groups Relations

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B)

structure Seven where
  v : Fin 4 → Base.Place B
  norm : ∀ i, (v i).asIdeal.absNorm = 49
  exhaust : ∀ w : Base.Place B, w.asIdeal.absNorm = 49 → ∃ i, v i = w
  f : ∀ i, Abs (v i)
  reads : ∀ i, (D.χ (restrict (v i) (f i))).toAdd = bits (Groups.label (seven i) (0 : Fin 1))
  cyclic : ∀ i g, restrict (v i) g ∈
    closure (Subgroup.zpowers (restrict (v i) (f i)) : Set (Base.Γ B))

def atSeven : Seven D where
  v := D.sevenPlace
  norm := D.sevenPlace_norm
  exhaust := D.sevenPlace_exhaust
  f := D.sevenFrob
  reads := D.seven_label
  cyclic := D.seven_closure

structure Rows where
  r : ∀ i, DyRow D i
  twin : ∀ i, ∃ j, Twin (r i) (r j)
  u : Seven D

variable {D}

theorem rows_of_two (r : DyRow D 0) (s : DyRow D 1) (z : Seven D) : Nonempty (Rows D) := by
  obtain ⟨r',hr⟩ := exists_twin r
  obtain ⟨s',hs⟩ := exists_twin s
  let R : ∀ i, DyRow D i := Fin.cons r (Fin.cons s (Fin.cons r' (Fin.cons s' (fun k => Fin.elim0 k))))
  refine ⟨⟨R,?_,z⟩⟩
  intro i
  fin_cases i
  · exact ⟨2,hr⟩
  · exact ⟨3,hs⟩
  · exact ⟨0,hr.symm⟩
  · exact ⟨1,hs.symm⟩

namespace Rows
variable (R : Rows D)

def A : Dyadics where
  G i := (R.r i).G
  group i := (R.r i).group
  data i := (R.r i).p

def a : Presentation.LettersAt (B := B)
  | .inl i => (R.r i).image
  | .inr (.inl i) => fun k => restrict (D.tmPlace i) ((Tame.row D i).x k)
  | .inr (.inr i) => fun _ => restrict (R.u.v i) (R.u.f i)

theorem labels : Presentation.Labelled (D := D) R.a := by
  rintro (i|i|i) k
  · exact (R.r i).reads k
  · exact (Tame.row D i).reads k
  · exact R.u.reads i

theorem tame_rel : R.a omitted (1 : Fin 2) * R.a omitted (0 : Fin 2) =
    R.a omitted (0 : Fin 2) ^ 5 * R.a omitted (1 : Fin 2) :=
  (Tame.row D 1).pair.relation (has_basis B (Base.S B)) (restrict (D.tmPlace 1))

def dyMap (i : Fin 4) :
    Abs (D.dyPlace i) →ₜ* Disc (LocalGroup R.A (dy i)) := (R.r i).δ

theorem dy_gen (i : Fin 4) (k : Fin 4) :
    R.dyMap i ((R.r i).x k) = localGen R.A (dy i) k := (R.r i).letters k

theorem dy_eq {P : Presentation D} {L : Lifts} (C : Covers P R.A L R.a)
    (i : Fin 4) (g : Abs (D.dyPlace i)) :
    C.q (restrict _ g) = localMap R.A L (dy i) (R.dyMap i g) :=
  C.local_eq (dy i) (R.r i).x (R.r i).gen (restrict _) (R.dyMap i)
    (fun _ => rfl) (R.dy_gen i) g

theorem tm_eq {P : Presentation D} {L : Lifts} (C : Covers P R.A L R.a)
    (i : Fin 3) (g : Abs (D.tmPlace i)) :
    C.q (restrict _ g) = localMap R.A L (tame i) ((Tame.row D i).map R.A g) :=
  C.local_eq (tame i) (Tame.row D i).x (Tame.row D i).gen (restrict _) ((Tame.row D i).map R.A)
    (fun _ => rfl) ((Tame.row D i).letters R.A) g

end Rows
end UnitDistance.MixedTower.Interface
