module

public import UnitDistance.MixedTower.Interface.Stage

@[expose] public section
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Exact local orders in every selected finite quotient

Every image lies in the prescribed finite subgroup. The reverse
inclusion follows because the images contain its generators. The
finite test quotient ensures that this subgroup embeds faithfully.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface.Stage

open Groups Relations Octic

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Stage R)

abbrev decomp (v : Base.Place B) := s.m.comp (restrict v).toMonoidHom

theorem dy_action (i : Fin 4) (g : Abs (D.dyPlace i)) :
    s.decomp _ g = s.localImage (dy i) (R.dyMap i g) := by
  change s.m (restrict _ g) = s.p (localMap R.A s.L (dy i) (R.dyMap i g))
  rw [← s.m_eq,R.dy_eq s.C i]

theorem dy_ker (i : Fin 4) :
    (s.decomp (D.dyPlace i)).ker = (R.r i).δ.toMonoidHom.ker := by
  ext g
  rw [MonoidHom.mem_ker,s.dy_action, map_eq_one_iff _ (s.detect _)]
  rfl

theorem tm_action (i : Fin 3) (g : Abs (D.tmPlace i)) :
    s.decomp _ g = s.localImage (tame i) ((Tame.row D i).map R.A g) := by
  change s.m (restrict _ g) = s.p (localMap R.A s.L (tame i) _)
  rw [← s.m_eq,R.tm_eq s.C i]

theorem sv_action (i : Fin 4) (g : Abs (R.u.v i)) :
    s.decomp _ g ∈ (s.localImage (seven i)).range := by
  obtain ⟨z,hz⟩ := R.seven_mem s.C i g
  exact ⟨z,(congrArg s.p hz).trans (s.m_eq _)⟩

def whereAt (R : Rows D) : Index → Base.Place B
  | .inl i => D.dyPlace i
  | .inr (.inl i) => D.tmPlace i
  | .inr (.inr i) => R.u.v i

def letter (R : Rows D) : ∀ j : Index, Fin (arity j) → Abs (whereAt (R := R) j)
  | .inl i => (R.r i).x
  | .inr (.inl i) => (Tame.row D i).x
  | .inr (.inr i) => fun _ => R.u.f i

theorem letter_eq (j : Index) (k : Fin (arity j)) :
    restrict _ (letter (R := R) j k) = R.a j k := by
  rcases j with i|i|i <;> rfl

theorem local_range (j : Index) :
    (s.decomp (whereAt (R := R) j)).range = (s.localImage j).range := by
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    rcases j with i|i|i
    · exact ⟨_,(s.dy_action i g).symm⟩
    · exact ⟨_,(s.tm_action i g).symm⟩
    · exact s.sv_action i g
  let H := (s.decomp (whereAt (R := R) j)).range
  have h : Subgroup.closure (Set.range (localGen R.A j)) ≤ H.comap (s.localImage j) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨letter R j k,?_⟩
    change s.m (restrict _ (letter (R := R) j k)) = s.p (localMap R.A s.L j (localGen R.A j k))
    rw [letter_eq,← s.C.gen,s.m_eq]
  rw [localGen_top] at h
  rintro _ ⟨x,rfl⟩
  exact h (Subgroup.mem_top x)

theorem card (j : Index) :
    Nat.card (s.decomp (whereAt (R := R) j)).range = Nat.card (LocalGroup R.A j) := by
  rw [s.local_range]
  exact Nat.card_range_of_injective (s.detect j)

theorem dy_card (i : Fin 4) :
    Nat.card (s.decomp (D.dyPlace i)).range = if quaternion i then 8192 else 2048 :=
  (s.card (dy i)).trans (R.r i).p.card

theorem tm_card (i : Fin 3) :
    Nat.card (s.decomp (D.tmPlace i)).range = 4 :=
  (s.card (tame i)).trans (Elementary.card 2)

theorem tm_square (i : Fin 3) (x : (s.decomp (D.tmPlace i)).range) : x ^ 2 = 1 := by
  apply Subtype.ext
  obtain ⟨g,hg⟩ := x.property
  change (x : s.H) ^ 2 = 1
  rw [← hg,s.tm_action,← map_pow]
  have h : ∀ y : Elementary.D 2, y ^ 2 = 1 := by
    intro y
    apply Multiplicative.toAdd.injective
    funext k
    rw [sq]
    exact (by decide +kernel : ∀ a : F, a+a=0) _
  exact (congrArg (s.localImage (tame i)) (h _)).trans (map_one _)

theorem sv_card (i : Fin 4) :
    Nat.card (s.decomp (R.u.v i)).range = 2 :=
  (s.card (seven i)).trans (Elementary.card 1)

end UnitDistance.MixedTower.Interface.Stage
