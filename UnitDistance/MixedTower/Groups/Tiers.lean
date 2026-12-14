module

public import UnitDistance.MixedTower.Groups.Directions

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

namespace Tier

variable {G P : Type} [Group G] [Group P]

def B2 (t : Fin 4 → G) : Fin 4 → G :=
  ![t 0 ^ 2, ⁅t 3,t 0⁆, ⁅t 3,t 1⁆, t 3 ^ 2]

def B3 (t : Fin 4 → G) : Fin 2 → G :=
  ![⁅t 3,⁅t 3,t 0⁆⁆, ⁅t 0,⁅t 3,t 0⁆⁆]

def B4 (t : Fin 4 → G) : Fin 3 → G :=
  ![⁅t 3,⁅t 3,⁅t 3,t 0⁆⁆⁆, t 3 ^ 4, ⁅t 3,t 0⁆ ^ 2]

def dim : Fin 4 → ℕ := ![4,4,2,3]

def used (q : Bool) : Fin 4 → ℕ := ![4,4,if q then 2 else 1,if q then 3 else 2]

def terms (t : Fin 4 → G) : (i : Fin 4) → Fin (dim i) → G
  | ⟨0,_⟩ => t
  | ⟨1,_⟩ => B2 t
  | ⟨2,_⟩ => B3 t
  | ⟨3,_⟩ => B4 t

def Sep {r : ℕ} (f : G →* P) (t : Fin r → G) (n k : ℕ) : Prop :=
  ∀ i, (i : Fin r).val < k → ∃ p : Probe P n,
    ∀ j, p.φ (letter (f (t j))) = if j = i then 1 else 0

theorem terms_mem (t : Fin 4 → G) (i : Fin 4) (j : Fin (dim i)) :
    terms t i j ∈ dimensionSubgroup K G (i.val+1) := by
  have mem1 (x : G) : x ∈ dimensionSubgroup K G 1 := by simp
  have mem2 (x y : G) : ⁅x,y⁆ ∈ dimensionSubgroup K G 2 :=
    commutator_mem K G (m := 1) (n := 1) (mem1 x) (mem1 y)
  have sq2 (x : G) : x^2 ∈ dimensionSubgroup K G 2 :=
    square_mem K G (n := 1) (mem1 x)
  have mem3 (x y z : G) : ⁅x,⁅y,z⁆⁆ ∈ dimensionSubgroup K G 3 :=
    commutator_mem K G (m := 1) (n := 2) (mem1 x) (mem2 y z)
  fin_cases i
  · exact mem1 _
  · change Fin 4 at j
    fin_cases j
    · exact sq2 _
    · exact mem2 _ _
    · exact mem2 _ _
    · exact sq2 _
  · change Fin 2 at j
    fin_cases j <;> exact mem3 _ _ _
  · change Fin 3 at j
    fin_cases j
    · exact commutator_mem K G (m := 1) (n := 3) (mem1 _) (mem3 _ _ _)
    · change t 3 ^ 4 ∈ dimensionSubgroup K G 4
      rw [show t 3 ^ 4 = (t 3 ^ 2)^2 from pow_mul _ 2 2]
      exact square_mem K G (n := 2) (sq2 _)
    · exact square_mem K G (n := 2) (mem2 _ _)

abbrev Tag := Σ i : Fin 4, Fin (dim i)

def index : (q : Bool) → Fin (if q then 13 else 11) → Tag
  | true => ![⟨0,(0:Fin 4)⟩,⟨0,(1:Fin 4)⟩,⟨0,(2:Fin 4)⟩,⟨0,(3:Fin 4)⟩,⟨1,(0:Fin 4)⟩,⟨1,(1:Fin 4)⟩,⟨1,(2:Fin 4)⟩,⟨1,(3:Fin 4)⟩,
      ⟨2,(0:Fin 2)⟩,⟨2,(1:Fin 2)⟩,⟨3,(0:Fin 3)⟩,⟨3,(1:Fin 3)⟩,⟨3,(2:Fin 3)⟩]
  | false => ![⟨0,(0:Fin 4)⟩,⟨0,(1:Fin 4)⟩,⟨0,(2:Fin 4)⟩,⟨0,(3:Fin 4)⟩,⟨1,(0:Fin 4)⟩,⟨1,(1:Fin 4)⟩,⟨1,(2:Fin 4)⟩,⟨1,(3:Fin 4)⟩,
      ⟨2,(0:Fin 2)⟩,⟨3,(0:Fin 3)⟩,⟨3,(1:Fin 3)⟩]

theorem read_terms (q : Bool) (f : G →* P) (t : Fin 4 → G)
    (hs : ∀ d, Sep f (terms t d) (d.val + 1) (used q d))
    (i : Tag) (hi : i.2.val < used q i.1) :
    ∃ p : Probe P (i.1.val+1), p.φ (letter (f (terms t i.1 i.2))) = 1 ∧
      ∀ j : Tag, i ≠ j → i.1 = j.1 → p.φ (letter (f (terms t j.1 j.2))) = 0 := by
  rcases i with ⟨i,k⟩
  obtain ⟨p,hp⟩ := hs i k hi
  refine ⟨p,(hp k).trans (if_pos rfl),?_⟩
  rintro ⟨j,l⟩ hne he
  change i = j at he
  subst j
  exact (hp l).trans (if_neg fun h => hne (by subst l; rfl))

theorem directions [Finite G] (q : Bool) (f : G →* P) (t : Fin 4 → G)
    (hc : 2 ^ (if q then 13 else 11 : ℕ) = Nat.card G)
    (s1 : Sep f t 1 4) (s2 : Sep f (B2 t) 2 4)
    (s3 : Sep f (B3 t) 3 (if q then 2 else 1))
    (s4 : Sep f (B4 t) 4 (if q then 3 else 2)) :
    Nonempty (Fox.Directions f (weights q)) := by
  have hs : ∀ d, Sep f (terms t d) (d.val + 1) (used q d) := by
    intro d
    fin_cases d
    · exact s1
    · exact s2
    · exact s3
    · exact s4
  have hw : ∀ i, weights q i = (index q i).1.val+1 := by cases q <;> decide +kernel
  have hb : ∀ i, (index q i).2.val < used q (index q i).1 := by cases q <;> decide +kernel
  have inj : ∀ i j, i < j → index q i ≠ index q j := by cases q <;> decide +kernel
  let g := fun i => terms t (index q i).1 (index q i).2
  refine ⟨(show Frame f (weights q) g from ?_).directions⟩
  refine ⟨hc,?_,?_,?_,?_,?_⟩
  · cases q <;> decide +kernel
  · cases q <;> decide +kernel
  · cases q <;> decide +kernel
  · intro i
    rw [hw]
    exact terms_mem t _ _
  · intro i
    rw [hw]
    obtain ⟨p,hp,hz⟩ := read_terms q f t hs (index q i) (hb i)
    refine ⟨p,hp,fun j hij he => hz (index q j) (inj i j hij) ?_⟩
    rw [hw j] at he
    exact Fin.ext (Nat.add_right_cancel he)

end Tier
end UnitDistance.MixedTower.Groups
