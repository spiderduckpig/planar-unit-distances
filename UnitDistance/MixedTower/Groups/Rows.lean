module

public import UnitDistance.MixedTower.Groups.Jet
public import UnitDistance.MixedTower.Groups.ShortRel

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Rows for the mixed presentation

The quadratic list leaves out the native tame bracket. The mask paired
with each quadratic specifies which right shifts to omit in a basis of
the cubic relations. The corresponding syzygies are proved separately.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic.Short
open scoped commutatorElement

abbrev a {α : Type} (Y : Family α) (i : Fin 4) := Y (dy i) (0 : Fin 4)
abbrev b {α : Type} (Y : Family α) (i : Fin 4) := Y (dy i) (1 : Fin 4)
abbrev c {α : Type} (Y : Family α) (i : Fin 4) := Y (dy i) (2 : Fin 4)
abbrev f {α : Type} (Y : Family α) (i : Fin 4) := Y (dy i) (3 : Fin 4)
abbrev τ {α : Type} (Y : Family α) (i : Fin 3) := Y (tame i) (0 : Fin 2)
abbrev φ {α : Type} (Y : Family α) (i : Fin 3) := Y (tame i) (1 : Fin 2)
abbrev cap {α : Type} (Y : Family α) (i : Fin 4) := Y (seven i) (0 : Fin 1)

def familyMap {α β : Type} (g : α → β) (Y : Family α) : Family β :=
  fun j i => g (Y j i)

def cols : Family V := familyMap bits label

theorem first_cols {L : Lifts} (h : Realizes L) : familyMap M.a (X L) = cols :=
  funext fun j => funext fun k => X_first h j k

def skip3 : Fin 4 → ℕ := ![1664,1568,1344,1408]
def skip4 : Fin 4 → ℕ := ![1920,1824,1856,1416]
def skipC : Fin 4 → ℕ := ![1024,32,64,128]
def skipT : Fin 3 → ℕ := ![384,1536,1536]
def skip7 : Fin 4 → ℕ := ![1024,1024,256,1024]

def kept (k : ℕ) : List Letters := (List.finRange 11).filter fun i => !(k.testBit i.val)

variable {α β : Type}

def quadRows (sq : α → β) (br : α → α → β) (Y : Family α) : List (β × ℕ) :=
  ((List.finRange 4).flatMap fun i =>
    [(sq (b Y i),skip3 i),(sq (c Y i),skip4 i),
     (br (a Y i) (b Y i),skipC i),(br (a Y i) (c Y i),0),
     (br (b Y i) (c Y i),0),(br (f Y i) (c Y i),0)]) ++
  ((List.finRange 3).flatMap fun i =>
    [(sq (τ Y i),skipT i),(sq (φ Y i),skipT i)] ++
    if i = 1 then [] else [(br (τ Y i) (φ Y i),0)]) ++
  ((List.finRange 4).map fun i => (sq (cap Y i),skip7 i))

def cubicRows (nested : α → α → α → β) (Y : Family α) : List β :=
  (List.finRange 4).flatMap fun i =>
    [nested (f Y i) (f Y i) (b Y i),nested (a Y i) (f Y i) (b Y i)] ++
    if quaternion i then [] else [nested (a Y i) (f Y i) (a Y i)]

def quarticRows (fourth : α → β) (square : α → α → β)
    (nested : α → α → α → α → β) (pair : α → α → α → α → β)
    (Y : Family α) : List β :=
  (List.finRange 4).flatMap fun i =>
    [fourth (a Y i),square (f Y i) (b Y i),
     nested (f Y i) (a Y i) (f Y i) (a Y i),
     nested (a Y i) (f Y i) (f Y i) (a Y i),
     nested (a Y i) (a Y i) (f Y i) (a Y i),
     pair (f Y i) (a Y i) (f Y i) (b Y i),
     nested (b Y i) (f Y i) (f Y i) (a Y i),
     nested (b Y i) (a Y i) (f Y i) (a Y i),
     nested (c Y i) (f Y i) (f Y i) (a Y i),
     nested (c Y i) (a Y i) (f Y i) (a Y i)] ++
    if quaternion i then [] else [square (f Y i) (a Y i)]

def qRows := quadRows Jet.sq Jet.br
def cRows := cubicRows (fun x y z => Jet.br x ⁅y,z⁆)
def dRows := quarticRows (fun x => Jet.sq (x^2)) (fun x y => Jet.sq ⁅x,y⁆)
  (fun x y z t => Jet.br x ⁅y,⁅z,t⁆⁆) (fun x y z t => Jet.br ⁅x,y⁆ ⁅z,t⁆)

def qInit := quadRows (fun x => t11 x x) br11
def cInit := cubicRows (fun x y z => br12 x (br11 y z))
def dInit := quarticRows (fun x => t22 (t11 x x) (t11 x x))
  (fun x y => t22 (br11 x y) (br11 x y))
  (fun x y z t => br13 x (br12 y (br11 z t)))
  (fun x y z t => br22 (br11 x y) (br11 z t))

theorem all_flat (s : List α) (g : α → List β) (p : β → Prop) :
    (∀ x ∈ s.flatMap g, p x) ↔ ∀ y ∈ s, ∀ x ∈ g y, p x := by
  simp [List.mem_flatMap]
  grind

theorem all_cond (b : Prop) [Decidable b] (x : α) (p : α → Prop) :
    (∀ y ∈ (if b then [] else [x]), p y) ↔ (¬ b → p x) := by
  split <;> simp_all

theorem all_append (s t : List α) (p : α → Prop) :
    (∀ x ∈ s ++ t, p x) ↔ (∀ x ∈ s, p x) ∧ (∀ x ∈ t, p x) := by
  simp only [List.mem_append]; grind

theorem all_cons (a : α) (s : List α) (p : α → Prop) :
    (∀ x ∈ a::s, p x) ↔ p a ∧ (∀ x ∈ s, p x) := by
  simp only [List.mem_cons]; grind

theorem all_map (s : List α) (g : α → β) (p : β → Prop) :
    (∀ x ∈ s.map g, p x) ↔ ∀ y ∈ s, p (g y) := by
  simp only [List.mem_map]; grind

theorem all_end (p : α → Prop) : (∀ x ∈ ([] : List α), p x) ↔ True := by simp

theorem quad_all (s : α → β) (d : α → α → β) (Y : Family α) (p : β × ℕ → Prop) :
    (∀ j ∈ quadRows s d Y, p j) ↔
      (∀ i, p (s (b Y i),skip3 i) ∧ p (s (c Y i),skip4 i) ∧
         p (d (a Y i) (b Y i),skipC i) ∧ p (d (a Y i) (c Y i),0) ∧
         p (d (b Y i) (c Y i),0) ∧ p (d (f Y i) (c Y i),0)) ∧
      (∀ i, p (s (τ Y i),skipT i) ∧ p (s (φ Y i),skipT i) ∧
         (i ≠ 1 → p (d (τ Y i) (φ Y i),0))) ∧
      (∀ i, p (s (cap Y i),skip7 i)) := by
  simp only [quadRows,all_append,all_flat,all_map,all_cond,all_cons,all_end,
    List.mem_finRange,forall_true_left,and_true,and_assoc,Bool.not_eq_true]

theorem cubic_all (d : α → α → α → β) (Y : Family α) (p : β → Prop) :
    (∀ j ∈ cubicRows d Y, p j) ↔
      ∀ i, p (d (f Y i) (f Y i) (b Y i)) ∧ p (d (a Y i) (f Y i) (b Y i)) ∧
         (quaternion i = false → p (d (a Y i) (f Y i) (a Y i))) := by
  simp only [cubicRows,all_append,all_flat,all_map,all_cond,all_cons,all_end,
    List.mem_finRange,forall_true_left,and_true,and_assoc,Bool.not_eq_true]

theorem quartic_all (g : α → β) (s : α → α → β) (n d : α → α → α → α → β)
    (Y : Family α) (p : β → Prop) :
    (∀ j ∈ quarticRows g s n d Y, p j) ↔
      ∀ i, p (g (a Y i)) ∧ p (s (f Y i) (b Y i)) ∧
       p (n (f Y i) (a Y i) (f Y i) (a Y i)) ∧
       p (n (a Y i) (f Y i) (f Y i) (a Y i)) ∧
       p (n (a Y i) (a Y i) (f Y i) (a Y i)) ∧
       p (d (f Y i) (a Y i) (f Y i) (b Y i)) ∧
       p (n (b Y i) (f Y i) (f Y i) (a Y i)) ∧
       p (n (b Y i) (a Y i) (f Y i) (a Y i)) ∧
       p (n (c Y i) (f Y i) (f Y i) (a Y i)) ∧
       p (n (c Y i) (a Y i) (f Y i) (a Y i)) ∧
       (quaternion i = false → p (s (f Y i) (a Y i))) := by
  simp only [quarticRows,all_append,all_flat,all_map,all_cond,all_cons,all_end,
    List.mem_finRange,forall_true_left,and_true,and_assoc,Bool.not_eq_true]

end UnitDistance.MixedTower.Groups
