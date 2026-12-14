module

public import UnitDistance.MixedTower.Groups.Full
public import UnitDistance.MixedTower.Groups.Overlap
public import UnitDistance.MixedTower.Groups.Valid

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The two interpolation problems and the relation between tame brackets

The ranks needed in the proof stop at degree three. In degree four
only separating functionals are needed.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic.Short

def e (i : Letters) : V := Pi.single i 1

def complete (s : List V) (n : ℕ) : Prop := spanList (s ++ (kept n).map e) = ⊤

theorem complete_zero : complete [] 0 := by
  apply top_unique
  intro v _
  have h : v = ∑ i : Letters, v i • e i := by
    ext i
    simp [e,Finset.sum_apply,Pi.single_apply]
  rw [h]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  change e i ∈ [] ++ (kept 0).map e
  exact List.mem_map.mpr ⟨i,by simp [kept],rfl⟩

theorem complete.zero {s : List V} {n : ℕ} (h : complete s n) (p : V →ₗ[K] K)
    (hk : ∀ i ∈ kept n, p (e i) = 0) (hs : ∀ x ∈ s, p x = 0) : p = 0 := by
  apply zero_on_spanning h
  rw [all_append,all_map]
  exact ⟨hs,hk⟩

def shifts (j : U × ℕ) : List W :=
  ((kept 0).map fun i => t12 (e i) j.1) ++
  ((kept j.2).map fun i => t21 j.1 (e i))

def thirdSystem : List W := (qInit cols).flatMap shifts ++ cInit cols

structure RankData : Prop where
  second : Full ((qInit cols).map Prod.fst)
  third : Full thirdSystem
  b : ∀ i, complete [a cols i,Groups.b cols i,c cols i] (skip3 i)
  c : ∀ i, complete [a cols i,Groups.b cols i,Groups.c cols i,f cols i] (skip4 i)
  ab : ∀ i, complete [Groups.c cols i] (skipC i)
  tame : ∀ i, complete [τ cols i,φ cols i] (skipT i)
  cap : ∀ i, complete [Groups.cap cols i] (skip7 i)

def omittedTensor : U := br11 (τ cols 1) (φ cols 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem dependence :
    (∑ i, (br11 (a cols i) (b cols i) + br11 (f cols i) (c cols i))) +
    br11 (τ cols 0) (φ cols 0) + br11 (τ cols 2) (φ cols 2) = omittedTensor := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  funext i j
  revert i j
  decide +kernel

theorem linked (p : U →ₗ[K] K)
    (hab : ∀ i, p (br11 (a cols i) (b cols i)) = 0)
    (hf : ∀ i, p (br11 (f cols i) (c cols i)) = 0)
    (ht : ∀ i, i ≠ 1 → p (br11 (τ cols i) (φ cols i)) = 0) :
    p omittedTensor = 0 := by
  rw [← dependence]
  simp only [map_add,map_sum,hab,hf,ht 0 (by decide),ht 2 (by decide),add_zero,
    Finset.sum_const_zero]

namespace Reading

structure CubicTop (v : W →ₗ[K] K) : Prop where
  left : ∀ j ∈ qInit cols, ∀ x : V, v (t12 x j.1) = 0
  right : ∀ j ∈ qInit cols, ∀ x : V, v (t21 j.1 x) = 0
  third : ∀ w ∈ cInit cols, v w = 0

structure QuarticTop (z : Z →ₗ[K] K) : Prop where
  second : ∀ j ∈ qInit cols, Top z j.1
  left : ∀ w ∈ cInit cols, ∀ x : V, z (t13 x w) = 0
  right : ∀ w ∈ cInit cols, ∀ x : V, z (t31 w x) = 0
  fourth : ∀ d ∈ dInit cols, z d = 0

theorem quartic_zero : QuarticTop 0 where
  second _ _ := ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  left _ _ _ := rfl
  right _ _ _ := rfl
  fourth _ _ := rfl

theorem cubic_zero : CubicTop 0 :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

variable {z : Z →ₗ[K] K} (h : QuarticTop z)

include h

theorem QuarticTop.toLeft (x : V) : CubicTop (z.comp (t13_right x)) where
  left j hj y := by
    rw [LinearMap.comp_apply,t13_right_apply,← t112]
    exact (h.second j hj).ll _
  right j hj y := by
    rw [LinearMap.comp_apply,t13_right_apply,← t121]
    exact (h.second j hj).lr _ _
  third w hw := h.left w hw _

theorem QuarticTop.toRight (x : V) : CubicTop (z.comp (t31_left x)) where
  left j hj y := (h.second j hj).lr _ _
  right j hj y := by
    rw [LinearMap.comp_apply,t31_left_apply,t211]
    exact (h.second j hj).rr _
  third w hw := h.right w hw _

theorem QuarticTop.omitted : Top z omittedTensor := by
  have vanish (p : U →ₗ[K] K) (hp : ∀ j ∈ qInit cols, p j.1 = 0) :
      p omittedTensor = 0 := by
    obtain ⟨D,T,_⟩ := (quad_all _ _ _ _).mp hp
    exact linked p (fun i => (D i).2.2.1) (fun i => (D i).2.2.2.2.2)
      (fun i => (T i).2.2)
  exact ⟨fun x => vanish (z.comp (t22_right x)) (fun j hj => (h.second j hj).ll x),
    fun x => vanish (z.comp (t22_left x)) (fun j hj => (h.second j hj).rr x),
    fun x y => vanish ((z.comp (t31_left y)).comp (t12_right x))
      (fun j hj => (h.second j hj).lr x y)⟩

end Reading
end UnitDistance.MixedTower.Groups
