module

public import UnitDistance.MixedTower.Local.Presentation
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group

@[expose] public section
set_option autoImplicit false

/-!
# Bounding finite groups by collection

One can verify maps out of each dyadic factor by bounding the graph
of the desired homomorphism. These estimates only require upper bounds
on orders and a triangular list of commutator relations.
-/

namespace UnitDistance.MixedTower.Groups
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {S : Set G} (x : G) {n : ℕ}

theorem collect (hn : 0 < n) (hp : x ^ n = 1)
    (hc : ∀ y ∈ S, ⁅x,y⁆ ∈ closure S) (a : G) (ha : a ∈ closure (insert x S)) :
    ∃ h ∈ closure S, ∃ i : Fin n, h * x ^ i.val = a := by
  let B := closure S
  let p (a : G) := ∃ h ∈ B, ∃ i : Fin n, h * x ^ i.val = a
  have norm : B ≤ B.comap (MulAut.conj x).toMonoidHom := by
    refine (closure_le _).mpr ?_
    intro y hy
    change x*y*x⁻¹ ∈ B
    have hm := B.mul_mem (hc y hy) (subset_closure hy)
    simpa [commutatorElement_def] using hm
  have step (v : G) (hv : p v) : p (x*v) := by
    obtain ⟨h,hh,i,rfl⟩ := hv
    refine ⟨x*h*x⁻¹,norm hh,⟨(i.val+1)%n,Nat.mod_lt _ hn⟩,?_⟩
    dsimp only
    rw [← pow_eq_pow_mod _ hp, pow_succ']
    group
  have step' (v : G) (hv : p v) (m : ℕ) : p (x^m*v) := by
    induction m with
    | zero => simpa
    | succ m ih => rw [pow_succ',mul_assoc]; exact step _ ih
  have mul (y v : G) (hy : y ∈ B) (hv : p v) : p (y*v) := by
    obtain ⟨h,hh,i,rfl⟩ := hv
    exact ⟨y*h,B.mul_mem hy hh,i,mul_assoc _ _ _⟩
  change p a
  induction ha using Subgroup.closure_induction_left with
  | one => exact ⟨1,B.one_mem,⟨0,hn⟩,by simp⟩
  | mul_left y hy v _ ih =>
    rcases hy with rfl | hy
    · exact step v ih
    · exact mul y v (subset_closure hy) ih
  | inv_mul_cancel y hy v _ ih =>
    rcases hy with rfl | hy
    · have h : y^(n-1) = y⁻¹ := eq_inv_iff_mul_eq_one.mpr (by
        rw [← pow_succ, Nat.sub_add_cancel hn, hp])
      rw [← h]
      exact step' v ih _
    · exact mul _ v (B.inv_mem (subset_closure hy)) ih

theorem card_insert [Finite G] (hn : 0 < n) (hp : x ^ n = 1)
    (hc : ∀ y ∈ S, ⁅x,y⁆ ∈ closure S) :
    Nat.card (closure (insert x S)) ≤ Nat.card (closure S) * n := by
  let H := closure (insert x S)
  have hs : closure S ≤ H := closure_mono (Set.subset_insert _ _)
  have hx : x ∈ H := subset_closure (Set.mem_insert x S)
  let f (p : closure S × Fin n) : H :=
    ⟨p.1.val * x ^ p.2.val, H.mul_mem (hs p.1.property) (H.pow_mem hx _)⟩
  have h : Function.Surjective f := by
    intro a
    obtain ⟨h,hh,i,he⟩ := collect x hn hp hc a.val a.property
    exact ⟨(⟨h,hh⟩,i),Subtype.ext he⟩
  simpa only [Nat.card_prod,Nat.card_fin] using Nat.card_le_card_of_surjective f h

end UnitDistance.MixedTower.Groups
