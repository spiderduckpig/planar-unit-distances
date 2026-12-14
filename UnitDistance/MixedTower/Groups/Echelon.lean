module

public import UnitDistance.MixedTower.Groups.Full
public import Mathlib.Data.Nat.Bitwise

@[expose] public section
set_option autoImplicit false

/-!
# Checking packed binary row reductions

A certificate contains distinct pivots, a table of rows indexed by their
pivots, and for each original row a list of earlier pivots to add to it.
The checker only needs shifts, tests and exclusive-or on natural numbers.
The proof uses an abstract binary space, so it also applies to tensors.
-/

namespace UnitDistance.MixedTower.Groups.Binary
open Module
local notation "K" => ZMod 2

def bit (x i : ℕ) : K := if x.testBit i then 1 else 0

theorem bit_xor (x y i : ℕ) : bit (x ^^^ y) i = bit x i + bit y i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide +kernel

theorem bit_and (x y i : ℕ) : bit (x &&& y) i = bit x i * bit y i := by
  unfold bit
  rw [Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide +kernel

theorem bit_shift (x i j : ℕ) : bit (x >>> i) j = bit x (i+j) := by
  simp [bit,Nat.testBit_shiftRight]

@[simp] theorem bit_zero (i : ℕ) : bit 0 i = 0 := by simp [bit]

structure Space (A : Type) [AddCommGroup A] [Module K A] where
  width : ℕ
  decode : ℕ → A
  xor : ∀ x y, decode (x ^^^ y) = decode x + decode y
  place : ∀ i, i < width → A →ₗ[K] K
  read : ∀ i hi x, place i hi (decode x) = bit x i

structure Step where
  pivot : ℕ
  use : List ℕ

def reduce (T : ℕ → ℕ) (x : ℕ) : List ℕ → ℕ
  | [] => x
  | i :: s => reduce T (x ^^^ T i) s

def run (w : ℕ) (T : ℕ → ℕ) : List ℕ → List Step → ℕ → Bool
  | [], [], _ => true
  | x::xs, h::hs, m =>
    let p := h.pivot
    let v := T p
    decide (p < w) && !m.testBit p && ((v >>> p) == 1) &&
      h.use.all (m.testBit ·) && (reduce T x h.use == v) &&
      run w T xs hs (m ||| 2^p)
  | _, _, _ => false

variable {A : Type} [AddCommGroup A] [Module K A] (E : Space A) (T : ℕ → ℕ)
    (U : Submodule K A)

def Present (i : ℕ) : Prop :=
  i < E.width ∧ T i >>> i = 1 ∧ E.decode (T i) ∈ U

theorem reduce_mem (m : ℕ) (S : Finset ℕ) (h : ∀ i, m.testBit i → i ∈ S)
    (he : ∀ i ∈ S, Present E T U i) (s : List ℕ) (hs : ∀ i ∈ s, m.testBit i)
    (x : ℕ) (hx : E.decode x ∈ U) : E.decode (reduce T x s) ∈ U := by
  induction s generalizing x with
  | nil => exact hx
  | cons i s ih =>
    rw [reduce]
    refine ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)) _ ?_
    rw [E.xor]
    exact U.add_mem hx (he i (h _ (hs i List.mem_cons_self))).2.2

theorem present (xs : List ℕ) (hs : List Step) (m : ℕ) (S : Finset ℕ)
    (hS : ∀ i, m.testBit i ↔ i ∈ S) (he : ∀ i ∈ S, Present E T U i)
    (hx : ∀ x ∈ xs, E.decode x ∈ U) (h : run E.width T xs hs m) :
    ∃ F : Finset ℕ, F.card = S.card + xs.length ∧ ∀ i ∈ F, Present E T U i := by
  induction xs generalizing hs m S with
  | nil => exact ⟨S,by simp,he⟩
  | cons x xs ih =>
    cases hs with
    | nil => simp [run] at h
    | cons s hs =>
      simp only [run,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq,
        List.all_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hw,hnew⟩,hp⟩,hu⟩,ht⟩,hr⟩ := h
      have hnot : s.pivot ∉ S := by rw [← hS,hnew]; decide
      have hi : ∀ i, (m ||| 2^s.pivot).testBit i ↔ i ∈ insert s.pivot S := by
        intro i
        rw [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,hS,decide_eq_true_eq,Finset.mem_insert]
        exact or_comm.trans (or_congr eq_comm Iff.rfl)
      have he' : ∀ i ∈ insert s.pivot S, Present E T U i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|h'
        · refine ⟨hw,hp,?_⟩
          rw [← ht]
          exact reduce_mem E T U m S (fun i => (hS i).mp) he _ hu x (hx x List.mem_cons_self)
        exact he _ h'
      obtain ⟨F,hF,hG⟩ := ih _ _ _ hi he' (fun x h => hx _ (List.mem_cons_of_mem _ h)) hr
      rw [Finset.card_insert_of_notMem hnot] at hF
      exact ⟨F,by rw [hF,List.length_cons]; omega,hG⟩

variable [FiniteDimensional K A]

theorem rank (F : Finset ℕ) (hp : ∀ i ∈ F, Present E T U i) :
    F.card ≤ finrank K U := by
  induction F using Finset.induction_on_max generalizing U with
  | empty => simp
  | insert a S hlt ih =>
    obtain ⟨ha,he,hu⟩ := hp a (Finset.mem_insert_self _ _)
    let l := E.place a ha
    have hla : l (E.decode (T a)) = 1 := by
      dsimp only [l]
      rw [E.read]
      change bit (T a) (a + 0) = 1
      rw [← bit_shift,he]
      decide +kernel
    have hl (i) (hi : i ∈ S) : l (E.decode (T i)) = 0 := by
      have h := (hp i (Finset.mem_insert_of_mem hi)).2.1
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hlt i hi)
      dsimp only [l]
      rw [E.read]
      have ea : a = i + (k + 1) := by omega
      rw [ea,← bit_shift,h]
      simp [bit,Nat.testBit_succ]
    have lt : U ⊓ LinearMap.ker l < U := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro h
      have hz : l (E.decode (T a)) = 0 := (h hu).2
      exact one_ne_zero (hla.symm.trans hz)
    have hS : ∀ i ∈ S, Present E T (U ⊓ LinearMap.ker l) i := by
      intro i hi
      obtain ⟨hi',e,h⟩ := hp i (Finset.mem_insert_of_mem hi)
      exact ⟨hi',e,h,hl i hi⟩
    rw [Finset.card_insert_of_notMem (fun h => (hlt a h).false)]
    exact Nat.succ_le_of_lt ((ih _ hS).trans_lt (Submodule.finrank_lt_finrank_of_lt lt))

theorem full (xs : List ℕ) (hs : List Step) (h : run E.width T xs hs 0) :
    Full (xs.map E.decode) := by
  let U := spanList (xs.map E.decode)
  have hm (x) (hx : x ∈ xs) : E.decode x ∈ U :=
    Submodule.subset_span (List.mem_map_of_mem hx)
  obtain ⟨F,hF,hp⟩ := present E T U xs hs 0 ∅ (by simp) (by simp) hm h
  have hle := rank E T U F hp
  simpa [Full,hF,U] using hle

end UnitDistance.MixedTower.Groups.Binary
