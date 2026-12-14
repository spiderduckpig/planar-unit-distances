module

public import UnitDistance.MixedTower.Groups.Readings

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open Octic.Short (Probe letter letter_one)
open scoped commutatorElement Classical

/-!
# Isolating a word using specified probes

If each bit of an ordered binary frame has a triangular reading which
vanishes on a word, the word is the identity. We keep the chosen probes
visible since the same two readings must work at all four dyadic places.
-/

variable {G P : Type} [Group G] [Group P]

theorem read_mul {n : ℕ} (p : Probe P n) (x y : P)
    (hx : x ∈ dimensionSubgroup (ZMod 2) P n) :
    p.φ (letter (x*y)) = p.φ (letter x) + p.φ (letter y) := by
  have hm : p.φ (letter x * letter y) = 0 :=
    p.kill (mul_mem_add (ZMod 2) P hx (letter_one y))
  have he : letter (x*y) = letter x + letter y + letter x * letter y := by
    rw [letter,letter,letter,← delta_mul]
    noncomm_ring
  rw [he,map_add,map_add,hm,add_zero]

variable {r : ℕ} {f : G →* P} {w : Fin r → ℕ} {g : Fin r → G}
open Frame

private theorem no_bits (F : Frame f w g) (s : List (Fin r))
    (hs : s.Pairwise (· < ·)) (b : Fin r → Bool)
    (hz : ∀ i : Fin r, ∃ p : Probe P (w i), p.φ (letter (f (product g b s))) = 0 ∧
      p.φ (letter (f (g i))) = 1 ∧
      ∀ j, i < j → w i = w j → p.φ (letter (f (g j))) = 0) :
    product g b s = 1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨h,hss⟩ := List.pairwise_cons.mp hs
    obtain ⟨p,hx,hp,hr⟩ := hz i
    have tail : p.φ (letter (f (product g b s))) = 0 := by
      clear hx hz ih hs hss
      induction s with
      | nil => simp [product,letter]
      | cons j s ih =>
        have hij := h j List.mem_cons_self
        have hj : p.φ (letter (f (g j))) = 0 := by
          rcases (F.mono i j hij).eq_or_lt with he | he
          · exact hr j hij he
          · exact p.zero_lt he (map_dimensionSubgroup_le (ZMod 2) G f _ ⟨_,F.mem j,rfl⟩)
        specialize ih (fun k hk => h k (List.mem_cons_of_mem _ hk))
        rw [product,map_mul]
        split
        · rw [read_mul _ _ _ (F.image_mem _ _ hij.le),hj,ih,zero_add]
        · rw [map_one,one_mul,ih]
    have hi : b i = false := by
      cases hbi : b i
      · rfl
      · rw [product,ite_eq_left hbi,map_mul,read_mul _ _ _ (F.image_mem i i le_rfl),
          hp,tail,add_zero] at hx
        exact (one_ne_zero hx).elim
    simp only [product,hi,Bool.false_eq_true,ite_false,one_mul] at hz ⊢
    exact ih hss hz

open Tier

def Off (f : G →* P) (x : G) {r : ℕ} (u : Fin r → G) (n k : ℕ) : Prop :=
  ∀ i, (i : Fin r).val < k → ∃ p : Probe P n, p.φ (letter (f x)) = 0 ∧
    ∀ j, p.φ (letter (f (u j))) = if j = i then 1 else 0

private theorem off_terms (q : Bool) (f : G →* P) (t : Fin 4 → G) (x : G)
    (hs : ∀ d, Off f x (terms t d) (d.val + 1) (used q d))
    (i : Tag) (hi : i.2.val < used q i.1) :
    ∃ p : Probe P (i.1.val+1), p.φ (letter (f x)) = 0 ∧
      p.φ (letter (f (terms t i.1 i.2))) = 1 ∧
      ∀ j : Tag, i ≠ j → i.1 = j.1 → p.φ (letter (f (terms t j.1 j.2))) = 0 := by
  rcases i with ⟨i,k⟩
  obtain ⟨p,hx,hp⟩ := hs i k hi
  refine ⟨p,hx,(hp k).trans (ite_eq_left rfl),?_⟩
  rintro ⟨j,l⟩ hne he
  change i = j at he
  subst j
  exact (hp l).trans (ite_eq_right fun h => hne (by subst l; rfl))

theorem isolated [Finite G] (q : Bool) (f : G →* P) (t : Fin 4 → G) (x : G)
    (hc : 2 ^ (if q then 13 else 11 : ℕ) = Nat.card G)
    (s1 : Off f x t 1 4) (s2 : Off f x (B2 t) 2 4)
    (s3 : Off f x (B3 t) 3 (if q then 2 else 1))
    (s4 : Off f x (B4 t) 4 (if q then 3 else 2)) : x = 1 := by
  have hs : ∀ d, Off f x (terms t d) (d.val + 1) (used q d) := by
    intro d
    fin_cases d
    · exact s1
    · exact s2
    · exact s3
    · exact s4
  have hw : ∀ i, weights q i = (Tier.index q i).1.val+1 := by cases q <;> decide +kernel
  have hb : ∀ i, (Tier.index q i).2.val < used q (Tier.index q i).1 := by
    cases q <;> decide +kernel
  have inj : ∀ i j, i < j → Tier.index q i ≠ Tier.index q j := by
    cases q <;> decide +kernel
  let g := fun i => terms t (Tier.index q i).1 (Tier.index q i).2
  have hr : ∀ i, ∃ p : Probe P (weights q i), p.φ (letter (f x)) = 0 ∧
      p.φ (letter (f (g i))) = 1 ∧
      ∀ j, i < j → weights q i = weights q j → p.φ (letter (f (g j))) = 0 := by
    intro i
    rw [hw]
    obtain ⟨p,hx,hp,hz⟩ := off_terms q f t x hs (Tier.index q i) (hb i)
    refine ⟨p,hx,hp,fun j hij he => hz (Tier.index q j) (inj i j hij) ?_⟩
    rw [hw j] at he
    exact Fin.ext (Nat.add_right_cancel he)
  let F : Frame f (weights q) g := by
    refine ⟨hc,?_,?_,?_,?_,?_⟩
    · cases q <;> decide +kernel
    · cases q <;> decide +kernel
    · cases q <;> decide +kernel
    · intro i
      rw [hw]
      exact terms_mem t _ _
    · intro i
      obtain ⟨p,_,hp⟩ := hr i
      exact ⟨p,hp⟩
  obtain ⟨b,he⟩ := F.surj x
  subst x
  exact no_bits F _ F.sorted b hr

end UnitDistance.MixedTower.Selective
