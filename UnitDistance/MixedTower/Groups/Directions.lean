module

public import UnitDistance.MixedTower.Groups.Family
public import UnitDistance.Octic.Short.Stable
public import UnitDistance.Octic.Group.Difference

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Binary coordinates from local probes

Lower-triangular separating forms suffice. An ordered product using each
of the directions at most once is injective by successively reading its
first bit. The order of the local group gives surjectivity, so no explicit
coordinate law in the local group is needed.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short

variable {G P : Type} [Group G] [Group P] {r : ℕ}

/-- A binary normal form in the source certified by probes on the target. -/
structure Frame (f : G →* P) (w : Fin r → ℕ) (g : Fin r → G) where
  card : 2^r = Nat.card G
  sorted : (List.finRange r).Pairwise (· < ·)
  mono : ∀ i j, i < j → w i ≤ w j
  pos : ∀ i, 1 ≤ w i
  mem : ∀ i, g i ∈ dimensionSubgroup K G (w i)
  read : ∀ i, ∃ p : Probe P (w i), p.φ (letter (f (g i))) = 1 ∧
    ∀ j, i < j → w i = w j → p.φ (letter (f (g j))) = 0

namespace Frame

variable {f : G →* P} {w : Fin r → ℕ} {g : Fin r → G} (F : Frame f w g)

def product (g : Fin r → G) (b : Fin r → Bool) : List (Fin r) → G
  | [] => 1
  | i::s => (if b i then g i else 1) * product g b s

theorem prod_mem (H : Subgroup G) (s : List (Fin r)) (b : Fin r → Bool)
    (h : ∀ i ∈ s, g i ∈ H) : product g b s ∈ H := by
  induction s with
  | nil => exact H.one_mem
  | cons i s ih =>
    rw [product]
    refine H.mul_mem ?_ (ih fun j hj => h j (List.mem_cons_of_mem _ hj))
    split
    · exact h i (List.mem_cons_self)
    · exact H.one_mem

include F

theorem image_mem (i j : Fin r) (h : i ≤ j) :
    f (g j) ∈ dimensionSubgroup K P (w i) := by
  have he : w i ≤ w j := h.eq_or_lt.elim (fun e => e ▸ le_rfl) (F.mono i j)
  exact dimensionSubgroup_antitone K P he
    (map_dimensionSubgroup_le K G f _ ⟨_,F.mem j,rfl⟩)

theorem read_bit (i : Fin r) (s : List (Fin r)) (hs : ∀ j ∈ s, i < j) :
    ∃ p : Probe P (w i), ∀ b : Fin r → Bool,
      p.φ (letter (f (product g b (i::s)))) = if b i then 1 else 0 := by
  obtain ⟨p,hp,hz⟩ := F.read i
  have mul (x y : P) (hx : x ∈ dimensionSubgroup K P (w i)) :
      p.φ (letter (x*y)) = p.φ (letter x) + p.φ (letter y) := by
    have hm : p.φ (letter x * letter y) = 0 :=
      p.kill (mul_mem_add K P hx (letter_one y))
    have he : letter (x*y) = letter x + letter y + letter x * letter y := by
      rw [letter,letter,letter,← delta_mul]
      noncomm_ring
    rw [he,map_add,map_add,hm,add_zero]
  refine ⟨p,fun b => ?_⟩
  have tail : p.φ (letter (f (product g b s))) = 0 := by
    induction s with
    | nil => simp [product,letter]
    | cons j s ih =>
      have hij := hs j List.mem_cons_self
      have hj : p.φ (letter (f (g j))) = 0 := by
        rcases (F.mono i j hij).eq_or_lt with he | he
        · exact hz j hij he
        · exact p.zero_lt he (map_dimensionSubgroup_le K G f _ ⟨_,F.mem j,rfl⟩)
      specialize ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))
      rw [product,map_mul]
      split
      · rw [mul _ _ (F.image_mem _ _ hij.le),hj,ih,zero_add]
      · rw [map_one,one_mul,ih]
  rw [product,map_mul]
  split
  · rw [mul _ _ (F.image_mem i i le_rfl),hp,tail,add_zero]
  · rw [map_one,one_mul,tail]

theorem agree (s : List (Fin r)) (hs : s.Pairwise (· < ·)) (b c : Fin r → Bool)
    (he : product g b s = product g c s) : ∀ i ∈ s, b i = c i := by
  induction s with
  | nil => simp
  | cons i s ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨p,hp⟩ := F.read_bit i s h
    have eq := (hp b).symm.trans ((congrArg (fun x => p.φ (letter (f x))) he).trans (hp c))
    have hi : b i = c i := by
      cases hb : b i <;> cases hc : c i <;> simp_all only [ite_false,ite_true,
        Bool.false_eq_true,zero_ne_one,one_ne_zero]
    rw [product,product,hi] at he
    intro j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · exact hi
    · exact ih hs (mul_left_cancel he) j hj

theorem surj [Finite G] : Function.Surjective (fun b => product g b (List.finRange r)) := by
  have inj : Function.Injective (fun b => product g b (List.finRange r)) := by
    intro b c he
    exact funext fun i => F.agree _ F.sorted b c he i (List.mem_finRange i)
  apply (inj.bijective_of_nat_card_le _).2
  rw [Nat.card_fun,Nat.card_fin,← F.card]
  simp

theorem tail (n : ℕ) (s : List (Fin r)) (hs : s.Pairwise (· < ·)) (b : Fin r → Bool)
    (hx : f (product g b s) ∈ dimensionSubgroup K P n) :
    product g b s ∈ Subgroup.closure {x | ∃ i, n ≤ w i ∧ x = g i} := by
  induction s with
  | nil => exact Subgroup.one_mem _
  | cons i s ih =>
    obtain ⟨h,hs⟩ := List.pairwise_cons.mp hs
    by_cases hi : n ≤ w i
    · apply prod_mem
      intro j hj
      apply Subgroup.subset_closure
      refine ⟨j,?_,rfl⟩
      rcases List.mem_cons.mp hj with rfl|hj
      · exact hi
      · exact hi.trans (F.mono i j (h j hj))
    obtain ⟨p,hp⟩ := F.read_bit i s h
    have hz := p.zero_lt (lt_of_not_ge hi) hx
    change p.φ (letter (f (product g b (i::s)))) = 0 at hz
    rw [hp] at hz
    have he : b i = false := by cases hi' : b i <;> simp_all
    simp only [product,he,Bool.false_eq_true,ite_false,one_mul] at hx ⊢
    exact ih hs hx

def directions [Finite G] : Fox.Directions f w where
  g := g
  card := F.card
  positive := F.pos
  mem := F.mem
  detect n _ x hx := by
    obtain ⟨b,rfl⟩ := F.surj x
    exact F.tail n _ F.sorted b hx

end Frame
/-- A polynomial on a covering group constant on fibers gives an actual probe. -/
theorem probe_of_polynomial (π : G →* P) (hπ : Function.Surjective π) (n : ℕ)
    (t : G → K) (deg : Difference.Deg n t)
    (descend : ∀ x y, π x = π y → t x = t y) (ht : t 1 = 0) :
    ∃ p : Probe P n, ∀ x, p.φ (letter (π x)) = t x := by
  let u (y : P) := t (hπ y).choose
  have hu (x) : u (π x) = t x := descend _ _ (hπ (π x)).choose_spec
  have hd : Difference.Deg n (fun x => u (π x)) := by simpa only [hu]
  refine ⟨⟨Difference.eval K u,fun _ hx => Difference.eval_zero K π hπ n u hd _ hx⟩,?_⟩
  intro x
  change Difference.eval K u (letter (π x)) = t x
  rw [letter,map_sub,Difference.eval_delta,← delta_one K,Difference.eval_delta,
    ← map_one π,hu,hu,ht,sub_zero]

end UnitDistance.MixedTower.Groups
