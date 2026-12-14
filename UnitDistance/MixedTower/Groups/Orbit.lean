module

public import UnitDistance.MixedTower.Groups.Probes

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

namespace Orbit
variable {H P : Type} [Group H] [Group P] {n r : ℕ}

def diff (f g : H →* P) (p : Probe P n) (x : H) :=
  p.φ (letter (f x)) + p.φ (letter (g x))

theorem probe_add (p : Probe P n) (x y : P) (hx : x ∈ dimensionSubgroup K P n) :
    p.φ (letter (x*y)) = p.φ (letter x) + p.φ (letter y) := by
  have hm : p.φ (letter x * letter y) = 0 :=
    p.kill (mul_mem_add K P hx (letter_one y))
  have he : letter (x*y) = letter x + letter y + letter x * letter y := by
    rw [letter,letter,letter,← delta_mul]
    noncomm_ring
  rw [he,map_add,map_add,hm,add_zero]

variable (f g : H →* P)

theorem diff_add (p : Probe P n) (x y : H) (hx : x ∈ dimensionSubgroup K H n) :
    diff f g p (x*y) = diff f g p x + diff f g p y := by
  unfold diff
  rw [map_mul,map_mul,probe_add p _ _ (map_dimensionSubgroup_le K H f n ⟨_,hx,rfl⟩),
    probe_add p _ _ (map_dimensionSubgroup_le K H g n ⟨_,hx,rfl⟩)]
  abel

theorem diff_eq (p : Probe P n) (x y : H) (hx : x ∈ dimensionSubgroup K H n)
    (he : f (x⁻¹*y) = g (x⁻¹*y)) : diff f g p x = diff f g p y := by
  have hz : diff f g p (x⁻¹*y) = 0 := by rw [diff,he,twin]
  have ht := diff_add f g p x (x⁻¹*y) hx
  rw [mul_inv_cancel_left,hz,add_zero] at ht
  exact ht.symm

def prod (t : Fin r → H) (b : Fin r → Bool) := Frame.product t b (List.finRange r)

theorem prod_mem (t : Fin r → H) (b : Fin r → Bool)
    (ht : ∀ i, t i ∈ dimensionSubgroup K H n) :
    prod t b ∈ dimensionSubgroup K H n := Frame.prod_mem _ _ _ fun i _ => ht i

theorem diff_prod (t : Fin r → H) (b : Fin r → Bool) (p : Probe P n) (i : Fin r)
    (ht : ∀ j, t j ∈ dimensionSubgroup K H n)
    (hd : ∀ j, diff f g p (t j) = if i = j then 1 else 0) :
    diff f g p (prod t b) = if b i then 1 else 0 := by
  suffices key : ∀ s : List (Fin r), s.Nodup → diff f g p (Frame.product t b s) =
      if i ∈ s ∧ b i then 1 else 0 by
    simpa only [prod,List.mem_finRange,true_and] using key _ (List.nodup_finRange _)
  intro s hs
  induction s with
  | nil => simp [Frame.product,diff,letter]
  | cons j s ih =>
    obtain ⟨hj,hs'⟩ := List.nodup_cons.mp hs
    rw [Frame.product]
    by_cases he : i = j
    · subst j
      cases hb : b i <;> simp [diff_add f g p _ _ (ht i),hd,ih hs',hj,hb]
    · cases hb : b j <;> simp [diff_add f g p _ _ (ht j),hd,ih hs',hb,he]

abbrev Param := (Fin 5 → Bool) × (Fin 14 → Bool)

def word (a : Fin 5 → H) (b : Fin 14 → H) (u : Param) := prod a u.1 * prod b u.2

theorem separate (a : Fin 5 → H) (b : Fin 14 → H)
    (ha : ∀ i, ∃ p : Probe P 1, ∀ j, diff f g p (a j) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ p : Probe P 2, ∀ j, diff f g p (b j) = if i = j then 1 else 0)
    (hm : ∀ j, b j ∈ dimensionSubgroup K H 2)
    (u v : Param) (he : f ((word a b u)⁻¹ * word a b v) = g ((word a b u)⁻¹ * word a b v)) :
    u = v := by
  have readBool {x y : Bool} (h : (if x then (1 : K) else 0) = if y then 1 else 0) :
      x = y := by cases x <;> cases y <;> simp_all only [ite_false,ite_true,
        Bool.false_eq_true,zero_ne_one,one_ne_zero]
  have h₁ : u.1 = v.1 := by
    funext i
    obtain ⟨p,hp⟩ := ha i
    have hw (w : Param) : diff f g p (word a b w) = if w.1 i then 1 else 0 := by
      have hz (q : H →* P) : p.φ (letter (q (prod b w.2))) = 0 :=
        p.zero_lt (show 1 < 2 by decide)
          (map_dimensionSubgroup_le K H q _ ⟨_,prod_mem b w.2 hm,rfl⟩)
      rw [word,diff_add _ _ _ _ _ (by simp),diff_prod _ _ _ _ _ _ (by simp) hp]
      simp only [diff,hz,add_zero]
    exact readBool ((hw u).symm.trans ((diff_eq f g p _ _ (by simp) he).trans (hw v)))
  rw [word,word,h₁,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at he
  refine Prod.ext h₁ ?_
  funext i
  obtain ⟨p,hp⟩ := hb i
  have eq := diff_eq f g p _ _ (prod_mem b u.2 hm) he
  rw [diff_prod _ _ _ _ _ _ hm hp,diff_prod _ _ _ _ _ _ hm hp] at eq
  exact readBool eq

variable {G : Type} [Group G] [Finite G]

theorem index_of_separation (a : Fin 5 → H) (b : Fin 14 → H)
    (ha : ∀ i, ∃ p : Probe P 1, ∀ j, diff f g p (a j) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ p : Probe P 2, ∀ j, diff f g p (b j) = if i = j then 1 else 0)
    (hm : ∀ j, b j ∈ dimensionSubgroup K H 2)
    (ι : H →* G) (F : Subgroup G) (he : ∀ x, ι x ∈ F → f x = g x) :
    524288 ≤ F.index := by
  let w := fun u => (QuotientGroup.mk (ι (word a b u)) : G ⧸ F)
  have inj : Function.Injective w := by
    intro u v h
    apply separate f g a b ha hb hm u v
    apply he
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp h
  have hc : Nat.card Param = 524288 := by
    norm_num [Param,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  rw [← hc]
  exact Nat.card_le_card_of_injective w inj

end Orbit
end UnitDistance.MixedTower.Groups
