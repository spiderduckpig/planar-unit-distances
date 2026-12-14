module

public import UnitDistance.MixedTower.Groups.SignatureThree
public import UnitDistance.MixedTower.Groups.Frobenius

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
# Conjugation and square tests survive any subgroup in degree four

Only the first three graded readings are used for conjugation. We prove
separation modulo the fourth dimension subgroup instead of requiring
equality in the full detector.
-/

open Groups.Orbit Groups.Binary Octic.Short
variable {H P : Type} [Group H] [Group P]

def close4 (f g : H →* P) (x : H) : Prop := f x * (g x)⁻¹ ∈ dimensionSubgroup K P 4

private theorem diff_eq4 (f g : H →* P) {n : ℕ} (p : Probe P n) (hn : n < 4)
    (x y : H) (hx : x ∈ dimensionSubgroup K H n) (he : close4 f g (x⁻¹*y)) :
    diff f g p x = diff f g p y := by
  let z := x⁻¹*y
  have h : f z * (g z)⁻¹ ∈ dimensionSubgroup K P 4 := he
  have hz := probe_add p _ (g z) (dimensionSubgroup_antitone K P hn.le h)
  have hz0 : p.φ (letter (f z * (g z)⁻¹)) = 0 := p.zero_lt hn h
  rw [inv_mul_cancel_right, hz0,zero_add] at hz
  have hd : diff f g p z = 0 := by rw [diff,hz,twin]
  have ht := diff_add f g p x z hx
  rw [hd,add_zero,show x*z=y from mul_inv_cancel_left x y] at ht
  exact ht.symm

private theorem peel4 (f g : H →* P) {n r : ℕ} (hn : n < 4) (t : Fin r → H)
    (ht : ∀ j, t j ∈ dimensionSubgroup K H n)
    (hd : ∀ i, ∃ p : Probe P n, ∀ j, diff f g p (t j) = if i = j then 1 else 0)
    (a b : Fin r → Bool) (x y : H)
    (hx : x ∈ dimensionSubgroup K H (n+1)) (hy : y ∈ dimensionSubgroup K H (n+1))
    (he : close4 f g ((prod t a * x)⁻¹ * (prod t b * y))) :
    a = b ∧ close4 f g (x⁻¹ * y) := by
  have hab : a = b := by
    funext i
    obtain ⟨p,hp⟩ := hd i
    have hw (c : Fin r → Bool) (z : H) (hz : z ∈ dimensionSubgroup K H (n+1)) :
        diff f g p (prod t c * z) = if c i then 1 else 0 := by
      have ha (q : H →* P) : p.φ (letter (q z)) = 0 :=
        p.zero_lt (Nat.lt_succ_self n) (map_dimensionSubgroup_le K H q _ ⟨_,hz,rfl⟩)
      rw [diff_add _ _ _ _ _ (prod_mem _ _ ht),diff_prod _ _ _ _ _ _ ht hp]
      simp only [diff,ha,add_zero]
    have hm : prod t a * x ∈ dimensionSubgroup K H n :=
      Subgroup.mul_mem _ (prod_mem _ _ ht) (dimensionSubgroup_antitone K H (Nat.le_succ n) hx)
    have hh := (hw a x hx).symm.trans ((diff_eq4 f g p hn _ _ hm he).trans (hw b y hy))
    cases ha : a i <;> cases hb : b i <;> simp_all only [ite_false,ite_true,
      Bool.false_eq_true,zero_ne_one,one_ne_zero]
  rw [hab,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at he
  exact ⟨hab,he⟩

variable {A : Dyadics} {L : Groups.Lifts} (h : Realizes L) (hn : Native A L)
variable (x : Letters → H) (f g : H →* Test.Q A L)
  (hf : ∀ i, (Test.coord hn (f (x i))).toAdd = bits (2^i.val))
  (hg : ∀ i, (Test.coord hn (g (x i))).toAdd = bits (J i))

include h hf hg

theorem separate4 (u v : ParamThree)
    (he : close4 f g ((wordThree x u)⁻¹ * wordThree x v)) :
    u = v := by
  have hb (i : Fin 14) : mix x i ^ 2 ∈ dimensionSubgroup K H 2 :=
    square_mem K H (n := 1) (by simp)
  have h3 (w : ParamThree) : prod (cubic x) w.2.2 * 1 ∈ dimensionSubgroup K H 3 :=
    Subgroup.mul_mem _ (prod_mem _ _ (cubic_mem x)) (Subgroup.one_mem _)
  have h2 (w : ParamThree) : prod (fun i => mix x i ^ 2) w.2.1 *
      (prod (cubic x) w.2.2 * 1) ∈ dimensionSubgroup K H 2 :=
    Subgroup.mul_mem _ (prod_mem _ _ hb) (dimensionSubgroup_antitone K H (by decide : 2 ≤ 3) (h3 w))
  obtain ⟨e₁,he⟩ := peel4 f g (by decide : 1 < 4) _ (by simp) (low hn x f g hf hg)
    u.1 v.1 _ _ (h2 u) (h2 v) he
  obtain ⟨e₂,he⟩ := peel4 f g (by decide : 2 < 4) _ hb (high h hn x f g hf hg)
    u.2.1 v.2.1 _ _ (h3 u) (h3 v) he
  obtain ⟨e₃,_⟩ := peel4 f g (by decide : 3 < 4) _ (cubic_mem x) (top h hn x f g hf hg)
    u.2.2 v.2.2 1 1 (Subgroup.one_mem _) (Subgroup.one_mem _) he
  exact Prod.ext e₁ (Prod.ext e₂ e₃)


omit hf hg in
theorem square_fourth {n : ℕ} (hs : squareTest n) (u : Test.Q A L)
    (hu : (Test.coord hn u).toAdd = bits n) : u^2 ∉ dimensionSubgroup K (Test.Q A L) 4 := by
  obtain ⟨u,rfl⟩ := Test.surj A L u
  obtain ⟨z,hz,h1⟩ := Binary.survives hs
  obtain ⟨p,hp⟩ := probe2 h hn z hz
  change u.a = _ at hu
  intro he
  have hh := hp (u^2)
  have hz0 : p.φ (letter ((Test.π A L u)^2)) = 0 := p.zero_lt (by decide : 2 < 4) he
  rw [map_pow,hz0,M.square,hu,h1] at hh
  exact zero_ne_one hh

omit h hf hg in
theorem label_fourth (u : Test.Q A L) (hu : u ∈ dimensionSubgroup K (Test.Q A L) 4) :
    Test.coord hn u = 1 := by
  obtain ⟨u,rfl⟩ := Test.surj A L u
  apply Multiplicative.toAdd.injective
  change u.a = 0
  funext i
  obtain ⟨p,hp⟩ := probe1 hn (LinearMap.proj i)
  have hh := hp u
  have hz0 : p.φ (letter (Test.π A L u)) = 0 := p.zero_lt (by decide : 1 < 4) hu
  rw [hz0] at hh
  exact hh.symm

end UnitDistance.MixedTower.Selective
