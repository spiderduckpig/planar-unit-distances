module

public import UnitDistance.MixedTower.Groups.CubicMasks

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

namespace Orbit
open Binary

/-!
# Three grades of conjugation tests

The cubic words lie in the third dimension subgroup, so the linear and
quadratic tests ignore them. After cancelling those first two blocks of
letters, the cubic tests recover the remaining seven bits.
-/

variable {H P : Type} [Group H] [Group P]

private theorem peel (f g : H →* P) {n r : ℕ} (t : Fin r → H)
    (ht : ∀ j, t j ∈ dimensionSubgroup K H n)
    (hd : ∀ i, ∃ p : Probe P n, ∀ j, diff f g p (t j) = if i = j then 1 else 0)
    (a b : Fin r → Bool) (x y : H)
    (hx : x ∈ dimensionSubgroup K H (n+1)) (hy : y ∈ dimensionSubgroup K H (n+1))
    (he : f ((prod t a * x)⁻¹ * (prod t b * y)) = g ((prod t a * x)⁻¹ * (prod t b * y))) :
    a = b ∧ f (x⁻¹ * y) = g (x⁻¹ * y) := by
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
    have hh := (hw a x hx).symm.trans ((diff_eq f g p _ _ hm he).trans (hw b y hy))
    cases ha : a i <;> cases hb : b i <;> simp_all only [ite_false,ite_true,
      Bool.false_eq_true,zero_ne_one,one_ne_zero]
  rw [hab,mul_inv_rev,mul_assoc,inv_mul_cancel_left] at he
  exact ⟨hab,he⟩

def cubic (x : Letters → H) (j : Fin 7) := ⁅x 0,⁅x 0,x (col₃ j)⁆⁆

theorem cubic_mem (x : Letters → H) (j : Fin 7) : cubic x j ∈ dimensionSubgroup K H 3 :=
  commutator_mem K H (m := 1) (n := 2) (by simp)
    (commutator_mem K H (m := 1) (n := 1) (by simp) (by simp))

abbrev ParamThree := (Fin 5 → Bool) × (Fin 14 → Bool) × (Fin 7 → Bool)

def wordThree (x : Letters → H) (u : ParamThree) :=
  prod (fun j => x (cols₁ j)) u.1 *
    (prod (fun j => mix x j ^ 2) u.2.1 * (prod (cubic x) u.2.2 * 1))

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
variable (x : Letters → H) (f g : H →* Test.Q A L)
  (hf : ∀ i, (Test.coord hn (f (x i))).toAdd = bits (2^i.val))
  (hg : ∀ i, (Test.coord hn (g (x i))).toAdd = bits (J i))

include h hf hg

theorem top (i : Fin 7) : ∃ p : Probe (Test.Q A L) 3,
    ∀ j, diff f g p (cubic x j) = if i = j then 1 else 0 := by
  obtain ⟨p,hp⟩ := probe3 h hn (mask₃ i) (good₃ i)
  have read (q : H →* Test.Q A L) (v : Letters → ℕ)
      (hv : ∀ i, (Test.coord hn (q (x i))).toAdd = bits (v i)) (j : Fin 7) :
      p.φ (letter (q (cubic x j))) = pair3 (mask₃ i) (thirdWord v j) := by
    obtain ⟨u,hu⟩ := Test.surj A L (q (x 0))
    obtain ⟨w,hw⟩ := Test.surj A L (q (x (col₃ j)))
    have hu' : u.a = vec (v 0) := by
      have e := hv 0
      rw [← hu] at e
      exact e
    have hw' : w.a = vec (v (col₃ j)) := by
      have e := hv (col₃ j)
      rw [← hw] at e
      exact e
    have hb : ⁅u,⁅u,w⁆⁆.b = 0 := by simp [M.comm_b, br11]
    rw [cubic,map_commutatorElement,map_commutatorElement,← hu,← hw,
      ← map_commutatorElement,← map_commutatorElement,hp _ hb,
      M.comm_c _ _ (M.comm_a ..),M.comm_b,hu',hw',← read11,← read12,dot3_read]
    rfl
  exact ⟨p,fun j => by
    rw [diff,read _ coord hf j,read _ J hg j]
    exact certify₃ i j⟩

theorem separateThree (u v : ParamThree)
    (he : f ((wordThree x u)⁻¹ * wordThree x v) = g ((wordThree x u)⁻¹ * wordThree x v)) :
    u = v := by
  have hb (i : Fin 14) : mix x i ^ 2 ∈ dimensionSubgroup K H 2 :=
    square_mem K H (n := 1) (by simp)
  have h3 (w : ParamThree) : prod (cubic x) w.2.2 * 1 ∈ dimensionSubgroup K H 3 :=
    Subgroup.mul_mem _ (prod_mem _ _ (cubic_mem x)) (Subgroup.one_mem _)
  have h2 (w : ParamThree) : prod (fun i => mix x i ^ 2) w.2.1 *
      (prod (cubic x) w.2.2 * 1) ∈ dimensionSubgroup K H 2 :=
    Subgroup.mul_mem _ (prod_mem _ _ hb) (dimensionSubgroup_antitone K H (by decide : 2 ≤ 3) (h3 w))
  obtain ⟨e₁,he⟩ := peel f g _ (by simp) (low hn x f g hf hg)
    u.1 v.1 _ _ (h2 u) (h2 v) he
  obtain ⟨e₂,he⟩ := peel f g _ hb (high h hn x f g hf hg)
    u.2.1 v.2.1 _ _ (h3 u) (h3 v) he
  obtain ⟨e₃,_⟩ := peel f g _ (cubic_mem x) (top h hn x f g hf hg)
    u.2.2 v.2.2 1 1 (Subgroup.one_mem _) (Subgroup.one_mem _) he
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

theorem index26 {G : Type} [Group G] [Finite G] (ι : H →* G)
    (F : Subgroup G) (he : ∀ a, ι a ∈ F → f a = g a) : 67108864 ≤ F.index := by
  let w := fun u => (QuotientGroup.mk (ι (wordThree x u)) : G ⧸ F)
  have inj : Function.Injective w := by
    intro u v huv
    apply separateThree h hn x f g hf hg u v
    apply he
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp huv
  have hc : Nat.card ParamThree = 67108864 := by
    norm_num [ParamThree,Nat.card_prod,Nat.card_fun,Nat.card_fin]
  rw [← hc]
  exact Nat.card_le_card_of_injective w inj

end Orbit

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
variable {H : Type} [Group H] (φ : H →* Test.Q A L) (σ : H →* H) (x : Letters → H)
  (hf : ∀ i, (Test.coord hn (φ (x i))).toAdd = bits (2^i.val))
  (hg : ∀ i, (Test.coord hn (φ (σ (x i)))).toAdd = bits (J i))

include h hf hg

theorem fixed_index26 [Finite H] (F : Subgroup H) (he : ∀ a ∈ F, σ a = a) :
    67108864 ≤ F.index := by
  apply Orbit.index26 h hn x φ (φ.comp σ) hf hg (MonoidHom.id H) F
  intro a ha
  rw [MonoidHom.comp_apply,he a ha]

theorem centralizer_index26 {G : Type} [Group G] [Finite G] (ι : H →* G)
    (hi : Function.Injective ι) (c : G) (hc : ∀ a, ι (σ a) = c * ι a * c⁻¹) :
    67108864 ≤ (Subgroup.centralizer ({c} : Set G)).index := by
  apply Orbit.index26 h hn x φ (φ.comp σ) hf hg ι _
  intro a ha
  apply congrArg φ
  apply hi
  rw [hc,(Subgroup.mem_centralizer_iff.mp ha) c (Set.mem_singleton _),mul_inv_cancel_right]

end UnitDistance.MixedTower.Groups
