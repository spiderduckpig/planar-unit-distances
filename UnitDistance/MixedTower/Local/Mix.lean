module

public import UnitDistance.MixedTower.Local.FactorLabels
public import UnitDistance.MixedTower.Local.Projection

@[expose] public section

/-!
# The joint inertia quotient

These data isolate the group-theoretic part of the construction from the
choice of fields and from changes of the top field.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open Strings Quaternion

def width (Q : Bool) : ℕ := if Q then 2 else 1
theorem width_le (Q : Bool) : width Q ≤ 2 := by cases Q <;> decide

variable {I G A M H X : Type}
  [Group I] [Group G] [CommGroup A] [CommGroup M] [Group H] [CommGroup X]

structure Mix (Q : Bool) (j : I →* G) (a b c : I) (f : G) (V : ℝ → Subgroup I)
    (p : I →* A) (q : A →* M) (u : I →* H) (r : H →* X) where
  F : I →* I
  φ : A →* A
  ψ : M →* M
  σ : MulAut H
  z : H
  U : ℕ → Subgroup A
  act : ∀ x, j (F x) = f * j x * f⁻¹
  left : ∀ x, p (F x) = φ (p x)
  right : ∀ x, u (F x) = σ (u x)
  labels : Labels z r
  order : ∀ x, r (σ (σ x)) = r x
  small : Small U φ (p a) (p b) (p c) (width Q) q ψ
  onto : Function.Surjective p
  factors : ∀ x, p x = 1 → r (u x) = 1
  b_zero : r (u b) = 1
  c_zero : r (u c) = 1
  eighth : ∃ x : I, j x = f^8 ∧ q (p x) = 1 ∧ u x = 1
  first : U 1 ≤ (V 0).map p
  last : U 5 = ⊥
  grades : ∀ n : ℕ, n ≤ 4 → ∀ t : ℝ, (n : ℝ) < t → (V t).map p ≤ U (n+1)
  inertia : (V 0).map u = ⊤
  after_one : ∀ t > (1 : ℝ), Nat.card ((V t).map u) ≤ 2
  after_half : ∀ t > (3/2 : ℝ), (V t).map u = ⊥

namespace Mix

variable {Q : Bool} {j : I →* G} {a b c : I} {f : G} {V : ℝ → Subgroup I}
    {p : I →* A} {q : A →* M} {u : I →* H} {r : H →* X}
    (d : Mix Q j a b c f V p q u r)

local notation "P" => q.comp p
local notation "J" => joint Q (q.comp p) u
include d

theorem action_left (x : I) : (P) (d.F x) = d.ψ ((P) x) := by
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,d.left,d.small.act]

theorem factor : ∀ x, (P) x = 1 → r (u x) = 1 := by
  apply d.small.factor_labels p d.onto u d.labels d.factors d.F d.left
  intro x
  rw [d.right,d.right,d.order]

theorem normal {C : Type} [Group C] {w : G →* C} (t : Octic j w f) :
    ((J).ker.map j).Normal :=
  t.normal_map _ d.F d.act
    (joint_ker_stable _ _ _ _ d.ψ d.σ.toMonoidHom d.action_left d.right)

theorem joint_order (D : Subgroup I) (h1 : (V 0) ≤ D) :
    Nat.card (D.map (J)) = if Q then 1024 else 256 := by
  have hp : D.map (P) = ⊤ := by
    rw [← Subgroup.map_map]
    exact top_unique (d.small.whole.ge.trans
      (Subgroup.map_mono (d.first.trans (Subgroup.map_mono h1))))
  have hu : D.map u = ⊤ := top_unique (d.inertia.ge.trans (Subgroup.map_mono h1))
  rw [joint_card Q _ _ d.labels d.factor D hp hu,d.small.card]
  cases Q <;> decide

theorem index {C : Type} [Group C] {w : G →* C} (t : Octic j w f) :
    ((J).ker.map j).index = if Q then 8192 else 2048 := by
  have h := d.joint_order ⊤ le_top
  rw [Subgroup.map_top] at h
  rw [t.map_index,Subgroup.index_ker,h]
  cases Q <;> decide

theorem presentation {Y : Type} [Group Y] (ρ : G →* Y)
    (hρ : (ρ.comp j).ker = (J).ker)
    (hcard : Nat.card Y = if Q then 8192 else 2048)
    (hgen : Subgroup.closure (Set.range ![ρ (j a),ρ (j b),ρ (j c),ρ f]) = ⊤) :
    ∃ W : Presentation Q Y, W.a = ρ (j a) ∧ W.b = ρ (j b) ∧ W.c = ρ (j c) ∧ W.f = ρ f := by
  have h : Projection Q (ρ.comp j) (ρ f) d.F (P) u r d.z d.ψ d.σ :=
    ⟨hρ,fun x => by rw [MonoidHom.comp_apply,MonoidHom.comp_apply,d.act,
      map_mul,map_mul,map_inv],d.action_left,d.right,d.labels,d.order,
      d.small.four,d.small.fourth,d.small.sq⟩
  obtain ⟨x,hx,hp,hu⟩ := d.eighth
  have he : ρ f ^ 8 = 1 := by
    rw [← map_pow,← hx]
    exact h.kill x hp (fun _ => hu)
  exact h.relations a b c d.small.b2 d.small.c2 d.b_zero d.c_zero d.small.db d.small.dc
    (fun h => d.small.da (by rw [h]; rfl)) he hcard hgen

theorem bound {t : ℝ} {n : ℕ} (hn : n ≤ 4) (ht : (n:ℝ) < t)
    {m k : ℕ} (hm : Nat.card ((d.U (n+1)).map q) ≤ m)
    (hk : (if Q then Nat.card ((V t).map u) else 1) ≤ k) :
    Nat.card ((V t).map (J)) ≤ k * m := by
  let : Finite M := Nat.finite_of_card_ne_zero (d.small.card.trans_ne (by positivity))
  let : Finite H := Nat.finite_of_card_ne_zero (d.labels.shape.card.trans_ne (by decide))
  apply (joint_card_le Q (P) u (V t)).trans
  apply Nat.mul_le_mul hk
  rw [← Subgroup.map_map]
  exact (Subgroup.card_le_of_le (Subgroup.map_mono (d.grades n hn t ht))).trans hm

theorem one {t : ℝ} (ht : 1 < t) :
    Nat.card ((V t).map (J)) ≤ if Q then 64 else 16 := by
  have h := d.bound (n := 1) (by decide) (by simpa using ht : (↑(1:ℕ):ℝ) < t)
    d.small.after_one (k := if Q then 2 else 1)
    (by split; exact d.after_one t ht; exact le_rfl)
  exact h.trans (by cases Q <;> decide)

theorem half (hQ : Q = true) {t : ℝ} (ht : 3/2 < t) :
    Nat.card ((V t).map (J)) ≤ 32 := by
  have h := d.bound (n := 1) (by decide) (by push_cast; linarith : (↑(1:ℕ):ℝ) < t)
    d.small.after_one (k := 1) (by rw [d.after_half t ht,Subgroup.card_bot]; simp)
  exact h.trans (by rw [hQ]; decide)

theorem two {t : ℝ} (ht : 2 < t) :
    Nat.card ((V t).map (J)) ≤ 8 := by
  exact d.bound (n := 2) (by decide) (by simpa using ht) d.small.after_two
    (k := 1) (by rw [d.after_half t (by linarith),Subgroup.card_bot]; simp)

theorem three {t : ℝ} (ht : 3 < t) :
    Nat.card ((V t).map (J)) ≤ 2 := by
  exact d.bound (n := 3) (by decide) (by simpa using ht) d.small.after_three
    (k := 1) (by rw [d.after_half t (by linarith),Subgroup.card_bot]; simp)

theorem four {t : ℝ} (ht : 4 < t) :
    Nat.card ((V t).map (J)) ≤ 1 := by
  apply d.bound (n := 4) (m := 1) (k := 1) (by decide) (by simpa using ht)
  · rw [d.last,Subgroup.map_bot,Subgroup.card_bot]
  · rw [d.after_half t (by linarith),Subgroup.card_bot]; simp

end Mix

end UnitDistance.MixedTower.Local

