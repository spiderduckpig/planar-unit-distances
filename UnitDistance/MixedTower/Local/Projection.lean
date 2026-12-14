module

public import UnitDistance.MixedTower.Local.Joint
public import UnitDistance.MixedTower.Local.Small
public import UnitDistance.MixedTower.Local.Presentation

@[expose] public section

/-!
# Verifying the presentation after passing to the joint quotient
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open scoped commutatorElement
open Strings Quaternion

variable {G I M H X : Type} [Group G] [Group I] [CommGroup M] [Group H] [CommGroup X]

/-- Two compatible projections of the inertia quotient, tested on the
original inertia group I. -/
structure Projection (Q : Bool) (e : I →* G) (f : G)
    (F : I →* I) (p : I →* M) (u : I →* H) (r : H →* X) (z : H)
    (ψ : M →* M) (σ : MulAut H) : Prop where
  ker : e.ker = (joint Q p u).ker
  act : ∀ x, e (F x) = f * e x * f⁻¹
  left : ∀ x, p (F x) = ψ (p x)
  right : ∀ x, u (F x) = σ (u x)
  labels : Labels z r
  order : ∀ x, r (σ (σ x)) = r x
  exp : ∀ x, (x:M)^4 = 1
  fourth : ∀ x, (delta ψ)^[4] x = 1
  sq : ∀ x, delta ψ (delta ψ x)^2 = 1

namespace Projection

variable {Q : Bool} {e : I →* G} {f : G} {F : I →* I}
  {p : I →* M} {u : I →* H} {r : H →* X} {z : H} {ψ : M →* M} {σ : MulAut H}
  (d : Projection Q e f F p u r z ψ σ)

def diff (F : I →* I) (x : I) := F x * x⁻¹
local notation "D" => diff F

include d

theorem kill (x : I) (h : p x = 1) (h' : Q = true → u x = 1) : e x = 1 := by
  rw [← MonoidHom.mem_ker,d.ker,joint_ker]
  exact ⟨h,h'⟩

theorem bracket (x : I) : ⁅f,e x⁆ = e (D x) := by
  rw [commutatorElement_def,diff,map_mul,map_inv,d.act]

theorem left_diff (x : I) : p (D x) = delta ψ (p x) := by
  rw [diff,map_mul,map_inv,d.left,delta_apply,div_eq_mul_inv]

theorem fixed (x : I) (h : r (u x) = 1) : u (D x) = 1 := by
  rw [diff,map_mul,map_inv,d.right]
  rcases d.labels.ker.mp h with h|h
  · rw [h,map_one,mul_inv_cancel]
  · rw [h,d.labels.shape.fixed,mul_inv_cancel]

theorem twice (x : I) : r (u (D (D x))) = 1 := by
  simp only [diff,map_mul,map_inv,d.right,d.order]
  rw [mul_inv_rev,inv_inv,← pow_two,d.labels.elementary]

theorem fourth_power (x : I) : (e x)^4 = 1 := by
  rw [← map_pow]
  exact d.kill _ (by rw [map_pow,d.exp]) (fun _ => by rw [map_pow,d.labels.shape.fourth])

theorem square (x : I) (h : (p x)^2 = 1) (h' : r (u x) = 1) : (e x)^2 = 1 := by
  rw [← map_pow]
  exact d.kill _ (by rw [map_pow,h])
    (fun _ => by rw [map_pow]; exact d.labels.shape.sq_eq_one_iff.mpr (d.labels.ker.mp h'))

theorem central (x : I) (h : r (u x) = 1) (y : I) : Commute (e x) (e y) := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  rw [← map_commutatorElement]
  apply d.kill
  · rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  intro _
  rw [map_commutatorElement]
  apply commutatorElement_eq_one_iff_mul_comm.mpr
  rcases d.labels.ker.mp h with h|h
  · rw [h,one_mul,mul_one]
  · rw [h]
    exact (d.labels.shape.central _).symm.eq

theorem relations (a b c : I)
    (hb : (p b)^2 = 1) (hc : (p c)^2 = 1)
    (hbr : r (u b) = 1) (hcr : r (u c) = 1)
    (hdb : delta ψ (delta ψ (p b)) = 1) (hdc : delta ψ (p c) = 1)
    (ha : Q = false → (delta ψ (p a))^2 = 1)
    (h8 : f^8 = 1)
    (hcard : Nat.card G = if Q then 8192 else 2048)
    (hgen : Subgroup.closure (Set.range ![e a,e b,e c,f]) = ⊤) :
    ∃ P : Presentation Q G, P.a = e a ∧ P.b = e b ∧ P.c = e c ∧ P.f = f := by
  let w := ⁅a,D a⁆
  have hpw : p w = 1 := by
    rw [show w = ⁅a,D a⁆ from rfl,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hrw : r (u w) = 1 := by
    rw [show w = ⁅a,D a⁆ from rfl,map_commutatorElement,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  have hw : ⁅e a,⁅f,e a⁆⁆ = e w := by rw [d.bracket,← map_commutatorElement]
  have hd3 : r (u (D (D (D a)))) = 1 := d.twice _
  have hdb' : r (u (D b)) = 1 := by rw [d.fixed b hbr,map_one]
  refine ⟨⟨e a,e b,e c,f,hcard,hgen,h8,d.fourth_power a,d.square b hb hbr,d.square c hc hcr,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩
  · rw [d.bracket]
    exact d.fourth_power _
  · rw [d.bracket,d.bracket]
    exact d.square _ (by rw [d.left_diff,d.left_diff,d.sq]) (d.twice _)
  · rw [d.bracket,d.bracket,d.bracket]
    exact d.square _ (by rw [d.left_diff,d.left_diff,d.sq]) hd3
  · rw [d.bracket]
    apply d.square _ _ hdb'
    rw [d.left_diff,← map_pow,hb,map_one]
  · rw [hw]
    exact d.square _ (by rw [hpw,one_pow]) hrw
  · rw [d.bracket,d.bracket,d.bracket,d.bracket]
    apply d.kill
    · rw [d.left_diff,d.left_diff,d.left_diff,d.left_diff]
      exact d.fourth _
    · exact fun _ => d.fixed _ hd3
  · rw [d.bracket,d.bracket]
    exact d.kill _ (by rw [d.left_diff,d.left_diff,hdb]) (fun _ => d.fixed _ hdb')
  · rw [d.bracket]
    exact d.kill _ (by rw [d.left_diff,hdc]) (fun _ => d.fixed _ hcr)
  · rw [hw,d.bracket]
    exact d.kill _ (by rw [d.left_diff,hpw,map_one]) (fun _ => d.fixed _ hrw)
  · intro h
    rw [d.bracket,← map_pow]
    exact d.kill _ (by rw [map_pow,d.left_diff,ha h]) (by simp [h])
  · intro h
    rw [hw]
    exact d.kill _ hpw (by simp [h])
  · rw [hw]
    simp only [d.bracket,Set.mem_insert_iff,Set.mem_singleton_iff]
    intro x hx y hy
    have he : ∃ v : I, e v = y := by
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_,rfl⟩
    obtain ⟨v,rfl⟩ := he
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · exact d.central b hbr v
    · exact d.central c hcr v
    · exact d.central _ hdb' v
    · exact d.central _ (d.twice a) v
    · exact d.central _ hd3 v
    · exact d.central w hrw v

end Projection

end UnitDistance.MixedTower.Local

