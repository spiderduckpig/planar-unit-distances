module

public import UnitDistance.MixedTower.Local.QuaternionPower

@[expose] public section

/-!
# The order and ramification bounds of a joint image

The intersection over the abelian quotient is exact because the central
involution of quaternion inertia is a commutator. This also works on any
subgroup mapping onto quaternion inertia.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open Quaternion
open scoped commutatorElement

variable {I M H X : Type} [Group I] [CommGroup M] [Group H] [Group X]

def joint (Q : Bool) (p : I →* M) (u : I →* H) : I →* M × H :=
  p.prod (if Q then u else 1)

theorem joint_ker (Q : Bool) (p : I →* M) (u : I →* H) (x : I) :
    x ∈ (joint Q p u).ker ↔ p x = 1 ∧ (Q = true → u x = 1) := by
  cases Q <;> simp [MonoidHom.mem_ker,joint,Prod.ext_iff]

theorem joint_card_true (p : I →* M) (u : I →* H) (J : Subgroup I) :
    Nat.card (J.map (joint true p u)) =
      Nat.card ((p.ker ⊓ J).map u) * Nat.card (J.map p) := by
  have he : (joint true p u).ker = u.ker ⊓ p.ker := by
    ext x
    rw [joint_ker, Subgroup.mem_inf, MonoidHom.mem_ker,MonoidHom.mem_ker]
    simp [and_comm]
  rw [← Subgroup.relIndex_ker, he, ← Subgroup.relIndex_inf_mul_relIndex,
    Subgroup.relIndex_ker,Subgroup.relIndex_ker]

theorem joint_card_false (p : I →* M) (u : I →* H) (J : Subgroup I) :
    Nat.card (J.map (joint false p u)) = Nat.card (J.map p) := by
  have he : (joint false p u).ker = p.ker := by
    ext x
    rw [joint_ker, MonoidHom.mem_ker]
    simp
  rw [← Subgroup.relIndex_ker, he, Subgroup.relIndex_ker]

theorem joint_card_le [Finite H] (Q : Bool) (p : I →* M) (u : I →* H) (J : Subgroup I) :
    Nat.card (J.map (joint Q p u)) ≤
      (if Q then Nat.card (J.map u) else 1) * Nat.card (J.map p) := by
  cases Q
  · rw [joint_card_false]; simp
  · rw [joint_card_true]
    exact Nat.mul_le_mul_right _ (Subgroup.card_le_of_le (Subgroup.map_mono inf_le_right))

theorem joint_card (Q : Bool) (p : I →* M) (u : I →* H) {z : H} {r : H →* X}
    (l : Labels z r) (h : ∀ x, p x = 1 → r (u x) = 1)
    (J : Subgroup I) (hp : J.map p = ⊤) (hu : J.map u = ⊤) :
    Nat.card (J.map (joint Q p u)) = (if Q then 2 else 1) * Nat.card M := by
  cases Q
  · rw [joint_card_false,hp,Subgroup.card_top]
    exact (one_mul _).symm
  rw [joint_card_true,hp,Subgroup.card_top]
  have he : Nat.card ((p.ker ⊓ J).map u) = 2 := by
    obtain ⟨x,y,hxy⟩ := l.commutator
    have hz : z ∈ (p.ker ⊓ J).map u := by
      obtain ⟨g,hg,rfl⟩ := (show x ∈ J.map u by rw [hu]; exact Subgroup.mem_top _)
      obtain ⟨k,hk,rfl⟩ := (show y ∈ J.map u by rw [hu]; exact Subgroup.mem_top _)
      refine ⟨⁅g,k⁆,⟨?_,?_⟩,?_⟩
      · change p ⁅g,k⁆ = 1
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
      · rw [commutatorElement_def]
        exact J.mul_mem (J.mul_mem (J.mul_mem hg hk) (J.inv_mem hg)) (J.inv_mem hk)
      · rw [map_commutatorElement,hxy]
    rw [Nat.card_eq_two_iff' 1]
    refine ⟨⟨z,hz⟩,fun e => l.shape.ne (congrArg Subtype.val e),?_⟩
    rintro ⟨_,x,⟨hx,_⟩,rfl⟩ hn
    exact Subtype.ext ((l.ker.mp (h x hx)).resolve_left (fun e => hn (Subtype.ext e)))
  rw [he]
  rfl

/-- Restricting to a subgroup and then projecting to the joint image
only depends on the kernel. -/
theorem map_card_of_ker {Y Z : Type} [Group Y] [Group Z]
    (j : I →* Y) (k : I →* Z) (h : j.ker = k.ker) (J : Subgroup I) :
    Nat.card (J.map j) = Nat.card (J.map k) := by
  rw [← Subgroup.relIndex_ker, h, Subgroup.relIndex_ker]

theorem joint_ker_stable (Q : Bool) (p : I →* M) (u : I →* H) (F : I →* I)
    (ψ : M →* M) (σ : H →* H) (hp : ∀ x, p (F x) = ψ (p x))
    (hu : ∀ x, u (F x) = σ (u x)) :
    (joint Q p u).ker ≤ (joint Q p u).ker.comap F := by
  intro x hx
  rw [joint_ker] at hx
  rw [Subgroup.mem_comap,joint_ker,hp,hu,hx.1,map_one]
  exact ⟨rfl,fun h => by rw [hx.2 h,map_one]⟩

end UnitDistance.MixedTower.Local

