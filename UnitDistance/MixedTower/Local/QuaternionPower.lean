module

public import UnitDistance.MixedTower.Local.QuaternionGroup
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# Lifts of Frobenius through a quaternion group
-/

noncomputable section
namespace UnitDistance.MixedTower.Local.Quaternion

variable {A I G : Type} [Group A] [Group I] [Group G]

/-- An octic action on a group of order four squares to the identity. -/
theorem action_four (h : Nat.card A = 4) (φ : A →* A) (hc : ∀ x, φ^[8] x = x)
    (x : A) : φ (φ x) = x := by
  classical
  let : Finite A := Nat.finite_of_card_ne_zero (h.trans_ne (by decide))
  let : Fintype A := Fintype.ofFinite A
  let X := {x : A // x ≠ 1}
  have hX : Nat.card X = 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun x : A => x = 1)]
    rw [← Nat.card_eq_fintype_card, h]
    simp
  have hn (x : A) (hx : x ≠ 1) (n : ℕ) (hn : n ≤ 8) : φ^[n] x ≠ 1 := by
    intro he
    apply hx
    rw [← hc x, ← Nat.sub_add_cancel hn, Function.iterate_add_apply, he,
      Function.iterate_fixed (map_one _)]
  let σ : Equiv.Perm X := {
    toFun := fun x => ⟨φ x, hn _ x.property 1 (by decide)⟩
    invFun := fun x => ⟨φ^[7] x, hn _ x.property 7 (by decide)⟩
    left_inv := fun x => Subtype.ext (hc x.val)
    right_inv := fun x => Subtype.ext (hc x.val) }
  have hs : σ^6 = 1 := by
    have t := pow_card_eq_one' (x := σ)
    rw [Nat.card_perm, hX] at t
    exact t
  by_cases hx : x = 1
  · simp [hx]
  have h6 : φ^[6] x = x :=
    congrArg Subtype.val (DFunLike.congr_fun hs (⟨x,hx⟩ : X))
  have h8 := hc x
  change φ (φ (φ^[6] x)) = x at h8
  rwa [h6] at h8

/-- A quotient by the central involution, without choosing coordinates on
the elementary abelian quotient. -/
structure Labels {I A : Type} [Group I] [Group A] (z : I) (p : I →* A) : Prop where
  shape : Shape z
  card : Nat.card A = 4
  surj : Function.Surjective p
  kill : p z = 1

namespace Labels
variable {z : I} {p : I →* A} (l : Labels z p)
include l

theorem ker {u : I} : p u = 1 ↔ u = 1 ∨ u = z := by
  have h := p.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective _ l.surj, Subgroup.card_top,
    l.card, l.shape.card] at h
  have hk := (Nat.card_eq_two_iff' (1 : p.ker)).mp (by omega)
  constructor
  · intro hu
    by_cases he : u = 1
    · exact Or.inl he
    right
    have e : (⟨u,hu⟩ : p.ker) = ⟨z,l.kill⟩ :=
      hk.unique (fun h => he (congrArg Subtype.val h))
        (fun h => l.shape.ne (congrArg Subtype.val h))
    exact congrArg Subtype.val e
  · rintro (rfl|rfl)
    · exact map_one _
    · exact l.kill

theorem elementary (x : A) : x^2 = 1 := by
  obtain ⟨u,rfl⟩ := l.surj x
  rw [← map_pow, l.ker, ← l.shape.sq_eq_one_iff, ← pow_mul]
  exact l.shape.fourth _

end Labels

theorem twist_square (j : I →* G) (τ : G) (F : I →* I)
    (h : ∀ x, τ * j x = j (F x) * τ) (x : I) :
    (j x * τ)^2 = j (x * F x) * τ^2 := by
  rw [pow_two, pow_two, ← mul_assoc, mul_assoc (j x) τ, h, map_mul]
  simp only [mul_assoc]

theorem twist_power (j : I →* G) (τ : G) (F : I →* I)
    (h : ∀ x, τ * j x = j (F x) * τ) (n : ℕ) (x : I) :
    τ^n * j x = j (F^[n] x) * τ^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, h, mul_assoc,
      Function.iterate_succ_apply']

theorem twist_eight (j : I →* G) (τ : G) (F : MulAut I)
    (h : ∀ x, τ * j x = j (F x) * τ) (ht : τ^8 = 1)
    {z : I} {p : I →* A} (l : Labels z p)
    (h2 : ∀ u, p (F (F u)) = p u) (x : I) : (j x * τ)^8 = 1 := by
  let y := x * F x
  let v := y * F (F y)
  have hv : v = 1 ∨ v = z := by
    rw [← l.ker, show v = y * F (F y) from rfl, map_mul, h2, ← pow_two]
    exact l.elementary _
  have h4 : (j x * τ)^4 = j v * τ^4 := by
    rw [show 4 = 2*2 from rfl, pow_mul, twist_square j τ F.toMonoidHom h,
      pow_mul τ]
    exact twist_square j (τ^2) (F.toMonoidHom.comp F.toMonoidHom)
      (twist_power j τ F.toMonoidHom h 2) _
  rw [show 8 = 4*2 from rfl, pow_mul, h4]
  have he : F v = v := hv.elim (fun he => by rw [he,map_one])
    fun he => by rw [he,l.shape.fixed]
  have hc : Commute τ (j v) := (h v).trans (by rw [he])
  rw [((hc.pow_left 4).symm).mul_pow, ← map_pow, l.shape.sq_eq_one_iff.mpr hv,
    map_one, one_mul, ← pow_mul]
  exact ht

open scoped commutatorElement
namespace Labels
variable {z : I} {p : I →* A} (l : Labels z p)
include l

theorem commutator : ∃ g h : I, ⁅g,h⁆ = z := by
  have he : ∃ x : A, x ≠ 1 := by
    by_contra! hn
    have : Subsingleton A := ⟨fun a b => (hn a).trans (hn b).symm⟩
    have hc := Nat.card_unique (α := A)
    rw [l.card] at hc
    contradiction
  obtain ⟨x,hx⟩ := he
  have hy : ∃ y : A, y ≠ 1 ∧ y ≠ x := by
    by_contra! hn
    have hc := (Nat.card_eq_two_iff' (1 : A)).mpr ⟨x,hx,hn⟩
    rw [l.card] at hc
    contradiction
  obtain ⟨y,hy,hne⟩ := hy
  obtain ⟨g,rfl⟩ := l.surj x
  obtain ⟨h,rfl⟩ := l.surj y
  refine ⟨g,h,l.shape.bracket_of_independent p l.kill hx hy ?_⟩
  intro hh
  exact hne (mul_left_cancel (hh.trans (by rw [← pow_two,l.elementary])))

theorem square_action (F : MulAut I) (hf : ∀ x, F^[8] x = x) (x : I) :
    p (F (F x)) = p x := by
  have hk : p.ker ≤ (p.comp F.toMonoidHom).ker := by
    intro x hx
    change p (F x) = 1
    rcases l.ker.mp hx with h|h
    · rw [h,map_one,map_one]
    · rw [h,l.shape.fixed,l.kill]
  let f := (QuotientGroup.lift p.ker (p.comp F.toMonoidHom) hk).comp
    (QuotientGroup.quotientKerEquivOfSurjective p l.surj).symm.toMonoidHom
  have he (x : I) : f (p x) = p (F x) := by
    let e := QuotientGroup.quotientKerEquivOfSurjective p l.surj
    have hv : e.symm (p x) = QuotientGroup.mk' p.ker x :=
      e.symm_apply_apply (QuotientGroup.mk' p.ker x)
    unfold f
    rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hv]
    rfl
  have hc (a : A) : f^[8] a = a := by
    obtain ⟨y,rfl⟩ := l.surj a
    have hh (n : ℕ) : f^[n] (p y) = p (F^[n] y) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, he]
    rw [hh, hf]
  rw [← he, ← he]
  exact action_four l.card f hc _
end Labels

end UnitDistance.MixedTower.Local.Quaternion

