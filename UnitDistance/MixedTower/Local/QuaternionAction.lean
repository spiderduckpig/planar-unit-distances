module

public import Mathlib.FieldTheory.Galois.Basic
public import UnitDistance.MixedTower.Local.QuaternionValuation

@[expose] public section

/-!
# Normality and squares in the quaternion system

For any element of a normal closure, the two translation coordinates have
residues in the four-element field. Hence the stabilizer of a pair fixes
every other pair. The square of each lift of a nonzero translation fixes
the first coordinate and moves the second.
-/

namespace UnitDistance.MixedTower.Local.Quaternion

variable {K F Γ : Type*} [Field K] [Field F] [Algebra K F] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation F Γ} {π x y x' y' : F}

/-- The minimal residue-field input needed in a normal closure. -/
def FixFour (v : Valuation F Γ) (σ : Gal(F/K)) : Prop :=
  ∀ z : F, v z ≤ 1 → v (z^4 - z) < 1 → v (σ z - z) < 1

theorem Roots.act (p : Roots π x y) (σ : Gal(F/K)) (hπ : σ π = π) :
    Roots π (σ x) (σ y) := by
  constructor
  · simpa [hπ] using congrArg σ p.first
  · simpa using congrArg σ p.second

variable (b : Base v π) (p : Roots π x y) (q : Roots π x' y')
  (σ : Gal(F/K)) (hπ : σ π = π) (hs : FixFour v σ)

include b p q in
theorem Roots.x_eq_of_close (h : v (x'-x) < 1) : x' = x := by
  by_contra hn
  exact h.ne (p.delta_unit b q hn)

include b p q in
theorem Roots.y_eq_of_close (hx : x' = x) (h : v (y'-y) < 1) : y' = y := by
  by_contra hn
  exact h.ne (p.y_diff_unit b q hx hn)

include b p q σ hπ hs in
theorem Roots.fix_of_fix (hx : σ x = x) (hy : σ y = y) :
    σ x' = x' ∧ σ y' = y' := by
  have hd := hs (x'-x) (p.delta_le b q) (p.delta_four b q)
  rw [map_sub σ, hx, sub_sub_sub_cancel_right] at hd
  have hx' := q.x_eq_of_close b (q.act σ hπ) hd
  have he := hs (corr x y x' y') (p.corr_le b q) (p.corr_four b q)
  simp only [corr, map_sub, map_mul, map_pow, hx, hy, hx', sub_sub_sub_cancel_right] at he
  exact ⟨hx', q.y_eq_of_close b (q.act σ hπ) hx' he⟩

include b p σ hπ hs in
theorem Roots.sq_x : (σ^2) x = x := by
  let q := p.act σ hπ
  have hd := hs (σ x-x) (p.delta_le b q) (p.delta_four b q)
  have ht : v (2*(σ x-x)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (p.delta_le b q)) b.two_small
  apply p.x_eq_of_close b (p.act (σ^2) (by simp [pow_two,hπ]))
  rw [show (σ^2) x - x = (σ (σ x-x) - (σ x-x)) + 2*(σ x-x) by
        simp only [map_sub, pow_two, AlgEquiv.mul_apply]
        ring]
  exact v.map_add_lt hd ht

include b p σ hπ hs in
theorem Roots.sq_y_ne (hx : σ x ≠ x) : (σ^2) y ≠ y := by
  let q := p.act σ hπ
  let d := σ x-x
  let e := corr x y (σ x) (σ y)
  have hd : v d = 1 := p.delta_unit b q hx
  have he : v (σ e - e) < 1 := hs e (p.corr_le b q) (p.corr_four b q)
  have ht : v (2*e) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (p.corr_le b q)) b.two_small
  have ht' : v (2*(d^2*x)) < 1 := by
    apply p.two_mul_lt b (by decide : 1 < 8)
    rw [map_mul, map_pow, hd, one_pow, one_mul, pow_one]
  have hxx := p.sq_x b σ hπ hs
  rw [pow_two, AlgEquiv.mul_apply] at hxx
  intro hy
  rw [pow_two, AlgEquiv.mul_apply] at hy
  have hid : (σ e - e) + 2*e + 2*(d^2*x) = -(d^3) := by
    unfold e d corr
    simp only [map_sub, map_mul, map_pow, hxx, hy]
    ring
  have hl := v.map_add_lt (v.map_add_lt he ht) ht'
  rw [hid, v.map_neg, map_pow, hd, one_pow] at hl
  exact lt_irrefl _ hl

include p σ hπ in
theorem Roots.y_flip (hx : σ x = x) (hy : σ y ≠ y) : σ y = 1-y := by
  apply eq_sub_of_add_eq
  apply mul_left_cancel₀ (sub_ne_zero.mpr hy)
  have he := (p.act σ hπ).second
  rw [hx] at he
  linear_combination he - p.second

include b p σ hπ hs in
theorem Roots.sq_y (hx : σ x ≠ x) : (σ^2) y = 1-y :=
  p.y_flip (σ^2) (by simp [pow_two,hπ]) (p.sq_x b σ hπ hs) (p.sq_y_ne b σ hπ hs hx)

open IntermediateField

theorem galois_of_stable [FiniteDimensional K F] [IsGalois K F] {S : Set F}
    (h : ∀ σ : Gal(F/K), (∀ z ∈ S, σ z = z) →
      ∀ τ : Gal(F/K), ∀ z ∈ S, σ (τ z) = τ z) :
    IsGalois K (adjoin K S) := by
  refine {
    to_isSeparable := Algebra.isSeparable_tower_bot_of_isSeparable K (adjoin K S) F
    to_normal := ?_ }
  apply normal_iff_forall_map_le'.mpr
  intro τ
  rw [adjoin_map, adjoin_le_iff]
  rintro _ ⟨z, hz, rfl⟩
  suffices τ z ∈ fixedField (adjoin K S).fixingSubgroup by
    rw [IsGalois.fixedField_fixingSubgroup] at this
    exact this
  intro σ
  exact h σ (fun a ha => (mem_fixingSubgroup_iff _ _).mp σ.2 a (subset_adjoin _ _ ha)) τ z hz

include b p in
theorem Roots.galois [FiniteDimensional K F] [IsGalois K F]
    (hbase : ∀ σ : Gal(F/K), σ π = π) (hfix : ∀ σ : Gal(F/K), FixFour v σ) :
    IsGalois K (adjoin K ({x,y} : Set F)) := by
  apply galois_of_stable
  intro σ hσ τ z hz
  have he := p.fix_of_fix b (p.act τ (hbase τ)) σ (hbase σ) (hfix σ)
    (hσ x (by simp)) (hσ y (by simp))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl|rfl
  · exact he.1
  · exact he.2

include b p in
theorem Roots.galois_first [FiniteDimensional K F] [IsGalois K F]
    (hbase : ∀ σ : Gal(F/K), σ π = π) (hfix : ∀ σ : Gal(F/K), FixFour v σ) :
    IsGalois K (adjoin K ({x} : Set F)) := by
  apply galois_of_stable
  intro σ hσ τ z hz
  obtain rfl := Set.mem_singleton_iff.mp hz
  have hx := hσ z (by simp)
  have q := p.act τ (hbase τ)
  have hd := hfix σ (τ z-z) (p.delta_le b q) (p.delta_four b q)
  rw [map_sub σ, hx, sub_sub_sub_cancel_right] at hd
  exact q.x_eq_of_close b (q.act σ (hbase σ)) hd

end UnitDistance.MixedTower.Local.Quaternion

