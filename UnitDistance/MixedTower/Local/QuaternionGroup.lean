module

public import UnitDistance.MixedTower.Local.QuaternionRamification
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Quaternion inertia

The description uses the central involution and the six square roots of
that involution. It works directly in the Galois group, so the projection
to the four-element quotient remains the restriction to the quartic field.
-/

noncomputable section

namespace UnitDistance.MixedTower.Local.Quaternion

open scoped commutatorElement

/-- Intrinsic characterization of the quaternion group of order eight. -/
structure Shape {G : Type} [Group G] (z : G) : Prop where
  card : Nat.card G = 8
  ne : z ≠ 1
  sq : z^2 = 1
  other : ∀ g : G, g ≠ 1 → g ≠ z → g^2 = z

section Group

variable {G : Type} [Group G] {z : G} (q : Shape z)

include q

theorem Shape.central (g : G) : Commute g z := by
  by_cases h : g = 1
  · rw [h]; exact Commute.one_left _
  by_cases h' : g = z
  · rw [h']
  rw [← q.other g h h']
  exact Commute.refl _ |>.pow_right _

theorem Shape.fourth (g : G) : g^4 = 1 := by
  by_cases h : g = 1
  · simp [h]
  rw [show 4 = 2*2 from rfl, pow_mul]
  by_cases h' : g = z
  · rw [h', q.sq, one_pow]
  · rw [q.other _ h h', q.sq]

theorem Shape.sq_eq_one_iff {g : G} : g^2 = 1 ↔ g = 1 ∨ g = z := by
  constructor
  · intro h
    by_contra! hn
    exact q.ne ((q.other g hn.1 hn.2).symm.trans h)
  · rintro (rfl|rfl)
    · simp
    · exact q.sq

theorem Shape.unique_involution {g : G} (hg : g ≠ 1) (hs : g^2 = 1) : g = z :=
  (q.sq_eq_one_iff.mp hs).resolve_left hg

theorem Shape.fixed (σ : MulAut G) : σ z = z :=
  q.unique_involution (by simpa using q.ne) (by rw [← map_pow, q.sq, map_one])

theorem Shape.inv {g : G} (hg : g^2 = z) : g⁻¹ = g * z := by
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_assoc, ← pow_two, hg, ← pow_two, q.sq]

theorem Shape.bracket {g h : G} (hg : g^2 = z) (hh : h^2 = z) (hgh : (g*h)^2 = z) :
    ⁅g,h⁆ = z := by
  rw [commutatorElement_def, q.inv hg, q.inv hh, ← mul_assoc _ g z,
    mul_assoc _ z, ← mul_assoc z, (q.central h).symm.eq, mul_assoc h z, ← pow_two, q.sq, mul_one]
  simpa only [pow_two, mul_assoc] using hgh

theorem Shape.bracket_of_independent {H : Type} [Group H] (ρ : G →* H) (hz : ρ z = 1)
    {g h : G} (hg : ρ g ≠ 1) (hh : ρ h ≠ 1) (hgh : ρ g * ρ h ≠ 1) :
    ⁅g,h⁆ = z := by
  have aux (x : G) (hx : ρ x ≠ 1) : x^2 = z :=
    q.other x (fun e => hx (e ▸ map_one ρ)) (fun e => hx (e ▸ hz))
  exact q.bracket (aux _ hg) (aux _ hh) (aux _ (by rw [map_mul]; exact hgh))

end Group

open IntermediateField
open LocalFieldTheory
open scoped ValuativeRel

variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem Pair.ext {π : K} (p : Pair K F π) {σ τ : Gal(F/K)}
    (hx : σ p.x = τ p.x) (hy : σ p.y = τ p.y) : σ = τ := by
  apply inv_mul_eq_one.mp
  apply p.ext_one
  · simp [← hx]
  · simp [← hy]

theorem Pair.exists_move [FiniteDimensional K F] [IsGalois K F] {π : K}
    (p : Pair K F π) (hc : Nat.card Gal(F/K) = 8) :
    ∃ σ : Gal(F/K), σ p.x ≠ p.x := by
  by_contra! h
  have hh : (adjoin K ({p.x} : Set F)).fixingSubgroup = ⊤ := by
    refine top_unique ?_
    intro σ _
    apply fixes_adjoin
    simpa only [Set.mem_singleton_iff, forall_eq] using h σ
  have hr := IsGalois.card_fixingSubgroup_eq_finrank (adjoin K ({p.x} : Set F))
  rw [hh, Subgroup.card_top, hc] at hr
  exact (by decide : ¬(8:ℕ) ≤ 2) (hr.le.trans p.degree_bounds.2)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [FiniteDimensional K F] [IsGalois K F]
    {π : (localCompleteDVF K).valuationSubring}
    (p : Pair K F (π : K))
    (b : Base (localCompleteDVF K).valuation (π : K))
    (hπ : (localCompleteDVF K).valuation.IsUniformizer (π : K))
    (hc : Nat.card (localCompleteDVF K).residueField = 256)

include p b hπ hc

theorem Pair.shape :
    ∃ z : Gal(F/K), Shape z ∧ z p.x = p.x ∧ z p.y = 1-p.y := by
  let v := localCompleteDVF K
  let w := chosenLocalExtensionCompleteDVF K F
  have bw := b.extend (base := v.toDVF) w.toDVF
  have hfix := fixFour_of_card (chosenLocalExtensionCompleteDVF_hasUniqueDVFValuationExtension K F) hc
  have hcard := (upper_bounds K F p b hπ hc).1
  obtain ⟨σ, hσ⟩ := p.exists_move hcard
  have sqx (τ : Gal(F/K)) : (τ^2) p.x = p.x :=
    p.eqs.sq_x bw τ (τ.commutes _) (hfix τ)
  have sqy (τ : Gal(F/K)) (ht : τ p.x ≠ p.x) : (τ^2) p.y = 1-p.y :=
    p.eqs.sq_y bw τ (τ.commutes _) (hfix τ) ht
  refine ⟨σ^2, ⟨hcard,?_,?_,?_⟩,sqx _,sqy σ hσ⟩
  · intro he
    apply p.eqs.sq_y_ne bw σ (σ.commutes _) (hfix σ) hσ
    rw [he, AlgEquiv.one_apply]
  · apply p.ext_one (sqx _)
    rw [pow_two (σ^2), AlgEquiv.mul_apply, sqy σ hσ, map_sub, map_one, sqy σ hσ, sub_sub_cancel]
  · intro τ ht hn
    by_cases hh : τ p.x = p.x
    · have hy : τ p.y ≠ p.y := fun hy => ht (p.ext_one hh hy)
      exact (hn (p.ext (hh.trans (sqx _).symm)
        ((p.eqs.y_flip τ (τ.commutes _) hh hy).trans (sqy σ hσ).symm))).elim
    exact p.ext ((sqx _).trans (sqx _).symm) ((sqy τ hh).trans (sqy σ hσ).symm)

end UnitDistance.MixedTower.Local.Quaternion

