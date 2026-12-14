module

public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnits
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

/-!
# The squaring maps in ramification index two

Factorization of the difference of two squares detects the two-element
kernel in the second grade. This avoids choosing residue-field coordinates.
-/

noncomputable section
open scoped ValuativeRel
open LocalFieldTheory

namespace UnitDistance.MixedTower.Local

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The element 2 has exact valuation two. -/
structure GradeTwo (K : Type) [Field K] [ValuativeRel K] : Prop where
  two : (2 : 𝒪[K]) ∈ (𝓂[K] ^ 2 : Ideal 𝒪[K])
  sharp : (2 : 𝒪[K]) ∉ (𝓂[K] ^ 3 : Ideal 𝒪[K])

namespace GradeTwo

private theorem split_product {a b : 𝒪[K]} {n : ℕ}
    (ha : a ∈ (𝓂[K] ^ n : Ideal 𝒪[K]))
    (hb : b ∈ (𝓂[K] ^ n : Ideal 𝒪[K]))
    (h : a*b ∈ (𝓂[K] ^ (n+n+1) : Ideal 𝒪[K])) :
    a ∈ (𝓂[K] ^ (n+1) : Ideal 𝒪[K]) ∨ b ∈ (𝓂[K] ^ (n+1) : Ideal 𝒪[K]) := by
  obtain ⟨p,hp⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have he := (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp
  rw [he, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha hb h
  rw [he, Ideal.span_singleton_pow, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  rw [pow_succ, pow_add, mul_mul_mul_comm] at h
  have hxy : p ∣ x*y := (mul_dvd_mul_iff_left
    (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hp.ne_zero))).mp h
  rw [pow_succ]
  exact (hp.prime.dvd_or_dvd hxy).imp (mul_dvd_mul_left _) (mul_dvd_mul_left _)

variable (D : GradeTwo K)
include D

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem square {u : 𝒪[K]ˣ} {n m : ℕ} (hu : u ∈ principalUnits K n)
    (hn : m ≤ n) (hm : m ≤ 2) : u^2 ∈ principalUnits K (n+m) := by
  rw [mem_principalUnits_iff] at hu ⊢
  rw [Units.val_pow_eq_pow_val, show (u:𝒪[K])^2-1 =
    ((u:𝒪[K])-1)*(((u:𝒪[K])-1)+2) by ring, pow_add]
  exact Ideal.mul_mem_mul hu (Ideal.add_mem _ (Ideal.pow_le_pow_right hn hu)
    (Ideal.pow_le_pow_right hm D.two))

theorem square_step {u : 𝒪[K]ˣ} {n : ℕ} (hu : u ∈ principalUnits K n)
    (hn : n ≤ 2) (hs : u^2 ∈ principalUnits K (n+n+1)) :
    u ∈ principalUnits K (n+1) ∨ -u ∈ principalUnits K (n+1) := by
  rw [mem_principalUnits_iff] at hu hs
  rw [Units.val_pow_eq_pow_val, show (u:𝒪[K])^2-1 =
    ((u:𝒪[K])-1)*(((u:𝒪[K])-1)+2) by ring] at hs
  have hh := split_product hu (Ideal.add_mem _ hu (Ideal.pow_le_pow_right hn D.two)) hs
  apply hh.imp_right
  intro h
  rw [mem_principalUnits_iff, Units.val_neg, show -(u:𝒪[K])-1 =
    -(((u:𝒪[K])-1)+2) by ring]
  exact (Ideal.neg_mem_iff _).mpr h

theorem square_first {u : 𝒪[K]ˣ} (hu : u ∈ principalUnits K 1)
    (hs : u^2 ∈ principalUnits K 3) : u ∈ principalUnits K 2 := by
  rcases D.square_step hu (by decide) hs with h|h
  · exact h
  · rw [mem_principalUnits_iff, Units.val_neg] at h
    rw [mem_principalUnits_iff, show (u:𝒪[K])-1 = -(-(u:𝒪[K])-1)-2 by ring]
    exact Ideal.sub_mem _ ((Ideal.neg_mem_iff _).mpr h) D.two

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem neg_one : (-1 : 𝒪[K]ˣ) ∈ principalUnits K 2 ∧ (-1 : 𝒪[K]ˣ) ∉ principalUnits K 3 := by
  simpa only [mem_principalUnits_iff, Units.val_neg, Units.val_one,
    show (-1 : 𝒪[K])-1 = -2 by ring, Ideal.neg_mem_iff] using And.intro D.two D.sharp

end GradeTwo

end UnitDistance.MixedTower.Local

