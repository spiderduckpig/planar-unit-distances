module

public import UnitDistance.MixedTower.Local.SquareClasses
public import UnitDistance.MixedTower.Local.GradeTwo
public import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.FiniteUnramified

@[expose] public section

/-!
# Dyadic valuations and principal-unit grades
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : K}

local notation "ν" => ValuativeRel.valuation K

theorem mem_grade (hπ : (ν).IsUniformizer π) (x : 𝒪[K]) (n : ℕ) :
    x ∈ (𝓂[K] ^ n : Ideal 𝒪[K]) ↔ ν (x:K) ≤ ν π ^ n := by
  let p : 𝒪[K] := ⟨π,hπ.val_lt_one.le⟩
  have hp : Irreducible p :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer p).mpr
      (Valuation.IsUniformizer.is_generator (v := ν) hπ)
  change x ∈ ((𝓂[K] ^ n : Ideal 𝒪[K]) : Set 𝒪[K]) ↔ _
  rw [Irreducible.maximalIdeal_pow_eq_setOfPred_le_v_coe_pow (v := ν) hp]
  rfl

theorem gradeTwo_of_valuation (hπ : (ν).IsUniformizer π) (h2 : ν 2 = ν π ^ 2) :
    GradeTwo K := by
  have h : ν ((2 : 𝒪[K]) : K) = ν π ^ 2 := by
    change ν ((algebraMap 𝒪[K] K) 2) = _
    rwa [map_ofNat]
  constructor
  · exact (mem_grade hπ _ _).mpr h.le
  · rw [mem_grade hπ,h,not_le]
    rw [show 3 = 2 + 1 from rfl, pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos hπ.val_pos _) hπ.val_lt_one

theorem in_grade (hπ : (ν).IsUniformizer π) (u : Kˣ) {n : ℕ} (hn : 0 < n)
    (h : ν ((u:K)-1) ≤ ν π ^ n) :
    ∃ x ∈ principalUnits K n, integerUnitsToFieldUnits K x = u := by
  have hu : ν (u:K) = 1 := by
    have h' : ν ((u:K)-1) < ν 1 := by
      rw [map_one]
      exact h.trans_lt (pow_lt_one₀ zero_le hπ.val_lt_one hn.ne')
    rw [(ν).map_eq_of_sub_lt h',map_one]
  have hi : ν ((u⁻¹:Kˣ):K) = 1 := by rw [Units.val_inv_eq_inv_val,map_inv₀,hu,inv_one]
  let x : 𝒪[K]ˣ :=
    ⟨⟨u,hu.le⟩,⟨↑(u⁻¹),hi.le⟩,Subtype.ext u.val_inv,Subtype.ext u.inv_val⟩
  exact ⟨x,(mem_grade hπ _ _).mpr h,Units.ext rfl⟩

variable (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [Module.Finite 𝒪[K] 𝒪[L]] [IsUnramifiedValuedExtension K L]

theorem uniformizer_map (hπ : (ν).IsUniformizer π) :
    (ValuativeRel.valuation L).IsUniformizer (algebraMap K L π) := by
  let p : 𝒪[K] := ⟨π,hπ.val_lt_one.le⟩
  have hp : (𝓂[K] : Ideal 𝒪[K]) = Ideal.span {p} :=
    Valuation.IsUniformizer.is_generator (v := ν) hπ
  have he := maximalIdeal_map_eq_maximalIdeal_of_unramifiedValuation K L
  rw [hp,Ideal.map_span,Set.image_singleton] at he
  exact Valuation.isUniformizer_of_maximalIdeal_eq_span
    (v := ValuativeRel.valuation L) (r := ⟨_, (algebraMap 𝒪[K] 𝒪[L] p).property⟩) he.symm

omit [Module.Finite 𝒪[K] 𝒪[L]] [IsUnramifiedValuedExtension K L]
    [FiniteDimensional K L] [TopologicalSpace K] [TopologicalSpace L]
    [IsNonarchimedeanLocalField K] [IsNonarchimedeanLocalField L] in
theorem two_map (h : ν 2 = ν π ^ 2) :
    ValuativeRel.valuation L 2 = ValuativeRel.valuation L (algebraMap K L π) ^ 2 := by
  rw [← map_pow, ← map_pow (algebraMap K L), ← map_ofNat (algebraMap K L) 2]
  have hv := Valuation.HasExtension.val_isEquiv_comap (vR := ν)
    (vA := ValuativeRel.valuation L)
  rw [← map_pow] at h
  exact (Valuation.IsEquiv.eq_iff hv).mp h

end UnitDistance.MixedTower.Local

