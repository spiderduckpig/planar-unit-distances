module

public import UnitDistance.MixedTower.Local.Mix
public import UnitDistance.MixedTower.Local.Deep
public import UnitDistance.MixedTower.Local.GradedLevel

@[expose] public section

/-!
# Realizing the joint quotient by a fixed field
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel commutatorElement
open LocalFieldTheory RamificationTheory.LocalField IntermediateField

variable {K L N : Type} [Field K] [Field L] [Field N]
    [Algebra K L] [Algebra K N] [Algebra L N] [IsScalarTower K L N]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [FiniteDimensional K L] [FiniteDimensional K N] [FiniteDimensional L N]
    [IsGalois K L] [IsGalois L N] [IsGalois K N]

variable {A M H X : Type} [CommGroup A] [CommGroup M] [Group H] [CommGroup X]
  {Q : Bool} {a b c : Gal(N/L)} {f : Gal(N/K)}
  {p : Gal(N/L) →* A} {q : A →* M} {u : Gal(N/L) →* H} {r : H →* X}
  (m : Mix Q (inc K L N) a b c f (localUpperRamificationGroup L N) p q u r)

local notation "J" => joint Q (q.comp p) u
local notation "V" => localUpperRamificationGroup L N
include m

theorem Mix.local_bounds {E : Type} [Field E] [Algebra K E] [Algebra E N]
    [IsScalarTower K E N] [FiniteDimensional K E] [IsGalois K E]
    (hu : localUpperRamificationGroup K L 0 = ⊥)
    (hk : ((res K E N).comp (inc K L N)).ker = (J).ker) :
    LocalBounds K E Q := by
  have he (t : ℝ) (ht : 0 ≤ t) :
      Nat.card (localUpperRamificationGroup K E t) = Nat.card ((V t).map (J)) := by
    rw [← upper_restrict K E N, ← upper_unramified K L N hu ht,Subgroup.map_map]
    exact map_card_of_ker _ _ hk _
  refine ⟨?_,fun t ht => (he t (by linarith)).le.trans (m.one ht),
    fun h t ht => (he t (by linarith)).le.trans (m.half h ht),
    fun t ht => (he t (by linarith)).le.trans (m.two ht),
    fun t ht => (he t (by linarith)).le.trans (m.three ht),?_⟩
  · have h := he 0 le_rfl
    rw [local_upper_zero] at h
    exact h.trans (m.joint_order _ le_rfl)
  · intro t ht
    have h := (he t (by linarith)).le.trans (m.four ht)
    exact Subgroup.eq_bot_of_card_le _ h

theorem Mix.local_deep {E : Type} [Field E] [Algebra K E] [Algebra E N]
    [IsScalarTower K E N] [FiniteDimensional K E] [IsGalois K E]
    (hu : localUpperRamificationGroup K L 0 = ⊥)
    (hk : ((res K E N).comp (inc K L N)).ker = (J).ker)
    (hs : ∀ x, (J) (x^2) ∈ (V (3/2)).map (J)) :
    Deep K E Q (res K E N (inc K L N a)) (res K E N f) := by
  intro _
  rw [← map_commutatorElement, ← map_pow, ← upper_restrict K E N,
    ← upper_unramified K L N hu (by norm_num), Subgroup.map_map]
  have h : ⁅f,inc K L N a⁆ = inc K L N (m.F a / a) := by
    rw [commutatorElement_def,map_div,m.act,div_eq_mul_inv]
  rw [h,← map_pow]
  let x := (m.F a / a)^2
  obtain ⟨y,hy,he⟩ := hs (m.F a / a)
  refine ⟨y,hy,?_⟩
  have hm : y / x ∈ (J).ker := by
    rw [MonoidHom.mem_ker,map_div,div_eq_one]
    exact he
  rw [← hk,MonoidHom.mem_ker,map_div,div_eq_one] at hm
  exact hm

variable [CharZero K] {π : K} {D : Dyadic K π}

theorem Mix.fixed_with_depth (t : Octic (inc K L N) (res K L N) f)
    (hu : localUpperRamificationGroup K L 0 = ⊥)
    (s : Letters D (inc K L N a) (inc K L N b) (inc K L N c) f) :
    ∃ (E : IntermediateField K N) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (P : Presentation Q Gal(E/K)), LocalBounds K E Q ∧
        ((∀ x, (J) (x^2) ∈ (V (3/2)).map (J)) → Deep K E Q P.a P.f) ∧
        Letters D P.a P.b P.c P.f := by
  let W := (J).ker.map (inc K L N)
  let : W.Normal := m.normal t
  let E := fixedField W
  let ρ := res K E N
  have hk : ρ.ker = W := by
    rw [show ρ = AlgEquiv.restrictNormalHom E from rfl,
      IntermediateField.restrictNormalHom_ker]
    exact fixingSubgroup_fixedField W
  have he : (ρ.comp (inc K L N)).ker = (J).ker := by
    change ρ.ker.comap (inc K L N) = _
    rw [hk, show W = (J).ker.map (inc K L N) from rfl,
      Subgroup.comap_map_eq_self_of_injective (inc_inj K L N)]
  have hcard : Nat.card Gal(E/K) = if Q then 8192 else 2048 := by
    have hr : Function.Surjective ρ := AlgEquiv.restrictNormalHom_surjective N
    have h := m.index t
    rw [← show ρ.ker = (J).ker.map (inc K L N) from hk, Subgroup.index_ker,
      MonoidHom.range_eq_top_of_surjective ρ hr,Subgroup.card_top] at h
    exact h
  have hp : IsPGroup 2 Gal(E/K) := by
    apply IsPGroup.of_card (n := if Q then 13 else 11)
    rw [hcard]
    cases Q <;> decide
  have hs := s.restrict E
  obtain ⟨P,ha,hb,hc,hf⟩ := m.presentation ρ he hcard (hs.closure hp)
  refine ⟨E,inferInstance,inferInstance,P,m.local_bounds hu he,?_⟩
  rw [ha,hb,hc,hf]
  exact ⟨m.local_deep hu he,hs⟩

theorem Mix.fixed (t : Octic (inc K L N) (res K L N) f)
    (hu : localUpperRamificationGroup K L 0 = ⊥)
    (s : Letters D (inc K L N a) (inc K L N b) (inc K L N c) f) :
    ∃ (E : IntermediateField K N) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (P : Presentation Q Gal(E/K)), LocalBounds K E Q ∧ Letters D P.a P.b P.c P.f := by
  obtain ⟨E,hf,hg,P,hb,_,hs⟩ := m.fixed_with_depth t hu s
  exact ⟨E,hf,hg,P,hb,hs⟩

end UnitDistance.MixedTower.Local

