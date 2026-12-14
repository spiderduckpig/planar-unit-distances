module

public import UnitDistance.MixedTower.Local.GradeTwo
public import UnitDistance.MixedTower.Local.LubinTate

@[expose] public section

/-!
# Fourth powers and the sizes of the reciprocity images over the octic
-/

noncomputable section
open scoped ValuativeRel
open LocalFieldTheory

namespace UnitDistance.MixedTower.Local
namespace GradeTwo

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (D : GradeTwo K) (hK : Nat.card 𝓀[K] = 256)

local notation "U" => principalUnits K

include hK

theorem grade_map_index {A : Type} [Group A] (f : 𝒪[K]ˣ →* A)
    (i : ℕ) :
    (f.ker ⊓ U (i+1)).index =
      Nat.card ((U (i+1)).map f) * (255 * 256 ^ i) := by
  rw [Subgroup.index_inf, Subgroup.relIndex_ker, principalUnits_index, hK]

theorem grade_map_card {A : Type} [Group A] (f : 𝒪[K]ˣ →* A)
    {i j : ℕ} (h : f.ker ⊓ U (i+1) = U (j+1)) :
    Nat.card ((U (i+1)).map f) * (255 * 256 ^ i) = 255 * 256 ^ j := by
  rw [← grade_map_index hK, h, principalUnits_index, hK]

include D

theorem first_surjective {u : 𝒪[K]ˣ} (hu : u ∈ U 2) :
    ∃ v ∈ U 1, u / v^2 ∈ U 3 := by
  let g := QuotientGroup.mk' (U 3)
  let f := g.comp (powMonoidHom 2)
  have hk : f.ker ⊓ U 1 = U 2 := by
    have h (x : 𝒪[K]ˣ) : x ∈ f.ker ↔ x^2 ∈ U 3 := QuotientGroup.eq_one_iff _
    exact le_antisymm (fun x hx => D.square_first hx.2 ((h x).mp hx.1))
      fun x hx => ⟨(h x).mpr (D.square hx (by decide : 1 ≤ 2) (by decide)),
        principalUnits_antitone K (by decide : 1 ≤ 2) hx⟩
  have hg : g.ker ⊓ U 2 = U 3 := by
    rw [QuotientGroup.ker_mk', inf_eq_left.mpr (principalUnits_antitone K (by decide : 2 ≤ 3))]
  have hf := grade_map_card hK f (i := 0) (j := 1) hk
  have hc := grade_map_card hK g (i := 1) (j := 2) hg
  change Nat.card ((U 1).map f) * 255 = 65280 at hf
  change Nat.card ((U 2).map g) * 65280 = 16711680 at hc
  have he : (U 1).map f = (U 2).map g := by
    have hin : (U 1).map f ≤ (U 2).map g := by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v^2, D.square hv (by decide : 1 ≤ 1) (by decide), rfl⟩
    have : Finite ((U 2).map g) := Nat.finite_of_card_ne_zero (by omega)
    exact Subgroup.eq_of_le_of_card_ge hin (by omega)
  have hm : g u ∈ (U 1).map f := by rw [he]; exact ⟨u,hu,rfl⟩
  obtain ⟨v,hv,e⟩ := hm
  refine ⟨v,hv,?_⟩
  exact QuotientGroup.eq_iff_div_mem.mp e.symm

theorem second_card {A : Type} [Group A] (g : 𝒪[K]ˣ →* A) (hg : g.ker = U 5) :
    Nat.card ((U 2).map (g.comp (powMonoidHom 2))) = 128 := by
  let f := g.comp (powMonoidHom 2)
  have hk (x : 𝒪[K]ˣ) : x ∈ f.ker ↔ x^2 ∈ U 5 := by rw [← hg]; rfl
  have hle : U 3 ≤ f.ker ⊓ U 2 := by
    intro x hx
    exact ⟨(hk x).mpr (D.square hx (by decide : 2 ≤ 3) (by decide)),
      principalUnits_antitone K (by decide : 2 ≤ 3) hx⟩
  have hi : (U 3).relIndex (f.ker ⊓ U 2) = 2 := by
    rw [Subgroup.relIndex, Subgroup.index_eq_two_iff_exists_notMem_and']
    have h1 : (-1 : 𝒪[K]ˣ) ∈ f.ker := (hk _).mpr (by simp)
    refine ⟨⟨-1,h1,D.neg_one.1⟩, D.neg_one.2, ?_⟩
    rintro ⟨x,hx,h⟩
    change -1*x ∈ U 3 ∨ x ∈ U 3
    rw [neg_one_mul, or_comm]
    exact D.square_step h (by decide) ((hk _).mp hx)
  have hi' := Subgroup.relIndex_mul_index hle
  rw [hi, grade_map_index hK f 1, principalUnits_index K 2, hK] at hi'
  change 2 * (Nat.card ((U 2).map f) * 65280) = 16711680 at hi'
  change Nat.card ((U 2).map f) = 128
  omega

theorem fourth_eq_second_squared {A : Type} [Group A] (g : 𝒪[K]ˣ →* A) (hg : g.ker = U 5) :
    (U 1).map (g.comp (powMonoidHom 4)) = (U 2).map (g.comp (powMonoidHom 2)) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨v^2,D.square hv (by decide : 1 ≤ 1) (by decide),?_⟩
    change g ((v^2)^2) = g (v^4)
    rw [← pow_mul]
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨v,hv,h⟩ := D.first_surjective hK hu
    refine ⟨v,hv,?_⟩
    have hh := D.square h (by decide : 2 ≤ 3) (by decide)
    change (u / v^2)^2 ∈ U 5 at hh
    rw [← hg, MonoidHom.mem_ker, div_pow, ← pow_mul, map_div, div_eq_one] at hh
    exact hh.symm

theorem fourth_card {A : Type} [Group A] (g : 𝒪[K]ˣ →* A) (hg : g.ker = U 5) :
    Nat.card ((U 1).map (g.comp (powMonoidHom 4))) = 128 := by
  rw [D.fourth_eq_second_squared hK g hg, D.second_card hK g hg]

omit D

variable {A B : Type} [Group A] [Group B] (g : 𝒪[K]ˣ →* A)
  (q : A →* B) (hg : g.ker = principalUnits K 5) (hs : Function.Surjective g)
  (hk : ∀ x, q x = 1 ↔ ∃ y, y ^ 4 = x)

include hK hs

theorem tame_pow (x : A) : x^255 ∈ (U 1).map g := by
  obtain ⟨u,rfl⟩ := hs x
  refine ⟨u^255,?_,map_pow _ _ _⟩
  have h : Nat.card (𝒪[K]ˣ ⧸ U 1) = 255 := by
    rw [← Subgroup.index_eq_card, principalUnits_index K 0, hK]
    decide
  have ht := pow_card_eq_one' (x := QuotientGroup.mk' (U 1) u)
  rw [h, ← map_pow] at ht
  exact (QuotientGroup.eq_one_iff _).mp ht

include hk

theorem first_top (hq : Function.Surjective q) :
    ((U 1).map g).map q = ⊤ := by
  apply top_unique
  intro b _
  obtain ⟨x,rfl⟩ := hq b
  refine ⟨(x^255)⁻¹, Subgroup.inv_mem _ (tame_pow hK g hs x), ?_⟩
  rw [map_inv, inv_eq_iff_mul_eq_one, ← map_mul, ← pow_succ]
  exact (hk _).mpr ⟨x^64, by rw [← pow_mul]⟩

include D hK

theorem four_inter {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ 4) :
    q.ker ⊓ (U i).map g = (U 1).map (g.comp (powMonoidHom 4)) := by
  apply le_antisymm
  · rintro x ⟨hx,hx'⟩
    obtain ⟨y,rfl⟩ := (hk x).mp hx
    have h : y^4 ∈ (U 1).map g := Subgroup.map_mono (principalUnits_antitone K hi) hx'
    have hy : y ∈ (U 1).map g := by
      have hy' := ((U 1).map g).div_mem
        (((U 1).map g).pow_mem h 64) (tame_pow hK g hs y)
      rw [← pow_mul, show 4*64 = 255+1 by decide, pow_succ', mul_div_cancel_right] at hy'
      exact hy'
    obtain ⟨u,hu,rfl⟩ := hy
    exact ⟨u,hu,map_pow g u 4⟩
  · rintro _ ⟨u,hu,rfl⟩
    have hs1 := D.square hu (by decide : 1 ≤ 1) (by decide)
    have hs2 := D.square hs1 (by decide : 2 ≤ 2) (by decide)
    rw [← pow_mul] at hs2
    exact ⟨(hk _).mpr ⟨g u, (map_pow g u 4).symm⟩,
      ⟨u^4, principalUnits_antitone K hi' hs2,rfl⟩⟩

include hg

theorem four_quot_card {i : ℕ} (hi : i ≤ 3) :
    Nat.card (((U (i+1)).map g).map q) * 128 * (255 * 256 ^ i) = 255 * 256 ^ 4 := by
  have h := q.ker.relIndex_mul_card ((U (i+1)).map g)
  rw [Subgroup.relIndex_ker, D.four_inter hK g q hs hk (by omega) (by omega),
    D.fourth_card hK g hg] at h
  rw [h]
  apply grade_map_card hK g (j := 4)
  rw [hg, inf_eq_left.mpr (principalUnits_antitone K (by omega : i+1 ≤ 5))]

theorem four_quot_cards (hq : Function.Surjective q) :
    Nat.card B = 33554432 ∧
    Nat.card (((U 2).map g).map q) = 131072 ∧
    Nat.card (((U 3).map g).map q) = 512 ∧
    Nat.card (((U 4).map g).map q) = 2 := by
  have h0 := D.four_quot_card hK g q hg hs hk (i := 0) (by decide)
  have h1 := D.four_quot_card hK g q hg hs hk (i := 1) (by decide)
  have h2 := D.four_quot_card hK g q hg hs hk (i := 2) (by decide)
  have h3 := D.four_quot_card hK g q hg hs hk (i := 3) (by decide)
  rw [first_top hK g q hs hk hq, Subgroup.card_top] at h0
  change Nat.card B * 128 * 255 = 1095216660480 at h0
  change Nat.card (((U 2).map g).map q) * 128 * 65280 = 1095216660480 at h1
  change Nat.card (((U 3).map g).map q) * 128 * 16711680 = 1095216660480 at h2
  change Nat.card (((U 4).map g).map q) * 128 * 4278190080 = 1095216660480 at h3
  omega

end GradeTwo

end UnitDistance.MixedTower.Local

