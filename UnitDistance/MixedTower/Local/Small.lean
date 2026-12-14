module

public import UnitDistance.MixedTower.Local.Graded

@[expose] public section

/-!
# Small Frobenius modules for the two inertia quotients
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open Strings

variable {A M : Type} [CommGroup A] [CommGroup M]

/-- Properties of the smaller quotient of an abelian inertia group. -/
structure Small (U : ℕ → Subgroup A) (φ : A →* A) (a b c : A) (s : ℕ)
    (q : A →* M) (ψ : M →* M) : Prop where
  surj : Function.Surjective q
  card : Nat.card M = 2^(7+s)
  act : ∀ x, q (φ x) = ψ (q x)
  four : ∀ x : M, x^4 = 1
  b2 : q b ^ 2 = 1
  c2 : q c ^ 2 = 1
  dc : delta ψ (q c) = 1
  db : delta ψ (delta ψ (q b)) = 1
  da : s = 1 → delta ψ (q a)^2 = 1
  fourth : ∀ x, (delta ψ)^[4] x = 1
  sq : ∀ x, delta ψ (delta ψ x)^2 = 1
  whole : (U 1).map q = ⊤
  after_one : Nat.card ((U 2).map q) ≤ 2^s * 8
  after_two : Nat.card ((U 3).map q) ≤ 8
  after_three : Nat.card ((U 4).map q) ≤ 2
  factors : ∀ {X : Type} [CommGroup X] (χ : A →* X), (∀ x : X, x^2 = 1) →
    (∀ x, χ (φ (φ x)) = χ x) → q.ker ≤ χ.ker

namespace Graded
variable {U : ℕ → Subgroup A} {φ : A →* A} {a b c : A} (G : Graded A U φ a b c)
local notation "R" => G.regular
local notation "d" => delta G.regular.φ
local notation "p" => toFourth A

theorem factors {X : Type} [CommGroup X] (χ : A →* X) (h : ∀ x : X, x^2 = 1)
    (he : ∀ x, χ (φ (φ x)) = χ x) (s : ℕ) :
    (((R).cut s).comp p).ker ≤ χ.ker := by
  have hl : (powMonoidHom (α := A) 4).range ≤ χ.ker := by
    rintro _ ⟨x,rfl⟩
    change χ (x^4) = 1
    rw [map_pow,show 4 = 2*2 from rfl,pow_mul,h]
  let f : Fourth A →* X := QuotientGroup.lift _ χ hl
  have hf (x : Fourth A) : f (d (d x)) = 1 := by
    obtain ⟨x,rfl⟩ := fourth_surj A x
    rw [G.frob,delta_apply,delta_apply,map_div,fourth_action_apply,map_div (fourth_action φ),
      fourth_action_apply,fourth_action_apply,map_div f,map_div f]
    change χ (φ (φ x)) / χ (φ x) / (χ (φ x) / χ x) = 1
    rw [he,div_eq_one,div_eq_div_iff_mul_eq_mul,← pow_two,← pow_two,h,h]
  have hd (x : Fourth A) (i : ℕ) : f (d^[i] (d^[2] x)) = 1 := by
    rw [← Function.iterate_add_apply,add_comm,Function.iterate_add_apply]
    exact hf _
  have ht : (R).tail s ≤ f.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rw [block_le]
      exact fun i _ => hd (d^[2] (R).a) i
    · rw [block_le]
      intro i _
      rw [MonoidHom.mem_ker, iter_pow, map_pow,h]
    · rw [block_le]
      exact fun i _ => hd _ i
  intro x hx
  have hx' : p x ∈ (R).tail s := ((R).cut_mem _).mp hx
  exact ht hx'

theorem small {s : ℕ} (hs : s ≤ 2) :
    Small U φ a b c s (((R).cut s).comp p) ((R).frob hs) := by
  constructor
  · exact (R).cut_surjective.comp (fourth_surj A)
  · exact (R).cut_card hs
  · intro x
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← fourth_action_apply,← G.frob]
    exact (R).cut_frob hs _
  · exact (R).cut_exp
  · rw [MonoidHom.comp_apply,← G.second,← map_pow,(R).b2,map_one]
  · rw [MonoidHom.comp_apply,← G.third,← map_pow,(R).c2,map_one]
  · rw [MonoidHom.comp_apply,← G.third,(R).frob_delta hs]
    exact (R).cut_c hs
  · rw [MonoidHom.comp_apply,← G.second,(R).frob_delta hs]
    exact (R).cut_b hs
  · intro h
    subst s
    rw [MonoidHom.comp_apply,← G.first,(R).frob_delta hs]
    exact (R).cut_asq hs
  · rw [(R).frob_delta hs]
    exact (R).cut_nil hs
  · rw [(R).frob_delta hs]
    exact (R).cut_sq_nil hs
  · rw [← Subgroup.map_map,G.u1,Subgroup.map_top,
      MonoidHom.range_eq_top_of_surjective _ (R).cut_surjective]
  · rw [← Subgroup.map_map,G.u2]
    exact (R).cut_second_bound hs
  · rw [← Subgroup.map_map,G.u3]
    exact (R).cut_third_bound hs
  · rw [← Subgroup.map_map,G.u4]
    exact (R).cut_fourth_bound
  · exact fun χ hx he => G.factors χ hx he s

end Graded

end UnitDistance.MixedTower.Local

