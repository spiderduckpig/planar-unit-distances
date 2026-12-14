module

public import UnitDistance.MixedTower.Selective.Arithmetic.Profile
public import UnitDistance.MixedTower.Selective.Depth.Different

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Descent of stabilizer data to a relative arithmetic profile
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical Pointwise
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra K E]

section Local

variable [IsGalois K E] (P : Place E)

theorem local_card :
    Nat.card (MulAction.stabilizer Gal(E/K) P.asIdeal) =
      P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) ∧
    Nat.card (P.asIdeal.inertia Gal(E/K)) = P.asIdeal.ramificationIdx (𝓞 K) := by
  let v := P.under (𝓞 K)
  have := primeFiber_liesOver K E v ⟨P,rfl⟩
  have := v.isMaximal
  have := P.isMaximal
  have a := Ideal.card_stabilizer_eq (G := Gal(E/K)) v.asIdeal P.asIdeal
  have b := Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(E/K)) v.asIdeal P.asIdeal
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal Gal(E/K),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal P.asIdeal Gal(E/K)] at a
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal Gal(E/K)] at b
  exact ⟨a,b⟩

theorem trivial_stabilizer
    (h : ∀ τ : Gal(E/K), τ • P.asIdeal = P.asIdeal → τ = 1) :
    P.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have he : Nat.card (MulAction.stabilizer Gal(E/K) P.asIdeal) = 1 :=
    Nat.card_eq_one_iff_exists.mpr ⟨1,fun τ =>
      Subtype.ext (h τ.1 (MulAction.mem_stabilizer_iff.mp τ.2))⟩
  rw [(local_card (K := K) P).1] at he
  exact ⟨Nat.eq_one_of_dvd_one ⟨_,he.symm⟩,
    Nat.eq_one_of_dvd_one ⟨_,he.symm.trans (mul_comm _ _)⟩⟩

theorem involution_stabilizer
    (τ : Gal(E/K)) (hτ : τ ≠ 1) (ht : τ • P.asIdeal = P.asIdeal)
    (hu : ∀ σ : Gal(E/K), σ • P.asIdeal = P.asIdeal → σ ≠ 1 → σ = τ)
    (hd : ∀ x : 𝓞 E, τ • x - x ∈ P.asIdeal ^ 10) :
    P.asIdeal.ramificationIdx (𝓞 K) = 2 ∧ P.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
      P.asIdeal ^ 10 ∣ differentIdeal (𝓞 K) (𝓞 E) := by
  have hc (G : Subgroup Gal(E/K)) (hg : τ ∈ G)
      (hle : G ≤ MulAction.stabilizer Gal(E/K) P.asIdeal) : Nat.card G = 2 := by
    apply (Nat.card_eq_two_iff' 1).mpr
    refine ⟨⟨τ,hg⟩,fun e => hτ (congrArg Subtype.val e),fun σ hσ => ?_⟩
    exact Subtype.ext (hu σ (MulAction.mem_stabilizer_iff.mp (hle σ.2))
      (fun e => hσ (Subtype.ext e)))
  have ha := hc _ (MulAction.mem_stabilizer_iff.mpr ht) le_rfl
  have hb := hc _ (Depth.mem_inertia P.asIdeal τ (by decide : 1 ≤ 10) hd)
    (Ideal.inertia_le_stabilizer P.asIdeal)
  rw [(local_card (K := K) P).2] at hb
  rw [(local_card (K := K) P).1,hb] at ha
  exact ⟨hb,by omega,Depth.dvd_different _ τ hτ P.ne_bot hd⟩

end Local


open IntermediateField

variable [IsGalois B E]

theorem fixed_trivial (M : Subgroup Gal(E/B)) (P : Place E)
    (h : ∀ τ ∈ M, τ • P.asIdeal = P.asIdeal → τ = 1) :
    P.asIdeal.ramificationIdx (𝓞 (fixedField M)) = 1 ∧
      P.asIdeal.inertiaDeg (𝓞 (fixedField M)) = 1 := by
  let e := subgroupEquivAlgEquiv M
  apply trivial_stabilizer
  intro σ hσ
  obtain ⟨τ,rfl⟩ := e.surjective σ
  have ht : τ = 1 := Subtype.ext (h τ τ.2 hσ)
  exact (congrArg e ht).trans (map_one e)

theorem fixed_involution (M : Subgroup Gal(E/B)) (P : Place E)
    (τ : Gal(E/B)) (hm : τ ∈ M) (ht : τ • P.asIdeal = P.asIdeal) (hne : τ ≠ 1)
    (hu : ∀ σ ∈ M, σ • P.asIdeal = P.asIdeal → σ ≠ 1 → σ = τ)
    (hd : ∀ x : 𝓞 E, τ • x - x ∈ P.asIdeal ^ 10) :
    P.asIdeal.ramificationIdx (𝓞 (fixedField M)) = 2 ∧
    P.asIdeal.inertiaDeg (𝓞 (fixedField M)) = 1 ∧
    P.asIdeal ^ 10 ∣ differentIdeal (𝓞 (fixedField M)) (𝓞 E) := by
  let e := subgroupEquivAlgEquiv M
  refine involution_stabilizer P (e ⟨τ,hm⟩) ?_ ht ?_ hd
  · intro he
    exact hne (congrArg Subtype.val (e.injective (he.trans (map_one e).symm)))
  intro σ hσ hσ'
  obtain ⟨g,rfl⟩ := e.surjective σ
  apply congrArg e
  apply Subtype.ext
  exact hu g g.2 hσ (fun h => hσ' ((congrArg e (show g = 1 from Subtype.ext h)).trans
    (map_one e)))

theorem of_stabilizers (s : Splitting B E) (M : Subgroup Gal(E/B))
    (h₂ : ∀ i (P : PrimeFiber B E (s.dy i)), ∃ a : Gal(E/B),
      ∀ τ ∈ M, τ • P.1.asIdeal = P.1.asIdeal → τ = 1 ∨
        Groups.quaternion i = true ∧ τ = a ∧ ∀ x : 𝓞 E, τ • x - x ∈ P.1.asIdeal^10)
    (hm : ∀ i, Groups.quaternion i = true →
      Fintype.card (PrimeFiber B E (s.dy i)) ≤ 64 *
        (Finset.univ.filter (fun P : PrimeFiber B E (s.dy i) =>
          ∃ τ ∈ M, τ • P.1.asIdeal = P.1.asIdeal ∧ τ ≠ 1)).card)
    (ho : ∀ v : Place B, v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 ∨
      v.asIdeal.absNorm = 49 → ∀ P : PrimeFiber B E v,
        ∀ τ ∈ M, τ • P.1.asIdeal = P.1.asIdeal → τ = 1) :
    Profile (fixedField M) s := by
  have he (i) (P : PrimeFiber B E (s.dy i))
      (h : ∃ τ ∈ M, τ • P.1.asIdeal = P.1.asIdeal ∧ τ ≠ 1) :
      Groups.quaternion i = true ∧
      P.1.asIdeal.ramificationIdx (𝓞 (fixedField M)) = 2 ∧
      P.1.asIdeal.inertiaDeg (𝓞 (fixedField M)) = 1 ∧
      P.1.asIdeal ^ 10 ∣ differentIdeal (𝓞 (fixedField M)) (𝓞 E) := by
    obtain ⟨τ,hτ,ht,hne⟩ := h
    obtain ⟨a,ha⟩ := h₂ i P
    obtain ⟨hq,hta,hd⟩ := (ha τ hτ ht).resolve_left hne
    refine ⟨hq,fixed_involution M P.1 τ hτ ht hne ?_ hd⟩
    intro σ hσ hs hs'
    exact ((ha σ hσ hs).resolve_left hs').2.1.trans hta.symm
  constructor
  · intro i P
    by_cases h : ∃ τ ∈ M, τ • P.1.asIdeal = P.1.asIdeal ∧ τ ≠ 1
    · obtain ⟨hq,hr,hf,hd⟩ := he i P h
      exact ⟨hf,.inr ⟨hq,hr,hd⟩⟩
    have h' := fixed_trivial M P.1
      (fun τ ht hs => Classical.byContradiction fun hn => h ⟨τ,ht,hs,hn⟩)
    exact ⟨h'.2,.inl h'.1⟩
  · intro i hi
    refine (hm i hi).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
    intro P hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(he i P (Finset.mem_filter.mp hp).2).2.1⟩
  · exact fun v hv P => fixed_trivial M P.1 (ho v hv P)

end UnitDistance.MixedTower.Selective.Arithmetic
