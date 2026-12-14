module

public import UnitDistance.MixedTower.Selective.Arithmetic.Bounds
public import UnitDistance.MixedTower.Selective.Arithmetic.Auxiliary

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Exclusion of further small norms by an intermediate field
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

variable {s : Splitting B E}

namespace Profile

variable (D : Base.Data B) (h : Profile K s)

include D h

theorem three_norm (P : Place K) (hp : (3 : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.absNorm = 81 := by
  let v := P.under (𝓞 B)
  let Q : PrimeFiber B K v := ⟨P,rfl⟩
  have hv : v.asIdeal.absNorm = 9 := by
    apply (D.norm_at (by decide) D.type_three v).mp
    change algebraMap (𝓞 B) (𝓞 K) ((3:ℕ) : 𝓞 B) ∈ P.asIdeal
    simpa [map_ofNat] using hp
  change Q.1.asIdeal.absNorm = 81
  rw [norm_fiber Q,h.odd_f (.inr (.inl hv)) Q,hv]
  decide

theorem five_norm (P : Place K) (hp : (5 : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.absNorm = 25 := by
  let v := P.under (𝓞 B)
  let Q : PrimeFiber B K v := ⟨P,rfl⟩
  have hv : v.asIdeal.absNorm = 5 := by
    apply (D.norm_at (by decide) D.type_five v).mp
    change algebraMap (𝓞 B) (𝓞 K) ((5:ℕ) : 𝓞 B) ∈ P.asIdeal
    simpa [map_ofNat] using hp
  change Q.1.asIdeal.absNorm = 25
  rw [norm_fiber Q,h.odd_f (.inl hv) Q,hv]
  decide

theorem seven_norm (P : Place K) (hp : (7 : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.absNorm = 2401 := by
  let v := P.under (𝓞 B)
  let Q : PrimeFiber B K v := ⟨P,rfl⟩
  have hv : v.asIdeal.absNorm = 49 := by
    apply (D.norm_at (by decide) D.type_seven v).mp
    change algebraMap (𝓞 B) (𝓞 K) ((7:ℕ) : 𝓞 B) ∈ P.asIdeal
    simpa [map_ofNat] using hp
  change Q.1.asIdeal.absNorm = 2401
  rw [norm_fiber Q,h.odd_f (.inr (.inr hv)) Q,hv]
  decide

theorem two_norm (P : Place K) (hp : (2 : 𝓞 K) ∈ P.asIdeal) :
    P.asIdeal.absNorm = 256 := by
  let v := P.under (𝓞 B)
  have hv : v.asIdeal.absNorm = 2 := by
    apply (D.norm_at (by decide) D.type_two v).mp
    change algebraMap (𝓞 B) (𝓞 K) ((2:ℕ) : 𝓞 B) ∈ P.asIdeal
    simpa [map_ofNat] using hp
  obtain ⟨i,hi⟩ := covers s.dy s.injective s.norm D.count_two v hv
  let Q : PrimeFiber B K (s.dy i) := ⟨P,hi.symm⟩
  change Q.1.asIdeal.absNorm = 256
  rw [norm_fiber Q,h.dyadic_f i Q,s.norm]
  decide

/-- The intermediate field need only embed into K. In particular the embedding
does not require a separate compatibility hypothesis with the base B. -/
theorem sparse_of_subfield_away (E₀ : Type) [Field E₀] [NumberField E₀] [Algebra E₀ K]
    (h₀ : ∀ q : ℕ, 1 < q → q < 16000000 → q.minFac ≠ 2 → q.minFac ≠ 3 →
      q.minFac ≠ 5 → q.minFac ≠ 7 → q ∉ exceptions → primeNormCount E₀ q = 0) :
    ∀ q : ℕ, 1 < q → q < 16000000 → q ≠ 81 → q ≠ 25 → q ≠ 2401 →
      q ≠ 256 → q ∉ exceptions → primeNormCount K q = 0 := by
  intro q _ hq e₃ e₅ e₇ e₂ hx
  have : IsEmpty (PrimeNormFiber K q) := by
    constructor
    intro P
    let v := P.1.under (𝓞 E₀)
    let Q : PrimeFiber E₀ K v := ⟨P.1,rfl⟩
    have hl : v.asIdeal.absNorm < 16000000 :=
      (primeFiber_norm_le E₀ K v Q).trans_lt (P.2.symm ▸ hq)
    have hn : primeNormCount E₀ v.asIdeal.absNorm ≠ 0 := by
      have : Nonempty (PrimeNormFiber E₀ v.asIdeal.absNorm) := ⟨v,rfl⟩
      exact Nat.card_pos.ne'
    have hm : (v.asIdeal.absNorm.minFac : 𝓞 K) ∈ P.1.asIdeal := by
      have hv := primeNormFiber_minFac_mem E₀
        (⟨v,rfl⟩ : PrimeNormFiber E₀ v.asIdeal.absNorm)
      change algebraMap (𝓞 E₀) (𝓞 K) (v.asIdeal.absNorm.minFac : 𝓞 E₀) ∈ P.1.asIdeal at hv
      rwa [map_natCast] at hv
    apply hn
    apply h₀ _ (primeIdeal_absNorm_gt_one E₀ v) hl
    · intro e
      rw [e,Nat.cast_ofNat] at hm
      exact e₂ (P.2.symm.trans (h.two_norm D P.1 hm))
    · intro e
      rw [e,Nat.cast_ofNat] at hm
      exact e₃ (P.2.symm.trans (h.three_norm D P.1 hm))
    · intro e
      rw [e,Nat.cast_ofNat] at hm
      exact e₅ (P.2.symm.trans (h.five_norm D P.1 hm))
    · intro e
      rw [e,Nat.cast_ofNat] at hm
      exact e₇ (P.2.symm.trans (h.seven_norm D P.1 hm))
    · exact away_of_pow (P.2.symm.trans (norm_fiber Q)) (Q.1.asIdeal.inertiaDeg_pos (𝓞 E₀)) hq hx
  simp [primeNormCount]

end Profile
end UnitDistance.MixedTower.Selective.Arithmetic
