module

public import UnitDistance.MixedTower.Layers.Unramified

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

namespace Adjoined

variable [IsGalois B K]

/-- Away from the support the whole local degree comes from the residue field. -/
theorem norm_eq (s : Splitting B K) (j : K →ₐ[B] AlgebraicClosure B)
    (v : Place B) (hv : v ∉ Base.S B) (P : PrimeFiber B K v) :
    P.1.asIdeal.absNorm =
      v.asIdeal.absNorm ^ Nat.card Gal(field v j / v.adicCompletion B) := by
  let w : Above K v := chosenFinitePlaceExtension v
  have he := (orders v j w).1.symm.trans (Localization.ef v w P)
  rw [s.away v hv P,one_mul] at he
  rw [he,norm_fiber P]

/-- A prime outside the allowed census must already have norm at least one million. -/
theorem small (D : Base.Data B) (s : Splitting B K) (j : K →ₐ[B] AlgebraicClosure B)
    (h : ∀ v : Place B, v ∉ Base.S B → ∀ p d : ℕ, p.Prime → 7 < p → 0 < d →
      v.asIdeal.absNorm = p^d → 3500000 ≤ (p^d)^Nat.card Gal(field v j / v.adicCompletion B))
    (v : Place B) (P : PrimeFiber B K v) (hl : P.1.asIdeal.absNorm < 3500000) :
    P.1.asIdeal.absNorm = 81 ∨ P.1.asIdeal.absNorm = 25 ∨
    P.1.asIdeal.absNorm = 2401 ∨ P.1.asIdeal.absNorm = 256 := by
  by_cases hv : v ∈ Base.S B
  · rcases (D.mem_S_iff v).mp hv with hv|hv|hv
    · obtain ⟨i,rfl⟩ := covers s.dy s.injective s.norm D.count_two v hv
      right; right; right
      rw [norm_fiber P, (s.two i P).2, hv]
      decide
    · left
      rw [norm_fiber P, (s.tame v (.inr hv) P).2, hv]
      decide
    · right; left
      rw [norm_fiber P, (s.tame v (.inl hv) P).2, hv]
      decide
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  obtain ⟨p,d,hd,hpm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  by_cases hs : p = 7
  · subst p
    right; right; left
    have he : v.asIdeal.absNorm = 49 := (D.norm_at hp D.type_seven v).mp hpm
    rw [norm_fiber P,s.seven v he P,he]
    decide
  have hp7 : 7 < p := by
    by_contra! hle
    have h2 := hp.two_le
    apply hv
    rw [D.mem_S_iff]
    interval_cases p
    · exact .inl ((D.norm_at hp D.type_two v).mp hpm)
    · exact .inr (.inl ((D.norm_at hp D.type_three v).mp hpm))
    · exact absurd hp (by decide)
    · exact .inr (.inr ((D.norm_at hp D.type_five v).mp hpm))
    · exact absurd hp (by decide)
    · exact absurd rfl hs
  rw [norm_eq s j v hv P, hn] at hl
  exact absurd hl (not_lt.mpr (h v hv p d hp hp7 hd hn))

theorem sparse_million (D : Base.Data B) (s : Splitting B K) (j : K →ₐ[B] AlgebraicClosure B)
    (h : ∀ v : Place B, v ∉ Base.S B → ∀ p d : ℕ, p.Prime → 7 < p → 0 < d →
      v.asIdeal.absNorm = p^d → 3500000 ≤ (p^d)^Nat.card Gal(field v j / v.adicCompletion B)) :
    ∀ q : ℕ, 1 < q → q < 3500000 → q ≠ 81 → q ≠ 25 → q ≠ 2401 →
      q ≠ 256 → primeNormCount K q = 0 := by
  intro q hq₁ hq e₁ e₂ e₃ e₄
  have : IsEmpty (PrimeNormFiber K q) := by
    constructor
    intro P
    let v := P.1.under (𝓞 B)
    let Q : PrimeFiber B K v := ⟨P.1,rfl⟩
    have he : Q.1.asIdeal.absNorm = q := P.2
    have hc := small D s j h v Q (by rw [he]; omega)
    rw [he] at hc
    exact hc.elim e₁ (fun h => h.elim e₂ (fun h => h.elim e₃ e₄))
  simp [primeNormCount]

theorem sparse (D : Base.Data B) (s : Splitting B K) (j : K →ₐ[B] AlgebraicClosure B)
    (h : ∀ v : Place B, v ∉ Base.S B → ∀ p d : ℕ, p.Prime → 7 < p → 0 < d →
      v.asIdeal.absNorm = p^d → 3500000 ≤ (p^d)^Nat.card Gal(field v j / v.adicCompletion B)) :
    Sparse K := by
  intro q hq₁ hq e₁ e₂ e₃ e₄
  exact sparse_million D s j h q hq₁ (by omega) e₁ e₂ e₃ e₄

end Adjoined
end UnitDistance.MixedTower.Layers
