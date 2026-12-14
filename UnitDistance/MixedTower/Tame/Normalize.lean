module

public import UnitDistance.MixedTower.Tame.Compact
public import UnitDistance.MixedTower.Relations.Heisenberg

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Normalize the Frobenius letter on the elementary quotient

The Artin symbols may use a different Frobenius convention. We match
their two quadratic characters without changing the power in the
arithmetic tame relation.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open Relations
abbrev Bit := Multiplicative (ZMod 2)
abbrev onBit : Bit := Multiplicative.ofAdd 1

theorem bit_two : IsPGroup 2 Bit :=
  IsPGroup.of_card (n := 1) (by change Nat.card (ZMod 2) = _; rw [Nat.card_zmod,pow_one])

theorem cases_bit : ∀ b : Bit, b = 1 ∨ b = onBit := by decide +kernel

variable {A : Type} [Group A] [TopologicalSpace A] {q : ℕ} {t f : A}

theorem Pair.shift (h : Pair q t f) : Pair q t (t*f) := by
  intro T
  let m := T.ρ.toMonoidHom
  have hr : m f * m t = m t^q * m f := (h T).1
  constructor
  · change m (t*f) * m t = m t^q * m (t*f)
    rw [map_mul,mul_assoc,hr,← mul_assoc,(Commute.self_pow (m t) q).eq,mul_assoc]
  · intro a
    let P := Subgroup.closure ({m t,m (t*f)} : Set T.G)
    have ht : m t ∈ P := Subgroup.subset_closure (by simp)
    have hu : m (t*f) ∈ P := Subgroup.subset_closure (by simp)
    have hf : m f ∈ P := by
      simpa only [map_mul, inv_mul_cancel_left] using P.mul_mem (P.inv_mem ht) hu
    have he : Subgroup.closure ({m t,m f} : Set T.G) ≤ P := by
      apply (Subgroup.closure_le _).mpr
      rintro _ (rfl|rfl)
      · exact ht
      · exact hf
    exact he ((h T).2 a)

theorem Pair.ext (h : Pair q t f) {α β : A →ₜ* Bit}
    (ht : α t = β t) (hf : α f = β f) : α = β := by
  apply h.generates.ext bit_two
  intro i
  fin_cases i
  · exact ht
  · exact hf

theorem Pair.normalize (h : Pair q t f) (α β : A →ₜ* Bit) (ht : α t = 1)
    {s g : A} (hs : α s = 1) (hg : α g = onBit) (hs' : β s = onBit) :
    ∃ u, Pair q t u ∧ β t = onBit ∧ β u = 1 ∧ α u = onBit := by
  have hf : α f = onBit := by
    rcases cases_bit (α f) with he | he
    · have e : α = 1 := h.ext ht he
      rw [e] at hg
      exact False.elim ((by decide +kernel : (1 : Bit) ≠ onBit) hg)
    exact he
  have hb : β t = onBit := by
    rcases cases_bit (β t) with he | he
    · rcases cases_bit (β f) with e | e
      · have e' : β = 1 := h.ext he e
        rw [e'] at hs'
        exact False.elim ((by decide +kernel : (1 : Bit) ≠ onBit) hs')
      · have e' : β = α := h.ext (he.trans ht.symm) (e.trans hf.symm)
        rw [e',hs] at hs'
        exact False.elim ((by decide +kernel : (1 : Bit) ≠ onBit) hs')
    exact he
  rcases cases_bit (β f) with e | e
  · exact ⟨f,h,hb,e,hf⟩
  · refine ⟨t*f,h.shift,hb,?_,?_⟩
    · rw [map_mul,hb,e]
      decide +kernel
    · rw [map_mul,ht,hf,one_mul]

theorem Pair.compare (h : Pair q t f) (α β : A →ₜ* Bit)
    (ht : α t = 1) (hf : α f = onBit) (ht' : β t = onBit) (hf' : β f = 1)
    (χ : A →ₜ* Bit) {x y : A} (hu : α x = α y) (hv : β x = β y) :
    χ x = χ y := by
  rcases cases_bit (χ t) with h₀ | h₀ <;> rcases cases_bit (χ f) with h₁ | h₁
  · rw [show χ = 1 from h.ext h₀ h₁]
    rfl
  · rw [show χ = α from h.ext (h₀.trans ht.symm) (h₁.trans hf.symm),hu]
  · rw [show χ = β from h.ext (h₀.trans ht'.symm) (h₁.trans hf'.symm),hv]
  · have he : χ = α * β := h.ext (by simp [ht,ht',h₀]) (by simp [hf,hf',h₁])
    simp only [he,ContinuousMonoidHom.mul_apply,hu,hv]

end UnitDistance.MixedTower.Tame
