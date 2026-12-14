module

public import UnitDistance.RelativeEuler
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Frobenius

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-!
# Relative Frobenius in a finite Galois extension

The order in the field extension is computed in the residue field when
the prime is unramified. We only impose unramifiedness where needed.
-/

noncomputable section
open NumberField IsDedekindDomain
namespace UnitDistance.Octic.Frobenius
open NumberFieldAnalysis
open scoped Pointwise

variable (B K : Type*) [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

omit [NumberField B] [NumberField K] in
theorem has_place (p : HeightOneSpectrum (𝓞 B)) : Nonempty (PrimeFiber B K p) := by
  have := p.isPrime
  obtain ⟨⟨P,hP,hl⟩⟩ := (inferInstance : Nonempty (p.asIdeal.primesOver (𝓞 K)))
  exact ⟨⟨⟨P,hP,Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P⟩,
    HeightOneSpectrum.ext hl.over.symm⟩⟩

def place (p : HeightOneSpectrum (𝓞 B)) : PrimeFiber B K p :=
  Classical.choice (has_place B K p)

variable [IsGalois B K]

def atPlace (p : HeightOneSpectrum (𝓞 B)) : Gal(K/B) :=
  arithFrobAt (𝓞 B) Gal(K/B) (place B K p).1.asIdeal

theorem atPlace_spec (p : HeightOneSpectrum (𝓞 B)) :
    IsArithFrobAt (𝓞 B) (atPlace B K p) (place B K p).1.asIdeal :=
  IsArithFrobAt.arithFrobAt _ _ _

attribute [local instance] Ideal.Quotient.field in
theorem order (p : HeightOneSpectrum (𝓞 B)) (P : PrimeFiber B K p)
    (σ : Gal(K/B)) (hs : IsArithFrobAt (𝓞 B) σ P.1.asIdeal)
    (he : p.asIdeal.ramificationIdxIn (𝓞 K) = 1) :
    orderOf σ = p.asIdeal.inertiaDegIn (𝓞 K) := by
  have := p.isPrime
  have := P.1.isPrime
  have := primeFiber_liesOver B K p P
  have : p.asIdeal.IsMaximal := p.isPrime.isMaximal p.ne_bot
  have : P.1.asIdeal.IsMaximal := P.1.isPrime.isMaximal P.1.ne_bot
  have hm := hs.mem_stabilizer
  apply Nat.dvd_antisymm
  · have h := (MulAction.stabilizer Gal(K/B) P.1.asIdeal).orderOf_dvd_natCard hm
    rwa [Ideal.card_stabilizer_eq (G := Gal(K/B)) p.asIdeal P.1.asIdeal,he,one_mul] at h
  · rw [Ideal.inertiaDegIn_eq_inertiaDeg p.asIdeal P.1.asIdeal Gal(K/B),
      Ideal.inertiaDeg_eq_of_isMaximal p.asIdeal P.1.asIdeal]
    let _ : Fintype (𝓞 B ⧸ p.asIdeal) := Fintype.ofFinite _
    let g : MulAction.stabilizer Gal(K/B) P.1.asIdeal := ⟨σ,hm⟩
    let r := Ideal.Quotient.stabilizerHom P.1.asIdeal p.asIdeal Gal(K/B)
    have hr : r g =
        FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 B ⧸ p.asIdeal) (𝓞 K ⧸ P.1.asIdeal) := by
      apply AlgEquiv.ext
      intro x
      obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
      have hh := hs a
      rw [← Ideal.Quotient.eq, show P.1.asIdeal.under (𝓞 B) = p.asIdeal from
        congrArg HeightOneSpectrum.asIdeal P.2,Nat.card_eq_fintype_card,map_pow] at hh
      exact hh
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (𝓞 B ⧸ p.asIdeal)
      (𝓞 K ⧸ P.1.asIdeal),← hr]
    exact (orderOf_map_dvd r g).trans (dvd_of_eq (Subgroup.orderOf_coe g).symm)

end UnitDistance.Octic.Frobenius
