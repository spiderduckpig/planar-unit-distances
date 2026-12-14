module

public import UnitDistance.Octic.Arithmetic.Frobenius
public import UnitDistance.Octic.Analytic.TowerEuler

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# Restricting an arithmetic Frobenius to a normal subextension
-/

noncomputable section
open NumberField IsDedekindDomain
namespace UnitDistance.Octic.Frobenius
open NumberFieldAnalysis

variable (B N K : Type*) [Field B] [NumberField B] [Field N] [NumberField N]
  [Field K] [NumberField K] [Algebra B N] [Algebra B K] [Algebra N K] [IsScalarTower B N K]

def down (p : HeightOneSpectrum (𝓞 B)) (P : PrimeFiber B K p) : PrimeFiber B N p :=
  ⟨P.1.under (𝓞 N),(Credit.under_under B N K P.1).trans P.2⟩

variable [IsGalois B N] [IsGalois B K]

theorem restrict (p : HeightOneSpectrum (𝓞 B)) (P : PrimeFiber B K p)
    (σ : Gal(K/B)) (hs : IsArithFrobAt (𝓞 B) σ P.1.asIdeal) :
    IsArithFrobAt (𝓞 B) (σ.restrictNormal N) (down B N K p P).1.asIdeal := by
  intro a
  change algebraMap (𝓞 N) (𝓞 K) ((σ.restrictNormal N) • a -
    a ^ Nat.card (𝓞 B ⧸ (P.1.asIdeal.under (𝓞 N)).under (𝓞 B))) ∈ P.1.asIdeal
  have hm : algebraMap (𝓞 N) (𝓞 K) ((σ.restrictNormal N) • a) =
      σ • (algebraMap (𝓞 N) (𝓞 K) a) :=
    Subtype.ext (AlgEquiv.restrictNormal_commutes σ N a)
  rw [map_sub,map_pow,hm,Ideal.under_under (A := 𝓞 B) (B := 𝓞 N)]
  exact hs _

theorem descends (p : HeightOneSpectrum (𝓞 B))
    (he : p.asIdeal.ramificationIdxIn (𝓞 K) = 1) :
    p.asIdeal.ramificationIdxIn (𝓞 N) = 1 := by
  let P := place B K p
  let Q := down B N K p P
  have := p.isPrime
  have := P.1.isPrime
  have := Q.1.isPrime
  have := primeFiber_liesOver B K p P
  have := primeFiber_liesOver B N p Q
  have : P.1.asIdeal.LiesOver Q.1.asIdeal := ⟨rfl⟩
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal P.1.asIdeal Gal(K/B),
    Ideal.ramificationIdx_tower Q.1.asIdeal P.1.asIdeal] at he
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx p.asIdeal Q.1.asIdeal Gal(N/B)]
  exact Nat.eq_one_of_mul_eq_one_right he

theorem order_restriction (p : HeightOneSpectrum (𝓞 B))
    (he : p.asIdeal.ramificationIdxIn (𝓞 K) = 1) :
    orderOf ((atPlace B K p).restrictNormal N) = p.asIdeal.inertiaDegIn (𝓞 N) :=
  order B N p (down B N K p (place B K p)) _ (restrict B N K p (place B K p) _ (atPlace_spec B K p)) (descends B N K p he)

end UnitDistance.Octic.Frobenius
