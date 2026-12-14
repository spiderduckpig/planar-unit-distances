module

public import UnitDistance.MixedTower.Selective.Depth.Attachment
public import Mathlib.GroupTheory.Index

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A lower bound for primes fixed by some nonidentity element

The translated orbit of a subgroup supplies the required primes.
The two indices of its intersection with the decomposition group
control the proportion. Centrality of the chosen element is unnecessary.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis Layers
open scoped Pointwise Classical

theorem index_bound {G : Type} [Group G] [Finite G] (U L : Subgroup G) {n : ℕ}
    (h : U.index ≤ n * (U.subgroupOf L).index) :
    L.index ≤ n * (L.subgroupOf U).index := by
  have hp : 0 < (U.subgroupOf L).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  apply Nat.le_of_mul_le_mul_left _ hp
  change U.relIndex L * L.index ≤ U.relIndex L * (n * L.relIndex U)
  calc
    _ = (U ⊓ L).index := by rw [← U.inf_relIndex_right L,Subgroup.relIndex_mul_index inf_le_right]
    _ = L.relIndex U * U.index := by
      rw [← U.inf_relIndex_left L,Subgroup.relIndex_mul_index inf_le_left]
    _ ≤ L.relIndex U * (n * U.relIndex L) := Nat.mul_le_mul_left _ h
    _ = _ := by ac_rfl

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Algebra B K] [IsGalois B K] {v : Place B}

theorem exists_smul (P Q : PrimeFiber B K v) :
    ∃ g : Gal(K/B), Q.1.asIdeal = g • P.1.asIdeal := by
  have := primeFiber_liesOver B K v P
  have := primeFiber_liesOver B K v Q
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have := P.1.isPrime
  have := Q.1.isPrime
  obtain ⟨τ,hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal P.1.asIdeal Q.1.asIdeal Gal(K/B)
  exact ⟨τ,hτ.symm⟩

theorem card_le_index (P : PrimeFiber B K v) :
    Fintype.card (PrimeFiber B K v) ≤ (MulAction.stabilizer Gal(K/B) P.1.asIdeal).index := by
  let f : PrimeFiber B K v → MulAction.orbit Gal(K/B) P.1.asIdeal := fun Q =>
    ⟨Q.1.asIdeal,by obtain ⟨g,hg⟩ := exists_smul P Q; exact ⟨g,hg.symm⟩⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext
    (HeightOneSpectrum.ext (congrArg Subtype.val h))
  rw [MulAction.index_stabilizer,← Nat.card_coe_set_eq,← Nat.card_eq_fintype_card]
  let : Finite (MulAction.orbit Gal(K/B) P.1.asIdeal) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer Gal(K/B) P.1.asIdeal).symm
  exact Nat.card_le_card_of_injective f hf

theorem proportion (P : PrimeFiber B K v) (U M : Subgroup Gal(K/B)) [U.Normal]
    (r z : Gal(K/B)) (hz : z ∈ MulAction.stabilizer Gal(K/B) P.1.asIdeal)
    (hne : z ≠ 1) (hu : ∀ u ∈ U, u * (r*z*r⁻¹) * u⁻¹ ∈ M)
    (hi : U.index ≤ 64 * (U.subgroupOf (MulAction.stabilizer Gal(K/B) P.1.asIdeal)).index) :
    Fintype.card (PrimeFiber B K v) ≤ 64 *
      (Finset.univ.filter (fun Q : PrimeFiber B K v =>
        ∃ τ ∈ M, τ • Q.1.asIdeal = Q.1.asIdeal ∧ τ ≠ 1)).card := by
  let T := Finset.univ.filter (fun Q : PrimeFiber B K v =>
    ∃ τ ∈ M, τ • Q.1.asIdeal = Q.1.asIdeal ∧ τ ≠ 1)
  refine (card_le_index P).trans ((index_bound _ _ hi).trans (Nat.mul_le_mul_left _ ?_))
  change (MulAction.stabilizer U P.1.asIdeal).index ≤ T.card
  have good (x : MulAction.orbit U P.1.asIdeal) :
      ∃ Q : ↥T, Q.val.1.asIdeal = r • x.val := by
    obtain ⟨u,he⟩ := x.property
    change u.val • P.1.asIdeal = x.val at he
    let g := r * u.val
    obtain ⟨Q,hQ⟩ := conjugate_prime P g
    have hm : g*z*g⁻¹ ∈ M := by
      have h := hu (r*u.val*r⁻¹) (Subgroup.Normal.conj_mem ‹U.Normal› _ u.property _)
      rwa [show r*u.val*r⁻¹*(r*z*r⁻¹)*(r*u.val*r⁻¹)⁻¹ = g*z*g⁻¹ from by unfold g; group] at h
    have hn : g*z*g⁻¹ ≠ 1 := (map_ne_one_iff (MulAut.conj g) (MulAut.conj g).injective).mpr hne
    have hf : z • P.1.asIdeal = P.1.asIdeal := hz
    refine ⟨⟨Q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,g*z*g⁻¹,hm,?_,hn⟩⟩,?_⟩
    · rw [hQ,mul_smul,inv_smul_smul,mul_smul,hf]
    · exact hQ.trans ((mul_smul r u.val _).trans (congrArg (r • ·) he))
  choose f hf using good
  have hf' : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    have he : r • x.val = r • y.val := by rw [← hf,← hf,h]
    simpa only [inv_smul_smul] using congrArg (r⁻¹ • ·) he
  rw [MulAction.index_stabilizer,← Nat.card_coe_set_eq]
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective f hf'

end UnitDistance.MixedTower.Selective.Depth

