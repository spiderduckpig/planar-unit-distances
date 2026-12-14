module

public import UnitDistance.MixedTower.Layers.Counts
public import UnitDistance.MixedTower.Selective.Gap.Exceptions
public import UnitDistance.MixedTower.Base.SmallIdeals
public import UnitDistance.Octic.Arithmetic.Restriction

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Restriction of decomposition elements to an auxiliary normal subfield
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical Pointwise
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

open IntermediateField

omit [NumberField B] [NumberField K] [NumberField E] in
theorem restrict_stabilizes [IsGalois B K] {P : Place E} {g : Gal(E/B)}
    (hg : g • P.asIdeal = P.asIdeal) :
    g.restrictNormal K • (P.under (𝓞 K)).asIdeal = (P.under (𝓞 K)).asIdeal := by
  let r : Gal(E/B) →* Gal(K/B) := AlgEquiv.restrictNormalHom K
  change r g • (P.under (𝓞 K)).asIdeal = _
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,← map_inv]
  change algebraMap (𝓞 K) (𝓞 E) ((r g⁻¹) • x) ∈ P.asIdeal ↔
    algebraMap (𝓞 K) (𝓞 E) x ∈ P.asIdeal
  have hm : algebraMap (𝓞 K) (𝓞 E) ((r g⁻¹) • x) =
      g⁻¹ • algebraMap (𝓞 K) (𝓞 E) x :=
    Subtype.ext (AlgEquiv.restrictNormal_commutes _ K x)
  rw [hm,← Ideal.mem_pointwise_smul_iff_inv_smul_mem,hg]

theorem order_restrict_dvd [IsGalois B E] [IsGalois B K]
    (s : Splitting B E) (v : Place B) (hv : v ∉ Base.S B) (P : PrimeFiber B E v)
    (g : Gal(E/B)) (hg : g • P.1.asIdeal = P.1.asIdeal) :
    orderOf (g.restrictNormal K) ∣ v.asIdeal.inertiaDegIn (𝓞 K) := by
  let Q := Octic.Frobenius.down B K E v P
  have := primeFiber_liesOver B E v P
  have := primeFiber_liesOver B K v Q
  have := v.isMaximal
  have := Q.1.isMaximal
  have he : v.asIdeal.ramificationIdxIn (𝓞 E) = 1 := by
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.1.asIdeal Gal(E/B)]
    exact s.away v hv P
  have ht : g.restrictNormal K ∈ MulAction.stabilizer Gal(K/B) Q.1.asIdeal :=
    MulAction.mem_stabilizer_iff.mpr (restrict_stabilizes (P := P.1) hg)
  have h := (MulAction.stabilizer Gal(K/B) Q.1.asIdeal).orderOf_dvd_natCard ht
  rwa [Ideal.card_stabilizer_eq (G := Gal(K/B)) v.asIdeal Q.1.asIdeal,
    Octic.Frobenius.descends B K E v he,one_mul] at h

theorem away_of_pow {q n f : ℕ} (he : q = n^f) (hf : 0 < f) (hl : q < 16000000)
    (h : q ∉ exceptions) : n ∉ exceptions := by
  intro hn
  have hm := (exceptions_floor _ hn).1
  rcases (show f = 1 ∨ 2 ≤ f by omega) with rfl|hf'
  · rw [pow_one] at he
    exact h (he.symm ▸ hn)
  have hp : 3500000^2 ≤ n^f :=
    (Nat.pow_le_pow_left hm _).trans (Nat.pow_le_pow_right (by omega) hf')
  omega

theorem norm_floor (D : Base.Data B) (v : Place B) (hv : v ∉ Base.S B)
    (h7 : v.asIdeal.absNorm.minFac ≠ 7) :
    64 ≤ v.asIdeal.absNorm := by
  by_contra! h
  have ht := D.small_candidate v.asIdeal v.ne_bot hv (by omega)
  have hh := Base.census ⟨v.asIdeal.absNorm,by omega⟩ ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
  have h49 : v.asIdeal.absNorm ≠ 49 := fun e => h7 (by rw [e]; decide +kernel)
  omega

theorem order_floor {G H : Type} [Group G] [Group H] (hG : IsPGroup 2 G)
    (r : G →* H) (g : G) {q f : ℕ} (hq : 64 ≤ q)
    (hdiv : orderOf (r g) ∣ f) (hf : 0 < f)
    (h1 : q < 16000000 → r g ≠ 1) (h2 : q^2 < 16000000 → r (g^2) ≠ 1) :
    16000000 ≤ q^f := by
  have hpos : 0 < q := by omega
  by_contra! hl
  have h₁ := h1 ((Nat.le_self_pow hf.ne' q).trans_lt hl)
  have hf2 : 2 ≤ f := by
    by_contra! he
    rw [show f = 1 by omega] at hdiv
    exact h₁ (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdiv))
  have h₂ := h2 ((Nat.pow_le_pow_right hpos hf2).trans_lt hl)
  obtain ⟨k,hk⟩ := hG.exists_orderOf_dvd_pow g
  obtain ⟨d,_,hd⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp
    ((orderOf_map_dvd r g).trans hk)
  have hd2 : 2 ≤ d := by
    by_contra! he
    apply h₂
    rw [map_pow,← orderOf_dvd_iff_pow_eq_one,hd]
    interval_cases d <;> decide
  have hf4 : 4 ≤ f := by
    rw [hd] at hdiv
    exact (show 2^2 ≤ 2^d from Nat.pow_le_pow_right (by decide : 0 < 2) hd2).trans (Nat.le_of_dvd hf hdiv)
  exact (not_le_of_gt hl) ((by decide : 16000000 ≤ 64^4).trans
    ((Nat.pow_le_pow_left hq _).trans (Nat.pow_le_pow_right hpos hf4)))

theorem sparse_fixedField [IsGalois B E] (D : Base.Data B) (s : Splitting B E)
    (hG : IsPGroup 2 Gal(E/B)) (W : Subgroup Gal(E/B)) [W.Normal]
    (h : ∀ v : Place B, v ∉ Base.S B → ∀ p d : ℕ, p.Prime → 7 < p → 0 < d →
      v.asIdeal.absNorm = p^d → ∃ P : PrimeFiber B E v, ∃ g : Gal(E/B),
      g • P.1.asIdeal = P.1.asIdeal ∧ (p^d < 16000000 → p^d ∉ exceptions → g ∉ W) ∧
        ((p^d)^2 < 16000000 → g^2 ∉ W)) :
    ∀ q : ℕ, 1 < q → q < 16000000 → q.minFac ≠ 2 → q.minFac ≠ 3 →
      q.minFac ≠ 5 → q.minFac ≠ 7 → q ∉ exceptions → primeNormCount (fixedField W) q = 0 := by
  intro q _ hq e₂ e₃ e₅ e₇ hx
  let L := fixedField W
  let r : Gal(E/B) →* Gal(L/B) := AlgEquiv.restrictNormalHom L
  have hk : r.ker = W := L.restrictNormalHom_ker.trans (fixingSubgroup_fixedField W)
  have : IsEmpty (PrimeNormFiber L q) := by
    constructor
    intro Q
    let v := Q.1.under (𝓞 B)
    let R : PrimeFiber B L v := ⟨Q.1,rfl⟩
    have := v.isMaximal
    have := primeFiber_liesOver B L v R
    obtain ⟨p,d,hd,hpm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
    have hf : 0 < R.1.asIdeal.inertiaDeg (𝓞 B) := R.1.asIdeal.inertiaDeg_pos (𝓞 B)
    have he : q = v.asIdeal.absNorm ^ R.1.asIdeal.inertiaDeg (𝓞 B) :=
      Q.2.symm.trans (norm_fiber R)
    have hmin : q.minFac = p := by
      rw [he,hn,← pow_mul,hp.pow_minFac (Nat.mul_pos hd hf).ne']
    have hp7 : 7 < p := by
      rw [hmin] at e₂ e₃ e₅ e₇
      by_contra! hle
      have h2 := hp.two_le
      interval_cases p <;> first | omega | exact absurd hp (by decide)
    have hv : v ∉ Base.S B := by
      intro hv
      have hm := hp.pow_minFac hd.ne'
      rw [← hn] at hm
      rcases (D.mem_S_iff v).mp hv with hv|hv|hv
      · rw [hv,show Nat.minFac 2 = 2 by decide +kernel] at hm
        omega
      · rw [hv,show Nat.minFac 9 = 3 by decide +kernel] at hm
        omega
      · rw [hv,show Nat.minFac 5 = 5 by decide +kernel] at hm
        omega
    obtain ⟨P,g,hg,h1,h2⟩ := h v hv p d hp hp7 hd hn
    have ho := order_restrict_dvd (K := L) s v hv P g hg
    rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal R.1.asIdeal Gal(L/B)] at ho
    have hw := away_of_pow he hf hq hx
    have hv7 : v.asIdeal.absNorm.minFac ≠ 7 := by rw [hn,hp.pow_minFac hd.ne']; omega
    rw [he] at hq
    apply (not_le_of_gt hq)
    refine order_floor hG r g (norm_floor D v hv hv7) ho hf ?_ ?_
    · intro hl hz
      exact h1 (hn ▸ hl) (by rwa [← hn]) (hk ▸ (show g ∈ r.ker from hz))
    · intro hl hz
      exact h2 (hn ▸ hl) (hk ▸ (show g^2 ∈ r.ker from hz))
  change primeNormCount L q = 0
  simp [primeNormCount]

end UnitDistance.MixedTower.Selective.Arithmetic
