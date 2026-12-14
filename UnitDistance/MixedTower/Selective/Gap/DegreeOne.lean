module

public import UnitDistance.MixedTower.Sieve.Local
public import UnitDistance.MixedTower.Selective.Gap.Tables

@[expose] public section
set_option maxHeartbeats 1300000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Detecting the remaining degree-one candidates below sixteen million
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Data
open NumberField Sieve

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem degree_one_gap (w : Place B) (hw : w ∉ S B)
    {p : ℕ} (hp : p.Prime) (hl : 7 < p) (hb : p < 16000000) (hne : p ∉ Selective.exceptions) (hn : w.asIdeal.absNorm = p) :
    D.χ (Interface.restrict w (Seven.frob w)) ≠ 1 := by
  classical
  intro hz
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype (𝓞 B ⧸ w.asIdeal) := Fintype.ofFinite _
  have hc : Fintype.card (𝓞 B ⧸ w.asIdeal) = p := by
    rwa [Fintype.card_eq_nat_card,← Submodule.cardQuot_apply,← Ideal.absNorm_apply]
  let e := (ZMod.ringEquivOfPrime (𝓞 B ⧸ w.asIdeal) hp hc).symm
  let f := e.toRingHom.comp (Ideal.Quotient.mk w.asIdeal)
  have hf (x : 𝓞 B) : f x = 0 ↔ x ∈ w.asIdeal := by
    change e (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective,Ideal.Quotient.eq_zero_iff_mem]
  have hs : Function.Surjective f :=
    show Function.Surjective (e ∘ Ideal.Quotient.mk w.asIdeal) from
      e.surjective.comp Ideal.Quotient.mk_surjective
  have he : Fintype.card (ZMod p) = w.asIdeal.absNorm := (ZMod.card _).trans hn.symm
  have sd (x : 𝓞 B) (hd : x ∣ 30) : IsSquare (f x) := by
    by_cases hx : f x = 0
    · rw [hx]
      exact ⟨0,(zero_mul _).symm⟩
    apply (Seven.comp_square_iff w f hf hs (by rw [ringChar.eq (ZMod p) p]; omega)
      he x hx).mp
    exact D.isSquare_of_dvd (D.frob_squares w hw hz) x 1 (by rwa [pow_one])
  have h := D.frameO.map f
  apply Selective.Gap.exclude_prime p hp hl hb hne
  refine ⟨⟨f D.iO,by rw [← sq,h.i_sq]⟩,?_,?_,?_,?_,?_⟩
  · simpa only [map_neg,map_ofNat] using sd (-2) ⟨-15,by norm_num⟩
  · simpa only [map_neg,map_ofNat] using sd 3 ⟨10,by norm_num⟩
  · simpa only [map_neg,map_ofNat] using sd 5 ⟨6,by norm_num⟩
  · intro r hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hr.trans h.r_sq.symm) with h1 | h1
    · exact ⟨f D.uO,by rw [← sq,h.u_sq,h1]⟩
    · exact ⟨f D.vO,by rw [← sq,h.v_sq,h1,mul_neg,sub_eq_add_neg]⟩
  · intro i r u v h1 k
    exact D.frob_frame w hw hz (p := p) (by omega) f hf hs he h1 k

end UnitDistance.MixedTower.Base.Data
