module

public import UnitDistance.MixedTower.Base.Sieve.Census

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-!
# Residue degrees and the quartic test
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open UnitDistance.NumberFieldAnalysis NumberField UnitDistance.Sqrt241.Genus Checks

variable {B : Type} [Field B] [NumberField B] {p d : ℕ}

theorem over_of_norm (w : Place B) (hp : p.Prime) (hd : 0 < d)
    (hn : w.asIdeal.absNorm = p^d) : w.asIdeal.LiesOver (rationalPrimeIdeal p) := by
  apply lies_over hp
  simpa only [hp.pow_minFac hd.ne'] using primeNormFiber_minFac_mem B ⟨w,hn⟩

namespace Data
variable (D : Data B)

theorem twice_of_fix {σ : Gal(B/ℚ)} {x : B} (h : σ (x^2) = x^2) : (σ^2) x = x := by
  rw [map_pow] at h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> simp [sq,h]

include D

theorem aut_pow_four (σ : Gal(B/ℚ)) : σ^4 = 1 := by
  rw [show (4:ℕ) = 2*2 by decide,pow_mul]
  apply D.ext_z
  · have hi := twice_of_fix (σ := σ) (x := D.i) (by rw [D.i_sq,map_neg,map_one])
    rw [sq (σ^2),AlgEquiv.mul_apply,hi]
    exact hi
  · apply twice_of_fix
    apply twice_of_fix
    rw [← pow_mul,show 2*2 = 4 by decide,D.z_four,map_neg,map_ofNat]

theorem degree_cases (w : Place B) (hp : p.Prime) (hd : 1 < d)
    (hn : w.asIdeal.absNorm = p^d) : d = 2 ∨ d = 4 := by
  have := D.galois
  have : Fact p.Prime := ⟨hp⟩
  have := over_of_norm w hp (by omega) hn
  have hf : (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) = d := by
    rw [← Ideal.pow_inertiaDeg p w.asIdeal,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) w.asIdeal Gal(B/ℚ)] at hn
    exact Nat.pow_right_injective hp.two_le hn
  have hh := inertiaDegIn_dvd_of_stab_pow (p := p) w.asIdeal 4 (fun σ _ => D.aut_pow_four σ)
  rw [hf] at hh
  have hle := Nat.le_of_dvd (by decide) hh
  interval_cases d <;> first | decide | exact absurd hh (by decide)

theorem exclude_quartic (w : Place B) (hp : p.Prime) (h7 : 7 < p)
    (hn : w.asIdeal.absNorm = p^4) (hs : p ∈ strongPrimes) : False := by
  have := D.galois
  have : Fact p.Prime := ⟨hp⟩
  have := over_of_norm w hp (by decide) hn
  let y := if p = 11 ∨ p = 43 ∨ p = 59 then D.rO else D.zO^2
  let t : ℤ := if p = 11 ∨ p = 43 ∨ p = 59 then 15 else -15
  have hy : y^2 = t := by
    unfold y t
    split
    · simp [D.rO_sq]
    · rw [← pow_mul,show 2*2 = 4 by decide,D.zO_four]
      simp
  obtain ⟨m,hm⟩ : ∃ m : ℤ, (p : ℤ) ∣ t-m^2 := by
    unfold t
    simp only [strongPrimes,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨2,by decide⟩
    · exact ⟨6,by decide⟩
    · exact ⟨2,by decide⟩
    · exact ⟨10,by decide⟩
    · exact ⟨4,by decide⟩
    · exact ⟨12,by decide⟩
    · exact ⟨19,by decide⟩
    · exact ⟨12,by decide⟩
    · exact ⟨29,by decide⟩
    · exact ⟨30,by decide⟩
  have hmem : (y - (m:𝓞 B)) * (y - ((-m:ℤ) : 𝓞 B)) ∈ w.asIdeal := by
    have h := (intCast_mem_iff (p := p) w.asIdeal _).mpr hm
    push_cast at h ⊢
    convert h using 1
    linear_combination hy
  have hf : (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) = 4 := by
    rw [← Ideal.pow_inertiaDeg p w.asIdeal,
      ← Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) w.asIdeal Gal(B/ℚ)] at hn
    exact Nat.pow_right_injective hp.two_le hn
  suffices (rationalPrimeIdeal p).inertiaDegIn (𝓞 B) ∣ 2 by
    rw [hf] at this
    exact (by decide : ¬ 4 ∣ 2) this
  apply inertiaDegIn_dvd_of_stab_pow (p := p) w.asIdeal
  intro σ hσ
  have hh : σ (y : B) = y := by
    let f := Ideal.Quotient.mk w.asIdeal
    have := residue_char (p := p) w.asIdeal
    have h2 : (2 : 𝓞 B ⧸ w.asIdeal) ≠ 0 := by
      exact_mod_cast small_nonzero (R := 𝓞 B ⧸ w.asIdeal) (p := p) (m := 2) (by decide) (by omega)
    have h0 : f y ≠ 0 := by
      obtain ⟨hi,hr,_⟩ := frame_nonzero (p := p) (by omega) (D.frameO.map f)
      unfold y
      split
      · exact hr
      · rw [D.zO_sq,map_mul,map_neg]
        exact mul_ne_zero (neg_ne_zero.mpr hi) hr
    have hx := fixed_of_split w.asIdeal hσ _ _ _ hmem
    have hz := eq_of_residue_sq f h2 (by rw [← map_pow,hy,map_intCast]) hx h0
    exact congrArg (fun x : 𝓞 B => (x : B)) hz
  have hi := twice_of_fix (σ := σ) (x := D.i) (by rw [D.i_sq,map_neg,map_one])
  unfold y at hh
  split at hh
  · change σ D.r = D.r at hh
    apply D.ext_aut hi
    apply twice_of_fix
    rw [D.u_sq,map_add,map_mul,map_ofNat,map_ofNat,hh]
  · apply D.ext_z hi
    apply twice_of_fix
    simpa using hh

theorem fits_gap (w : Place B) (hw : w ∉ S B) (hp : p.Prime) (h7 : 7 < p)
    (hd : 0 < d) (hn : w.asIdeal.absNorm = p^d) (hl : p^d < 16000000) :
    Fits p (p^d) := by
  let P := w.asIdeal
  have hP := w.isPrime
  have := D.galois
  have : Fact p.Prime := ⟨hp⟩
  have : P.LiesOver (rationalPrimeIdeal p) := over_of_norm w hp hd hn
  have h : (30 : 𝓞 B) ∉ P := hw
  have he : P.absNorm = p^d := hn
  have frob (x : 𝓞 B) : x^P.absNorm - x ∈ P := by
    have hq := pow_prime_pow_sub_mem (p := p) P x 1
    rwa [mul_one,Ideal.inertiaDegIn_eq_inertiaDeg (rationalPrimeIdeal p) P Gal(B/ℚ),
      Ideal.pow_inertiaDeg] at hq
  have hq1 : P.absNorm % 4 = 1 := by
    have ho : Odd P.absNorm := he.symm ▸ (hp.odd_of_ne_two (by omega)).pow
    obtain ⟨m,hm⟩ := ho
    by_contra hne
    have he' : D.iO^P.absNorm = -D.iO := by
      rw [show P.absNorm = 2*(2*(P.absNorm/4)+1)+1 by omega,pow_succ,pow_mul,D.iO_sq,
        pow_succ,pow_mul]
      norm_num
    have hmem := frob D.iO
    rw [he'] at hmem
    have hx : (2 : 𝓞 B) = D.iO*(-D.iO-D.iO) := by linear_combination 2 * D.iO_sq
    apply h
    rw [show (30 : 𝓞 B) = 15*2 by norm_num,hx]
    exact P.mul_mem_left _ (P.mul_mem_left _ hmem)
  have hlast : (p : ℤ) ∣ (-15 : ℤ)^((P.absNorm-1)/4)-1 := by
    have hx := frob D.zO
    have he' : D.zO^P.absNorm = (-15)^((P.absNorm-1)/4) * D.zO := calc
      _ = D.zO^(4*((P.absNorm-1)/4)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ,pow_mul,D.zO_four]
    rw [he',← sub_one_mul] at hx
    rcases hP.mem_or_mem hx with e|e
    · apply (intCast_mem_iff (p := p) P _).mp
      simpa using e
    · exfalso
      apply h
      rw [show (30 : 𝓞 B) = -2 * D.zO^4 by rw [D.zO_four]; ring]
      exact P.mul_mem_left _ (P.pow_mem_of_mem e 4 (by decide))
  rw [← he] at hl ⊢
  refine ⟨hq1,?_⟩
  rw [power_eq _ _ _ (by norm_num; omega)]
  have hz := (CharP.intCast_eq_zero_iff (ZMod p) p _).mpr hlast
  simpa [sub_eq_zero] using hz

theorem fits (w : Place B) (hw : w ∉ S B) (hp : p.Prime) (h7 : 7 < p)
    (hd : 0 < d) (hn : w.asIdeal.absNorm = p^d) (hl : p^d < 3500000) :
    Fits p (p^d) :=
  D.fits_gap w hw hp h7 hd hn (lt_trans hl (by decide))

end Data
end UnitDistance.MixedTower.Base
