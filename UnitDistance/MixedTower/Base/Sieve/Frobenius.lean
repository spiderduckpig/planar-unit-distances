module

public import UnitDistance.MixedTower.Base.Sieve.Degrees

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-!
# Frobenius labels for all small powers outside 2, 3, 5 and 7
-/

noncomputable section
namespace UnitDistance.MixedTower.Base
open UnitDistance.NumberFieldAnalysis NumberField UnitDistance.Sqrt241.Genus Checks

variable {B : Type} [Field B] [NumberField B] {p d : ℕ}

open UnitDistance.MixedTower.Sieve

private theorem below {n : ℕ} (h : n^2 < 16000000) : n < 4000 := by
  by_contra! he
  exact (by decide : ¬ 4000^2 < 16000000) ((Nat.pow_le_pow_left he _).trans_lt h)

private theorem below' {p : ℕ} (h : p^4 < 16000000) : p < 64 := by
  by_contra! he
  exact (by decide : ¬ 64^4 < 16000000) ((Nat.pow_le_pow_left he _).trans_lt h)

namespace Data

variable (D : Data B)

theorem frob_nontrivial_gap (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 1 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : p^d < 16000000)
    (hne1 : p^d ≠ 3530641) (hne2 : p^d ≠ 3996001) :
    D.χ (Interface.restrict w (Seven.frob w)) ≠ 1 := by
  intro hz
  have : Fact p.Prime := ⟨hp⟩
  have := over_of_norm w hp (by omega) hn
  let F := 𝓞 B ⧸ w.asIdeal
  let : w.asIdeal.IsMaximal := w.isMaximal
  let : Field F := Ideal.Quotient.field w.asIdeal
  let : Fintype F := Fintype.ofFinite F
  let : CharP F p := residue_char w.asIdeal
  let f : 𝓞 B →+* F := Ideal.Quotient.mk w.asIdeal
  have hc : Fintype.card F = w.asIdeal.absNorm := by
    rw [Fintype.card_eq_nat_card,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have hs {i r u v : F} (h : Frame i r u v) (j : Fin 11) :=
    D.frob_frame w hw hz (p := p) (by omega) f
    (fun _ => Ideal.Quotient.eq_zero_iff_mem) Ideal.Quotient.mk_surjective hc h j
  rcases D.degree_cases w hp hd hn with rfl|rfl
  · rcases weak_census_gap p (below hl) h7 hp (D.fits_gap w hw hp h7 (by decide) hn hl)
        hne1 hne2 with h|h
    · obtain ⟨t,i,r,u,v,hf,j,hj⟩ := weak_table p h
      obtain ⟨g⟩ := qmap (p := p) (by omega) (hc.trans hn) t
      have e := hs (hf.map g) j
      rw [← map_rad] at e
      exact not_square_gap g hF (hc.trans hn) hl hj e
    · obtain ⟨i,r,u,v,hf,_⟩ := split_table p h
      have h1 := (D.norm_at hp (D.split_of_frame (by omega) hf) w).mp (by
        simpa only [hp.pow_minFac (show 2 ≠ 0 by decide)] using
          primeNormFiber_minFac_mem B ⟨w,hn⟩)
      exact (by decide : (2:ℕ) ≠ 1) (Nat.pow_right_injective hp.two_le (hn.symm.trans h1))
  · have hm : p = 13 ∨ p = 29 ∨ p = 37 ∨ p = 41 ∨ p ∈ strongPrimes := quartic_census_gap ⟨p,below' hl⟩ h7 hp
    have h : p = 13 ∨ p = 29 ∨ p = 37 ∨ p = 41 := by
      rcases hm with h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (.inl h)
      · exact Or.inr (.inr (.inl h))
      · exact Or.inr (.inr (.inr h))
      · exact (D.exclude_quartic w hp h7 hn h).elim
    obtain ⟨i,v,hf,j,hj⟩ := quartic_table h
    obtain ⟨g⟩ := kmap (p := p) (D.frameO.map f)
    have e := hs (hf.map g) j
    rw [← map_rad] at e
    exact not_square_gap g hF (hc.trans hn) hl hj e

theorem frob_squareTest_gap (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 0 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : (p^d)^2 < 16000000) :
    ∃ n, (D.χ (Interface.restrict w (Seven.frob w))).toAdd = Groups.bits n ∧
      Groups.squareTest n = true := by
  have : Fact p.Prime := ⟨hp⟩
  have := over_of_norm w hp hd hn
  let F := 𝓞 B ⧸ w.asIdeal
  let : w.asIdeal.IsMaximal := w.isMaximal
  let : Field F := Ideal.Quotient.field w.asIdeal
  let : Fintype F := Fintype.ofFinite F
  let : CharP F p := residue_char w.asIdeal
  let f : 𝓞 B →+* F := Ideal.Quotient.mk w.asIdeal
  have hc : Fintype.card F = w.asIdeal.absNorm := by
    rw [Fintype.card_eq_nat_card,Ideal.absNorm_apply,Submodule.cardQuot_apply]
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F p]; omega
  have hl' : p^d < 3500000 := lt_trans (below hl) (by decide)
  have hf := D.fits w hw hp h7 hd hn hl'
  suffices ∃ n, Groups.squareTest n = true ∧ ∀ j, f (D.radical j) ≠ 0 ∧
      (IsSquare (f (D.radical j)) ↔ Groups.bits n j = 0) by
    obtain ⟨n,ht,hj⟩ := this
    refine ⟨n,?_,ht⟩
    funext j
    have he := Seven.comp_square_iff w f (fun _ => Ideal.Quotient.eq_zero_iff_mem)
      Ideal.Quotient.mk_surjective hF hc (D.radical j) (hj j).1
    rw [D.coe_radical] at he
    have hh := (D.frob_zero_iff w hw j).trans (he.trans (hj j).2)
    exact (by decide : ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b) _ _ hh
  simp only [radical,map_rad]
  by_cases hd1 : d = 1
  · subst d
    rw [pow_one] at hn hl hl' hf
    obtain ⟨i,r,u,v,h,labels,ht⟩ := split_table p (split_census_gap p (below hl) h7 hp hf)
    exact signed_eval (p := p) (by omega) (ZMod.castHom (dvd_refl p) F)
      (hc.trans hn) hl' h ht (D.frameO.map f)
  rcases D.degree_cases w hp (by omega) hn with rfl|rfl
  · rw [← pow_mul,show 2*2 = 4 by decide] at hl
    have hs : p ∈ strongPrimes := strong_census_gap ⟨p,below' hl⟩ h7 hp hf
    obtain ⟨t,i,r,u,v,h,labels,ht⟩ := strong_table p hs
    obtain ⟨g⟩ := qmap (p := p) (by omega) (hc.trans hn) t
    exact signed_eval (p := p) (by omega) g (hc.trans hn) hl' h ht (D.frameO.map f)
  · exact False.elim ((by decide : ¬ 8^4 < 4000)
      ((Nat.pow_le_pow_left h7 4).trans_lt (below hl)))

theorem frob_nontrivial_ext (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 1 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : p^d < 3500000) :
    D.χ (Interface.restrict w (Seven.frob w)) ≠ 1 :=
  D.frob_nontrivial_gap w hw hp h7 hd hn (by omega) (by omega) (by omega)

theorem frob_squareTest_ext (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 0 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : (p^d)^2 < 3500000) :
    ∃ n, (D.χ (Interface.restrict w (Seven.frob w))).toAdd = Groups.bits n ∧
      Groups.squareTest n = true :=
  D.frob_squareTest_gap w hw hp h7 hd hn (by omega)

theorem frob_nontrivial (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 1 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : p^d < 1000000) :
    D.χ (Interface.restrict w (Seven.frob w)) ≠ 1 :=
  D.frob_nontrivial_ext w hw hp h7 hd hn (lt_trans hl (by decide))

theorem frob_squareTest (w : Place B) (hw : w ∉ S B) {p d : ℕ}
    (hp : p.Prime) (h7 : 7 < p) (hd : 0 < d)
    (hn : w.asIdeal.absNorm = p^d) (hl : (p^d)^2 < 1000000) :
    ∃ n, (D.χ (Interface.restrict w (Seven.frob w))).toAdd = Groups.bits n ∧
      Groups.squareTest n = true :=
  D.frob_squareTest_ext w hw hp h7 hd hn (lt_trans hl (by decide))

end Data
end UnitDistance.MixedTower.Base
