module

public import UnitDistance.MixedTower.Base.Labels.Certificate
public import UnitDistance.MixedTower.Base.Labels.Residue

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Interpreting the congruence certificates in the completions
-/

noncomputable section
open NumberField IsDedekindDomain WithZero LocalFieldTheory
open scoped ValuativeRel
namespace UnitDistance.MixedTower.Base

instance completion_charZero {B : Type} [Field B] [NumberField B] (v : Place B) :
    CharZero (completion v) := charZero_of_injective_algebraMap (algebraMap B _).injective

namespace Data

open Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)

def compEval (v : Place B) : Oct →+* completion v :=
  (algebraMap B _).comp ((algebraMap (𝓞 B) B).comp D.eval8)

theorem compEval_val (v : Place B) (x : Oct) :
    compVal v (D.compEval v x) = v.intValuation (D.eval8 x) := by
  rw [compEval,RingHom.comp_apply,RingHom.comp_apply,compVal_apply,
    HeightOneSpectrum.valuation_of_algebraMap]

theorem compEval_unit (v : Place B) (x : Oct)
    (h : ¬ v.asIdeal.absNorm ∣ (octNorm x).natAbs) : compVal v (D.compEval v x) = 1 := by
  rw [D.compEval_val,HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  apply h
  rw [← D.norm_eval8,← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)

theorem compEval_iC (v : Place B) : D.compEval v iC = algebraMap B _ D.i := by
  rw [compEval,RingHom.comp_apply,RingHom.comp_apply,D.eval_iC]
  rfl

theorem compEval_zC (v : Place B) : D.compEval v zC = algebraMap B _ D.z := by
  rw [compEval,RingHom.comp_apply,RingHom.comp_apply,D.eval_zC]
  rfl

theorem compEval_dyPi (v : Place B) (k : Fin 4) :
    D.compEval v (dyPiC k) = algebraMap B _ (D.dyPi k) := by
  fin_cases k <;> simp [dyPiC,dyPi,map_ofNat,D.compEval_iC]

theorem compEval_tmPi (k : Fin 3) :
    D.compEval (D.tmPlace k) (tmPiC k) = D.tamePi k := by
  have h (v : Place B) (l : Fin 3) :
      D.compEval v (tmPiC l) = algebraMap B _ (D.tmPi l) := by
    fin_cases l
    · change D.compEval v ((1+iC)*zC) = algebraMap B _ ((1+D.i)*D.z)
      rw [map_mul,map_add,map_one,D.compEval_iC,D.compEval_zC,map_mul,map_add,map_one]
    · change D.compEval v (iC*zC) = algebraMap B _ (D.i*D.z)
      rw [map_mul,D.compEval_iC,D.compEval_zC,map_mul]
    · exact D.compEval_zC v
  exact h _ k

theorem compEval_tmUnit (k : Fin 3) :
    D.compEval (D.tmPlace k) (tmUnitC k) = D.tameUnit k := by
  change _ = algebraMap B _ (D.tmUnit k)
  unfold tmUnitC tmUnit
  split <;> simp [D.compEval_iC,map_ofNat]

theorem compEval_dyFactor (k : Fin 4) :
    compVal (D.dyPlace k) (D.compEval (D.dyPlace k) (dyFactor k)) = 1 := by
  have ho : D.eval8 omegaC = D.omegaO := by simp [omegaC,coords,eval8,eval4,eval2,qeval_apply]
  have hw : D.eval8 wC = D.wO := by simp [wC,coords,eval8,eval4,eval2,qeval_apply]
  obtain ⟨h2,h1,h3⟩ := D.dyPlace_spec k
  have hω : D.eval8 (if k=1 ∨ k=2 then 1-omegaC else omegaC) ∉ (D.dyPlace k).asIdeal := by
    split
    · rwa [map_sub,map_one,ho,D.two_omega _ h2,not_not,h1]
    · rwa [ho,h1]
  have hW : D.eval8 (if k=1 ∨ k=3 then 1-wC else wC) ∉ (D.dyPlace k).asIdeal := by
    split
    · rwa [map_sub,map_one,hw,D.two_w _ h2,not_not,h3]
    · rwa [hw,h3]
  rw [dyFactor,D.compEval_val,map_pow,map_mul,map_pow,map_mul,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hω,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hW]
  simp

theorem compEval_tmFactor (k : Fin 3) :
    compVal (D.tmPlace k) (D.compEval (D.tmPlace k) (tmFactor k)) = 1 := by
  rw [D.compEval_val,HeightOneSpectrum.intValuation_eq_one_iff]
  fin_cases k
  · change D.eval8 1 ∉ (D.tmPlace 0).asIdeal
    rw [map_one]
    exact fun h => (D.tmPlace 0).isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  · change D.eval8 (1+2*iC) ∉ (D.tmPlace 1).asIdeal
    rw [map_add,map_one,map_mul,map_ofNat,D.eval_iC,(D.tmPlace_five 1 (by decide)).2]
    decide
  · change D.eval8 (1-2*iC) ∉ (D.tmPlace 2).asIdeal
    have h := D.tmPlace_five 2 (by decide)
    rw [map_sub,map_one,map_mul,map_ofNat,D.eval_iC,D.five_i _ h.1,not_not,h.2]

theorem reads_unitC (v : Place B) (n : Fin 11)
    {σ : Gal(AlgebraicClosure (completion v)/completion v)} {e : ZMod 2}
    (h : Reads σ (D.compEval v (unitC n)) e) :
    Reads σ (algebraMap B _ (D.d n)) e := by
  have he : D.d n = (144 : B) * (D.eval8 (unitC n) : B) := by
    rw [d,← D.coe_radical,D.radical_eq]
    change algebraMap (𝓞 B) B _ = _
    rw [map_mul,map_ofNat]
  rw [he,map_mul,map_ofNat,mul_comm,show (144:completion v) = 12^2 by norm_num]
  exact reads_times_square h ⟨12,sq _⟩

theorem reads_certificate (v : Place B) (n : Fin 11)
    {σ : Gal(AlgebraicClosure (completion v)/completion v)} {e : ZMod 2}
    (d r c : Oct) (m : ℕ) (hr : compVal v (D.compEval v r) = 1)
    (hd : r*(unitC n - d) = (m:Oct)*c)
    (h : Reads σ (D.compEval v d) e)
    (hv : compVal v m < compVal v 4 * compVal v (D.compEval v d)) :
    Reads σ (algebraMap B _ (D.d n)) e := by
  apply D.reads_unitC
  apply reads_close (compVal v) h
  have hh : compVal v (D.compEval v (r*(unitC n - d))) =
      compVal v (D.compEval v ((m:Oct)*c)) := congrArg (fun x => compVal v (D.compEval v x)) hd
  rw [map_mul,map_mul,map_sub,hr,one_mul,map_mul,map_mul,map_natCast] at hh
  rw [hh]
  have hle : compVal v (D.compEval v c) ≤ 1 := by
    rw [D.compEval_val]
    exact v.intValuation_le_one _
  exact (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (by rwa [mul_one])

end Data
end UnitDistance.MixedTower.Base
