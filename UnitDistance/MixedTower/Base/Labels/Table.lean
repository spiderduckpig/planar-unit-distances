module

public import UnitDistance.MixedTower.Base.Labels.Interpretation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-!
# The exact dyadic and tame label table
-/

noncomputable section
open NumberField IsDedekindDomain WithZero LocalFieldTheory
open scoped ValuativeRel
namespace UnitDistance.MixedTower.Base

namespace Labels

theorem pow_anti : StrictAnti (fun n : ℕ => exp (-1 : ℤ) ^ n) :=
  pow_right_strictAnti₀ exp_pos (by simp)

theorem dyClass_map {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R)
    (π : A) (e : Fin 4 → ZMod 2) : f (dyClass π e) = dyClass (f π) e := by
  simp only [dyClass,map_mul,map_pow,map_add,map_one,map_ofNat]

theorem tmClass_map {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R)
    (u π : A) (e : Fin 2 → ZMod 2) : f (tmClass u π e) = tmClass (f u) (f π) e := by
  simp only [tmClass,map_mul,map_pow]

end Labels

namespace Data
open Labels UnitDistance.MixedTower.Groups UnitDistance.MixedTower.Local

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem dyPi_compVal (k : Fin 4) :
    compVal (D.dyPlace k) (algebraMap B _ (D.dyPi k)) = exp (-1 : ℤ) := by
  rw [compVal_apply,D.dyPi_val]

theorem dyClass_val (k : Fin 4) (e : Fin 4 → ZMod 2) :
    compVal (D.dyPlace k) (dyClass (algebraMap B _ (D.dyPi k)) e) =
      exp (-1 : ℤ) ^ (e 2).val := by
  have ha := (compVal_equiv _).eq_one_iff_eq_one.mp (a_val (D.dyadic k))
  have hb := (compVal_equiv _).eq_one_iff_eq_one.mp (b_val (D.dyadic k))
  have hc := (compVal_equiv _).eq_one_iff_eq_one.mp (c_val (D.dyadic k))
  simp only [Dyadic.coe_ua,Dyadic.coe_ub,Dyadic.coe_uc] at ha hb hc
  unfold dyClass
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,ha,hb,hc,D.dyPi_compVal]
  simp

theorem dyTarget_bound (k : Fin 4) (n : Fin 11) :
    compVal (D.dyPlace k) (32:ℕ) < compVal (D.dyPlace k) 4 *
      compVal (D.dyPlace k) (D.compEval (D.dyPlace k) (dyTarget k n)) := by
  have h2 : compVal (D.dyPlace k) 2 = exp (-1 : ℤ)^2 := by
    rw [← map_ofNat (algebraMap B (completion (D.dyPlace k))) 2,compVal_apply,D.dy_two]
  have hu := D.compEval_unit (D.dyPlace k) (dyCoord k n) (by
    rw [D.dyPlace_norm]
    exact (dy_certificate k n).2.1)
  rw [show ((32:ℕ):completion (D.dyPlace k)) = 2^5 by norm_num,
    show (4:completion (D.dyPlace k)) = 2^2 by norm_num,map_pow,map_pow,h2,
    dyTarget,map_mul,dyClass_map,D.compEval_dyPi,map_pow,map_mul (D.compEval _),map_pow (D.compEval _),D.compEval_dyPi,
    map_mul,D.dyClass_val,map_pow,map_mul,map_pow,D.dyPi_compVal,hu,mul_one,
    ← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply pow_anti
  have := (dy_certificate k n).2.2
  have := ZMod.val_lt (dyBits k n 2)
  omega

theorem tmTarget_bound (k : Fin 3) (n : Fin 11) :
    compVal (D.tmPlace k) (tmPrime k) < compVal (D.tmPlace k) 4 *
      compVal (D.tmPlace k) (D.compEval (D.tmPlace k) (tmTarget k n)) := by
  have h2 : compVal (D.tmPlace k) 2 = 1 := by
    rw [← map_ofNat (algebraMap B (completion (D.tmPlace k))) 2,compVal_apply,D.tm_two]
  have hp : compVal (D.tmPlace k) (tmPrime k) = exp (-1 : ℤ)^4 := by
    rw [← map_natCast (algebraMap B (completion (D.tmPlace k))),compVal_apply,tmPrime]
    split <;> rename_i hk <;> simp [D.tm_three,D.tm_five,hk]
  have hu := D.compEval_unit (D.tmPlace k) (tmCoord k n) (by
    have h := (tm_certificate k n).2
    exact fun hd => h (dvd_trans (by rw [D.tmPlace_norm,tmPrime]; split <;> decide) hd))
  rw [hp,show (4:completion (D.tmPlace k)) = 2^2 by norm_num,map_pow,h2,
    tmTarget,map_mul,tmClass_map,D.compEval_tmPi,D.compEval_tmUnit,map_pow,
    tmClass,map_mul,map_mul,map_pow,map_pow,map_pow,D.tamePi_val,D.tameUnit_val,hu,
    one_pow,one_pow,mul_one,mul_one,one_mul]
  apply pow_anti
  have := ZMod.val_lt (tmBits k n 0)
  omega

theorem dy_label (k : Fin 4) (s : Local.Lifts (D.dyadic k)) (j : Fin 4) (n : Fin 11) :
    Reads (dyLetter s j) (algebraMap B _ (D.d n)) (bits (label (dy k) j) n) := by
  refine D.reads_certificate (D.dyPlace k) n (dyTarget k n) (dyFactor k)
    (quotient (dyDiff k n) 32) 32 (D.compEval_dyFactor k) ?_ ?_ (D.dyTarget_bound k n)
  · rw [Nat.cast_ofNat]
    exact (dy_certificate k n).1
  rw [dyTarget,map_mul,dyClass_map,D.compEval_dyPi,map_pow]
  refine reads_times_square ?_ ⟨_,sq _⟩
  exact dy_reads s (algebraMap B _ D.i)
    (by rw [← map_pow,D.i_sq,map_neg,map_one]) (dyBits k n) j

theorem tm_label (k : Fin 3)
    {s t : Gal(AlgebraicClosure (completion (D.tmPlace k))/completion (D.tmPlace k))}
    (hs : HasArtin _ s (D.tameUnit k)) (ht : HasArtin _ t (D.tamePi k))
    (j : Fin 2) (n : Fin 11) :
    Reads (![s,t] j) (algebraMap B _ (D.d n)) (bits (label (tame k) j) n) := by
  refine D.reads_certificate (D.tmPlace k) n (tmTarget k n) (tmFactor k)
    (quotient (tmDiff k n) (tmPrime k)) (tmPrime k) (D.compEval_tmFactor k)
    (tm_certificate k n).1 ?_ (D.tmTarget_bound k n)
  rw [tmTarget,map_mul,tmClass_map,D.compEval_tmPi,D.compEval_tmUnit,map_pow]
  refine reads_times_square ?_ ⟨_,sq _⟩
  exact tame_reads _ (D.tamePi_val k) (D.tameUnit_nonsquare k) (algebraMap B _ D.i)
    (by rw [← map_pow,D.i_sq,map_neg,map_one]) hs ht (tmBits k n) j

theorem dy_tau (k : Fin 4) (s : Local.Lifts (D.dyadic k)) (j : Fin 4)
    (x : AlgebraicClosure (completion (D.dyPlace k))) (hx : x ^ 2 = 5) :
    dyLetter s j x = x ↔ j ≠ 3 := by
  have h := dy_pair s (algebraMap B _ D.i) (by rw [← map_pow,D.i_sq,map_neg,map_one])
  have hr : Reads (dyLetter s j) 5 (if j=3 then 1 else 0) := by
    fin_cases j
    · exact h.1.2.2.1
    · exact h.2.1.2.2.1
    · exact h.2.2.1.2.2.1
    · exact h.2.2.2.2.2.1
  rw [hr.fixed_iff (by norm_num) x (by rw [map_ofNat,hx])]
  simp

theorem tm_tau (k : Fin 3)
    {s t : Gal(AlgebraicClosure (completion (D.tmPlace k))/completion (D.tmPlace k))}
    (hs : HasArtin _ s (D.tameUnit k)) (ht : HasArtin _ t (D.tamePi k))
    (j : Fin 2) (x : AlgebraicClosure (completion (D.tmPlace k)))
    (hx : x ^ 2 = algebraMap (completion (D.tmPlace k)) _ (D.tameUnit k)) :
    (![s,t] j) x = x ↔ j ≠ 1 := by
  have hr : Reads (![s,t] j) (D.tameUnit k) (if j=1 then 1 else 0) := by
    fin_cases j
    · exact reads_same hs (algebraMap B _ D.i) (by rw [← map_pow,D.i_sq,map_neg,map_one])
    · exact reads_not_norm ht (D.tameUnit_nonsquare k).nonsquare
        (no_norm_tame' _ (D.tamePi_val k) (D.tameUnit_nonsquare k))
  rw [hr.fixed_iff (D.tameUnit k).ne_zero x hx]
  simp

end Data
end UnitDistance.MixedTower.Base
