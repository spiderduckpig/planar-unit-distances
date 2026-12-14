module

public import UnitDistance.MixedTower.Base.Seven.Criterion

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-!
# Four Frobenius labels at seven

We evaluate the frame over the Gaussian ring modulo seven. Each of the
four residue frames occurs at a prime conjugate to one chosen prime.
Their distinct labels separate the four primes.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base

open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open UnitDistance.MixedTower.Sieve UnitDistance.MixedTower.Interface
open scoped Pointwise

namespace Seven

abbrev G7 := QuadraticAlgebra (ZMod 7) (-1) 0

def i : G7 := ⟨0,1⟩
def r : Fin 4 → G7 := ![1,-1,-1,1]
def u : Fin 4 → G7 := ![-1,3*i,-3*i,1]
def v : Fin 4 → G7 := ![-3*i,-1,1,3*i]

theorem frame (k : Fin 4) : Frame i (r k) (u k) (v k) := by
  fin_cases k <;> constructor <;> decide +kernel

def code (k : Fin 4) : Groups.V := Groups.bits (Groups.label (Groups.seven k) (0 : Fin 1))

theorem code_injective : Function.Injective code := by
  intro k l h
  exact (by decide +kernel : ∀ k l, (∀ n, code k n = code l n) → k=l) k l (congrFun h)

theorem power_table (k : Fin 4) (n : Fin 11) :
    rad n i (r k) (u k) (v k) ^ 24 = if code k n = 0 then 1 else -1 := by
  fin_cases k <;> fin_cases n <;> decide +kernel

theorem square_test {F : Type} [Field F] [Fintype F] [CharP F 7] (g : G7 →+* F)
    (hF : Fintype.card F = 49) (k : Fin 4) (n : Fin 11) :
    g (rad n i (r k) (u k) (v k)) ≠ 0 ∧
    (IsSquare (g (rad n i (r k) (u k) (v k))) ↔ code k n = 0) := by
  have hc : ringChar F ≠ 2 := by rw [ringChar.eq F 7]; decide
  have hp := congrArg g (power_table k n)
  rw [map_pow] at hp
  have hn : g (rad n i (r k) (u k) (v k)) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide)] at hp
    split at hp <;> simp at hp
  refine ⟨hn,?_⟩
  rw [FiniteField.isSquare_iff hc hn,hF,show (49:ℕ)/2 = 24 by decide,hp]
  split
  · simp_all
  · rename_i h
    rw [map_neg,map_one]
    exact iff_of_false (fun he => Ring.two_ne_zero hc (by linear_combination -he)) h

end Seven

namespace Data
open Seven Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)

include D in
theorem seven_out {p : Place B} (h : p.asIdeal.absNorm = 49) : p ∉ S B := by
  rw [D.mem_S_iff,h]
  decide

theorem seven_witness (k : Fin 4) : ∃ p : Place B, p.asIdeal.absNorm = 49 ∧
    (D.χ (Interface.restrict p (frob p))).toAdd = code k := by
  obtain ⟨q,hq⟩ := exists_place B 7 (by decide)
  have hq' : q.asIdeal.absNorm = 49 := (D.norm_at (by decide) D.type_seven q).mp hq
  let : q.asIdeal.IsMaximal := q.isMaximal
  let F := 𝓞 B ⧸ q.asIdeal
  let : Field F := Ideal.Quotient.field q.asIdeal
  let : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 49 := by
    rw [← Nat.card_eq_fintype_card]
    rwa [Ideal.absNorm_apply,Submodule.cardQuot_apply] at hq'
  have := lies_over (by decide : Nat.Prime 7) _ hq
  let : CharP F 7 := residue_char q.asIdeal
  let f : 𝓞 B →+* F := Ideal.Quotient.mk q.asIdeal
  let g : G7 →+* F := qeval (ZMod.castHom (dvd_refl 7) F) (f D.iO) (by
    simp [← map_pow,D.iO_sq])
  obtain ⟨σ,hi,hr,hu,hv⟩ := D.lift_frame (p:=7) (by decide) f ((Seven.frame k).map g)
  let p := move σ q
  let t := f.comp (onO σ)
  have hmem : (7:𝓞 B) ∈ p.asIdeal := by
    simpa [p,move_mem,map_ofNat] using hq
  have hn : p.asIdeal.absNorm = 49 := by
    apply (D.norm_at (by decide) D.type_seven p).mp
    simpa using hmem
  have hker (x : 𝓞 B) : t x = 0 ↔ x ∈ p.asIdeal := by
    rw [show p = move σ q from rfl,move_mem]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hsur : Function.Surjective t := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨onO σ⁻¹ a,?_⟩
    change f (onO σ (onO σ⁻¹ a)) = f a
    rw [← onO_mul,mul_inv_cancel]
    rfl
  refine ⟨p,hn,?_⟩
  funext n
  have ht : t (D.radical n) = g (rad n Seven.i (Seven.r k) (Seven.u k) (Seven.v k)) := by
    rw [radical,map_rad,map_rad]
    change rad n (f (onO σ D.iO)) (f (onO σ D.rO)) (f (onO σ D.uO)) (f (onO σ D.vO)) = _
    rw [hi,hr,hu,hv]
  have htest := Seven.square_test g hc k n
  rw [← ht] at htest
  have he := comp_square_iff p t hker hsur
    (by rw [ringChar.eq F 7]; decide) (hc.trans hn.symm) (D.radical n) htest.1
  rw [D.coe_radical] at he
  have hh := (D.frob_zero_iff p (D.seven_out hn) n).trans (he.trans htest.2)
  exact (by decide : ∀ a b : ZMod 2, (a=0 ↔ b=0) → a=b) _ _ hh

def sevenPlace (k : Fin 4) : Place B := (D.seven_witness k).choose

def sevenFrob (k : Fin 4) : Interface.Abs (D.sevenPlace k) := frob (D.sevenPlace k)

theorem sevenPlace_norm (k : Fin 4) : (D.sevenPlace k).asIdeal.absNorm = 49 :=
  (D.seven_witness k).choose_spec.1

theorem seven_label (k : Fin 4) :
    (D.χ (Interface.restrict _ (D.sevenFrob k))).toAdd =
      Groups.bits (Groups.label (Groups.seven k) (0 : Fin 1)) :=
  (D.seven_witness k).choose_spec.2

theorem seven_closure (k : Fin 4) (g : Interface.Abs (D.sevenPlace k)) :
    Interface.restrict _ g ∈ closure
      (Subgroup.zpowers (Interface.restrict _ (D.sevenFrob k)) : Set (Γ B)) :=
  frob_closure _ (D.seven_out (D.sevenPlace_norm k)) g

theorem sevenPlace_injective : Function.Injective D.sevenPlace := by
  intro k l h
  apply code_injective
  have he := (D.seven_witness k).choose_spec.2
  change (D.χ (Interface.restrict (D.sevenPlace k) (frob (D.sevenPlace k)))).toAdd = _ at he
  rw [h] at he
  exact he.symm.trans (D.seven_label l)

theorem sevenPlace_exhaust (p : Place B) (hp : p.asIdeal.absNorm = 49) :
    ∃ k, D.sevenPlace k = p := by
  have := D.galois
  have h := primeNormCount_mul_ramification_residue B 7 (by decide) 1 2 (by decide)
    D.type_seven.1 D.type_seven.2
  rw [D.degree,show 7^2 = 49 by decide] at h
  let f : Fin 4 → PrimeNormFiber B 49 := fun k => ⟨_,D.sevenPlace_norm k⟩
  have hinj : Function.Injective f :=
    fun _ _ h => D.sevenPlace_injective (congrArg Subtype.val h)
  have hsur : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,by
      rw [Nat.card_fin]
      change 4 = primeNormCount B 49
      omega⟩).surjective
  obtain ⟨k,hk⟩ := hsur ⟨p,hp⟩
  exact ⟨k,congrArg Subtype.val hk⟩

end Data
end UnitDistance.MixedTower.Base
