module

public import UnitDistance.MixedTower.Selective.Arithmetic.Profile

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Counts in the selected layer
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Selective.Arithmetic
open Layers

variable {B K E : Type} [Field B] [NumberField B] [Field K] [NumberField K]
  [Field E] [NumberField E] [Algebra B E] [Algebra B K] [Algebra K E] [IsScalarTower B K E]

variable {s : Splitting B E}

def ramified (K : Type) [Field K] [Algebra K E] (s : Splitting B E) (i : Fin 4) :=
  Finset.univ.filter (fun P : PrimeFiber B E (s.dy i) => P.1.asIdeal.ramificationIdx (𝓞 K) = 2)

def number (K : Type) [Field K] [Algebra K E] (s : Splitting B E) : ℕ :=
  ∑ i, (ramified K s i).card

def rho (K : Type) [Field K] [Algebra K E] (s : Splitting B E) : ℝ :=
  (number K s : ℝ) * 32768 / Module.finrank ℚ E

namespace Profile

variable (D : Base.Data B) (h : Profile K s)

include h

theorem dyadic_f (i : Fin 4) (P : PrimeFiber B K (s.dy i)) :
    P.1.asIdeal.inertiaDeg (𝓞 B) = 8 :=
  descend_f (fun Q => (s.two i Q).2) (fun Q => (h.two i Q).1) P

theorem odd_f {v : Place B} (hv : v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 ∨
    v.asIdeal.absNorm = 49) (P : PrimeFiber B K v) :
    P.1.asIdeal.inertiaDeg (𝓞 B) = 2 := by
  apply descend_f (E := E) _ (fun Q => (h.odd v hv Q).2) P
  intro Q
  rcases hv with hv|hv|hv
  · exact (s.tame v (.inl hv) Q).2
  · exact (s.tame v (.inr hv) Q).2
  · exact s.seven v hv Q

theorem odd_fiber {v : Place B} (hv : v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 ∨
    v.asIdeal.absNorm = 49) :
    Fintype.card (PrimeFiber B K v) * Module.finrank K E = Fintype.card (PrimeFiber B E v) := by
  rw [← fiber_sum]
  have he (P : PrimeFiber B E v) : localDegree K P.1 = 1 := by
    rw [localDegree,(h.odd v hv P).1,(h.odd v hv P).2,one_mul]
  simp [he]

theorem dyadic_fiber (i : Fin 4) :
    Fintype.card (PrimeFiber B K (s.dy i)) * Module.finrank K E =
      Fintype.card (PrimeFiber B E (s.dy i)) + (ramified K s i).card := by
  rw [← fiber_sum]
  have he (P : PrimeFiber B E (s.dy i)) : localDegree K P.1 =
      1 + if P.1.asIdeal.ramificationIdx (𝓞 K) = 2 then 1 else 0 := by
    rw [localDegree,(h.two i P).1,mul_one]
    rcases (h.two i P).2 with e|⟨_,e,_⟩ <;> simp [e]
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  simp [ramified,Finset.sum_boole]

include D in
theorem number_bounds :
    number K s * 32768 ≤ Module.finrank ℚ E ∧
      Module.finrank ℚ E ≤ 64 * (number K s * 32768) := by
  have hb (i) (hi : Groups.quaternion i = true) :
      (ramified K s i).card * 8192 ≤ Module.finrank B E ∧
        Module.finrank B E ≤ 64 * ((ramified K s i).card * 8192) := by
    have he := primeFiber_card_mul_of_uniform B E (s.dy i) _ _ (s.two i)
    simp only [e₂,hi,↓reduceIte,show 1024*8=8192 by decide] at he
    rw [← he,← mul_assoc]
    exact ⟨Nat.mul_le_mul_right _ (Finset.card_le_univ _),
      Nat.mul_le_mul_right _ (h.many i hi)⟩
  have hz (i) (hi : Groups.quaternion i = false) : (ramified K s i).card = 0 := by
    apply Finset.card_eq_zero.mpr
    refine Finset.eq_empty_iff_forall_notMem.mpr (fun P hp => ?_)
    have he := (Finset.mem_filter.mp hp).2
    rcases (h.two i P).2 with h|⟨h,_⟩ <;> simp_all
  have h0 := hb 0 rfl
  have h2 := hb 2 rfl
  rw [number,Fin.sum_univ_four,hz 1 rfl,hz 3 rfl,
    ← Module.finrank_mul_finrank ℚ B E,D.degree]
  have arith (a b n : ℕ) (ha : a * 8192 ≤ n ∧ n ≤ 64 * (a * 8192))
      (hb : b * 8192 ≤ n ∧ n ≤ 64 * (b * 8192)) :
      (a+0+b+0)*32768 ≤ 8*n ∧ 8*n ≤ 64*((a+0+b+0)*32768) := by
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  exact arith _ _ _ h0 h2

include D

theorem odd_count {p e f n : ℕ} (hp : p.Prime) (ht : Octic.LocalType B p e f)
    (hf : 0 < f) (hc : primeNormCount B (p^f) = n)
    (hv : p^f = 5 ∨ p^f = 9 ∨ p^f = 49) :
    primeNormCount K ((p^f)^2) * Module.finrank K E = primeNormCount E ((p^f)^2) := by
  let a := (Finite.equivFinOfCardEq hc).symm
  let x : Fin n → Place B := fun i => (a i).1
  have hi : Function.Injective x := fun _ _ h => a.injective (Subtype.ext h)
  have hn : ∀ i, (x i).asIdeal.absNorm = p^f := fun i => (a i).2
  have hx (i) : (x i).asIdeal.absNorm = 5 ∨ (x i).asIdeal.absNorm = 9 ∨
      (x i).asIdeal.absNorm = 49 := by rw [hn]; exact hv
  have hr (i) (P : PrimeFiber B E (x i)) : P.1.asIdeal.inertiaDeg (𝓞 B) = 2 := by
    rcases hx i with e|e|e
    · exact (s.tame _ (.inl e) P).2
    · exact (s.tame _ (.inr e) P).2
    · exact s.seven _ e P
  rw [count_eq_sum D K hp ht hf (by decide) x hi hn hc (fun i => h.odd_f (hx i)),
    count_eq_sum D E hp ht hf (by decide) x hi hn hc hr,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => h.odd_fiber (hx i)

theorem dyadic_count :
    primeNormCount K 256 * Module.finrank K E = primeNormCount E 256 + number K s := by
  have h1 := count_eq_sum D K (by decide) D.type_two (by decide) (g := 8) (by decide)
    s.dy s.injective s.norm D.count_two h.dyadic_f
  have h2 := count_eq_sum D E (by decide) D.type_two (by decide) (g := 8) (by decide)
    s.dy s.injective s.norm D.count_two (fun i P => (s.two i P).2)
  change primeNormCount K 256 = _ at h1
  change primeNormCount E 256 = _ at h2
  rw [h1,h2,Finset.sum_mul,number,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h.dyadic_fiber i

end Profile
end UnitDistance.MixedTower.Selective.Arithmetic
