module

public import UnitDistance.MixedTower.Selective.Groups.Chain

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open JenningsCollection

variable {G : Type} [Group G]

namespace Block
variable (b c : Block G)

abbrev Choice := Fin b.r → Bool

def mon (z : b.Choice) : R G := binaryMonomial K G b.r (fun i => letter (b.g i)) z

def wt (z : b.Choice) : ℕ := binaryWeight b.r b.w z

def cost (t : ℝ) := ∑ z : b.Choice, t ^ b.wt z

def maxWt := b.wt (fun _ => true)

def e := b.mon (fun _ => true)

def pair : b.Choice × c.Choice ≃ (b.join c).Choice := (splitBinaryChoices b.r c.r).symm

theorem mon_pair (x : b.Choice) (y : c.Choice) :
    (b.join c).mon (b.pair c (x,y)) = b.mon x * c.mon y := by
  unfold mon
  simp only [join]
  rw [binaryMonomial_add K G b.r c.r]
  simp [pair,splitBinaryChoices]

theorem wt_pair (x : b.Choice) (y : c.Choice) :
    (b.join c).wt (b.pair c (x,y)) = b.wt x + c.wt y := by
  unfold wt
  simp only [join]
  rw [binaryWeight_add b.r c.r]
  simp [pair,splitBinaryChoices]

theorem cost_join (t : ℝ) : (b.join c).cost t = b.cost t * c.cost t := by
  unfold cost
  rw [←Equiv.sum_comp (b.pair c),Fintype.sum_prod_type,Finset.sum_mul]
  simp_rw [wt_pair, pow_add, Finset.mul_sum]

theorem cost_pos {t : ℝ} (ht : 0 < t) : 0 < b.cost t :=
  Finset.sum_pos (fun i _ => pow_pos ht _) Finset.univ_nonempty

theorem cost_product (t : ℝ) : b.cost t = ∏ i, (1 + t ^ b.w i) := by
  simp only [cost,wt,binaryWeight,←Finset.prod_pow_eq_pow_sum]
  rw [←Fintype.prod_sum (fun (i : Fin b.r) (v : Bool) ↦
    t^(if v then b.w i else 0))]
  apply Finset.prod_congr rfl
  intro i _
  simp [add_comm]

theorem mon_zero : b.mon (fun _ => false) = 1 := by simp [mon,binaryMonomial]

theorem wt_zero : b.wt (fun _ => false) = 0 := by simp [wt,binaryWeight]

theorem wt_le (x : b.Choice) : b.wt x ≤ b.maxWt := by
  simp only [maxWt,wt,binaryWeight,if_true]
  exact Finset.sum_le_sum fun i _ => by split <;> simp

theorem mon_mem (z : b.Choice) : b.mon z ∈ Fil G (b.wt z) := by
  have h (l : List (Fin b.r)) :
      (l.map (fun i => if z i then letter (b.g i) else 1)).prod ∈
        Fil G ((l.map (fun i => if z i then b.w i else 0)).sum) := by
    induction l with
    | nil => simp [Fil]
    | cons i l ih =>
      simp only [List.map_cons,List.prod_cons,List.sum_cons]
      apply mul_mem_add K G _ ih
      split
      · exact b.mem i
      · simp [Fil]
  simpa only [mon,wt,binaryMonomial,binaryWeight,←List.ofFn_eq_map,List.sum_ofFn] using
    h (List.finRange b.r)

theorem e_mem : b.e ∈ Fil G b.maxWt := b.mon_mem _

variable {b c} {T S : Subgroup G}

theorem Fits.card_bot (hb : b.Fits ⊥ S) : 2^b.r = Nat.card S := by
  simpa using hb.card

theorem Fits.gen_top (hb : b.Fits ⊥ ⊤) (n : ℕ) (_ : 1 ≤ n) : D G n ≤ b.dirs n := by
  simpa only [top_inf_eq,bot_inf_eq,bot_sup_eq] using hb.gen n

theorem Fits.card_top (hb : b.Fits ⊥ ⊤) : 2^b.r = Nat.card G := by
  simpa using hb.card_bot

variable [Finite G] (hG : IsPGroup 2 G)

include hG in
theorem Fits.span (hb : b.Fits ⊥ ⊤) (n : ℕ) :
    Submodule.span K {x | ∃ z, n ≤ b.wt z ∧ x = b.mon z} = Fil G n :=
  binarySpan_eq_power_of_spansActualLayers G hG b.r b.g b.w b.pos b.mem
    (spansActualLayers_of_generation G b.g b.w b.mem hb.gen_top) n

include hG in
theorem Fits.indep_top (hb : b.Fits ⊥ ⊤) : LinearIndependent K b.mon := by
  let v := homogeneousBinaryBasis G hG b.r b.g b.w b.pos b.mem
    (spansActualLayers_of_generation G b.g b.w b.mem hb.gen_top) hb.card_top
  have he : ⇑v = b.mon := by funext; exact homogeneousBinaryBasis_apply _ _ _ _ _ _ _ _ _ _
  rw [←he]
  exact v.linearIndependent

include hG in
theorem Fits.indep (hb : b.Fits ⊥ S) : LinearIndependent K b.mon := by
  obtain ⟨c,hc⟩ := exists_fits hG (le_top : S ≤ ⊤)
  let f := fun x : b.Choice => b.pair c (x,fun _ => false)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst ((b.pair c).injective h)
  have he : (b.join c).mon ∘ f = b.mon := by
    funext x
    simp only [f, Function.comp_apply,mon_pair,mon_zero,mul_one]
  rw [←he]
  exact ((hb.join hc).indep_top hG).comp _ hf

end Block
end UnitDistance.MixedTower.Selective
