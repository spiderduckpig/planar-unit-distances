module

public import UnitDistance.MixedTower.Selective.Groups.Mass
public import UnitDistance.Octic.Short.Four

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

open Octic.Short
namespace Share

def gr (U : Submodule K (R G)) : Graded G where
  sub n := U ⊓ Fil G n ⊔ Fil G (n+1)
  lo _ := le_sup_right
  hi _ := sup_le inf_le_right (power_succ_le _ _ _)

theorem gr_H [Finite G] (U : Submodule K (R G)) (N : ℕ) (t : ℝ) :
    (gr U).H N t = mass (Fil G) U N t := by
  unfold Graded.H series mass FilteredHilbert.value
  apply Finset.sum_congr rfl
  intro n _
  have he := rd_sup (U ⊓ Fil G n) (Fil G (n+1))
  rw [inf_assoc,inf_eq_right.mpr (power_succ_le K G n)] at he
  apply congrArg (· * t^n)
  change rd (U ⊓ Fil G n ⊔ Fil G (n+1)) - rd (Fil G (n+1)) =
    rd (U ⊓ Fil G n) - rd (U ⊓ Fil G (n+1))
  linarith

theorem op_comm (p : Probe G 1) {S : Subgroup G} (hs : S ≤ D G 2)
    {a : R G} (ha : a ∈ pool S) (x : R G) :
    Contract.op p.φ (a*x) = a * Contract.op p.φ x := by
  induction ha using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [add_mul,add_mul,map_add,h₁,h₂]
  | smul r _ _ h => rw [smul_mul_assoc,smul_mul_assoc,map_smul,h]
  | mem _ h =>
    obtain ⟨y,rfl⟩ := h
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [mul_add,map_add,map_add,mul_add,h₁,h₂]
    | single z r =>
      have hz : p.φ (delta K y.val * delta K z) = p.φ (delta K z) := by
        rw [←sub_eq_zero,←map_sub]
        apply p.kill
        rw [show delta K y.val * delta K z - delta K z = letter y.val * delta K z by
          simp [letter,sub_mul]]
        exact mul_mem_right K G _ _ _ (hs y.property)
      rw [show MonoidAlgebra.single z r = r • delta K z by simp [delta],
        mul_smul_comm,map_smul,map_smul,mul_smul_comm,delta_mul,Contract.op_delta,
        Contract.op_delta,←delta_mul,hz,mul_smul_comm]

theorem stable (p : Probe G 1) {S : Subgroup G} (hs : S ≤ D G 2)
    {b : Block G} (hb : b.Fits ⊥ S) : p.stable (gr b.M) := by
  intro n hn x hx
  obtain ⟨v,⟨hv,hv'⟩,u,hu,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  apply Submodule.add_mem
  · refine Submodule.mem_sup_left ⟨?_,Contract.lower p.φ n 1 p.kill v hv'⟩
    obtain ⟨z,rfl⟩ := b.mem_M.mp hv
    rw [Block.e,op_comm p hs (hb.mon_pool _)]
    exact b.mul_mem_M _
  · refine Submodule.mem_sup_right ?_
    have h := Contract.lower p.φ (n+1) 1 p.kill u hu
    rwa [show n+1-1 = n-1+1 by omega] at h

variable (s : Four G) (E : Graded G)

def first := E.annihilator (letter_one (s.x 0))
def second := (first s E).annihilator (letter_one (s.x 1))
def third := (second s E).annihilator (letter_one (s.x 2))
def common := (third s E).annihilator (letter_one (s.x 3))

theorem common_sub (n : ℕ) : (common s E).sub n = E.sub n ⊓ s.common.sub n := by
  ext x
  simp only [Submodule.mem_inf,common,third,second,first,Four.common,Four.K₃,Four.K₂,Four.K₁,Graded.ann_mem,
    Graded.full]
  have h : x ∈ E.sub n → x ∈ Fil G n := fun hx => E.hi n hx
  tauto

theorem bound [Finite G] (hst : ∀ i, (s.p i).stable E)
    {N : ℕ} {t : ℝ} (hg : Good (Fil G) N t) :
    (common s E).H N t ≤ (t/(1+t))^4 * E.H N t := by
  have st₁ (i : Fin 4) (hi : 0 < i) : (s.p i).stable (first s E) :=
    (s.p i).stable_ann (hst i) le_rfl _ ((s.read i 0).trans (ite_eq_right hi.ne'))
  have st₂ (i : Fin 4) (hi : 1 < i) : (s.p i).stable (second s E) :=
    (s.p i).stable_ann (st₁ i (by omega)) le_rfl _ ((s.read i 1).trans (ite_eq_right hi.ne'))
  have st₃ : (s.p 3).stable (third s E) :=
    (s.p 3).stable_ann (st₂ 3 (by decide)) le_rfl _ ((s.read 3 2).trans (ite_eq_right (by decide)))
  have eq (i : Fin 4) : (s.p i).φ (letter (s.x i)) = 1 := by rw [s.read,ite_eq_left rfl]
  have ht := hg.pos.le
  have h₁ := Probe.ann_bound hg.bot ht (s.p 0) (hst 0) le_rfl (letter_one (s.x 0)) (eq 0)
  have h₂ := Probe.ann_bound hg.bot ht (s.p 1) (st₁ 1 (by decide)) le_rfl
    (letter_one (s.x 1)) (eq 1)
  have h₃ := Probe.ann_bound hg.bot ht (s.p 2) (st₂ 2 (by decide)) le_rfl
    (letter_one (s.x 2)) (eq 2)
  have h₄ := Probe.ann_bound hg.bot ht (s.p 3) st₃ le_rfl (letter_one (s.x 3)) (eq 3)
  simp only [pow_one] at h₁ h₂ h₃ h₄
  have hm {a b : ℝ} (h : a ≤ b) := mul_le_mul_of_nonneg_left h
    (show 0 ≤ t/(1+t) by positivity)
  refine (h₄.trans (hm (h₃.trans (hm (h₂.trans (hm h₁)))))).trans (le_of_eq ?_)
  ring

end Share
end UnitDistance.MixedTower.Selective
