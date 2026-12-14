module

public import UnitDistance.MixedTower.Selective.Large
public import UnitDistance.MixedTower.Interface.Range

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open Octic.Short (Probe letter letter_one)
open scoped commutatorElement Classical

/-!
# Choosing conjugate local involutions

The local embeddings in an algebraic closure are fixed separately.
Transport between the two quaternionic places therefore involves an
inner automorphism. Shift the second involution by exactly this element.
-/

open Interface Relations

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}

/-- A common choice of the prime over the second quaternionic place. -/
def Paired (R : Rows D) (a : Base.Γ B) : Prop :=
  ∀ k : Fin 4, D.σ ((R.r 0).image k) = a * (R.r 2).image k * a⁻¹

theorem paired_of_twin (h : Twin (R.r 0) (R.r 2)) : ∃ a, Paired R a := by
  obtain ⟨_,a,h⟩ := h
  exact ⟨a,fun k => (h k).2⟩

private def fixedLine : Subgroup (Elementary.D 11) where
  carrier := {x | ∀ k, (∑ i ∈ Base.Conjugation.mask k, x.toAdd i) = x.toAdd k}
  one_mem' := by
    intro k
    change (∑ _i ∈ Base.Conjugation.mask k, (0 : ZMod 2)) = 0
    simp
  mul_mem' := by
    intro a b h k n
    change (∑ i ∈ Base.Conjugation.mask n, (a.toAdd i + b.toAdd i)) =
      a.toAdd n + b.toAdd n
    rw [Finset.sum_add_distrib,h n,k n]
  inv_mem' := by
    intro a h n
    change (∑ i ∈ Base.Conjugation.mask n, -a.toAdd i) = -a.toAdd n
    rw [Finset.sum_neg_distrib,h n]

theorem fixed_label (x : Base.Γ B) (h : D.χ x ∈ line) :
    D.χ (D.σ x) = D.χ x := by
  have hl : line ≤ fixedLine := by
    apply Subgroup.zpowers_le.mpr
    change ∀ k, (∑ i ∈ Base.Conjugation.mask k, bits 2019 i) = bits 2019 k
    decide +kernel
  apply Multiplicative.toAdd.injective
  funext i
  rw [D.χ_σ]
  exact hl h i

variable {P : Presentation D} {L : Groups.Lifts} (C : Covers P R.A L R.a)

def shift (a : Base.Γ B) (i : Fin 4) : Cut R.A L := if i = 2 then C.q a else 1

abbrev sub (a : Base.Γ B) := N C.h C.hn (shift C a)

def involution : Cut R.A L →* Cut R.A L :=
  C.q.toMonoidHom.liftOfSurjective C.onto
    ⟨C.q.toMonoidHom.comp D.σ.toMonoidHom,fun _ hx => R.stable C _ hx⟩

theorem involution_q (x : Base.Γ B) : involution C (C.q x) = C.q (D.σ x) :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

theorem involution_sq (x : Cut R.A L) : involution C (involution C x) = x := by
  obtain ⟨g,rfl⟩ := C.onto x
  rw [involution_q,involution_q,D.σ_sq]

theorem involution_cont : Continuous (involution C) := by
  apply (C.q.continuous_toFun.isClosedMap.isQuotientMap C.q.continuous_toFun
    C.onto).continuous_iff.mpr
  change Continuous (fun x => involution C (C.q x))
  simp_rw [involution_q]
  exact C.q.continuous_toFun.comp D.σ.continuous_toFun

theorem involution_U (x : Cut R.A L) (h : x ∈ U C.h C.hn) :
    involution C x ∈ U C.h C.hn := by
  obtain ⟨g,rfl⟩ := C.onto x
  have e (y : Base.Γ B) : labelMap C.h C.hn (C.q y) = D.χ y :=
    C.reads (detector C.h C.hn) y
  change labelMap C.h C.hn (C.q g) ∈ line at h
  change labelMap C.h C.hn (involution C (C.q g)) ∈ line
  rw [e] at h
  rw [involution_q,e,fixed_label g h]
  exact h

theorem involution_shift {a : Base.Γ B} (ha : Paired R a) :
    involution C (shifted (shift C a) 0) = shifted (shift C a) 2 := by
  have ht (i : Fin 4) :
      ell R.A L i = ⁅C.q ((R.r i).image 3),C.q ((R.r i).image 0)⁆^2 := by
    have he (k : Fin 4) :
        C.q ((R.r i).image k) = localMap R.A L (dy i) (localGen R.A (dy i) k) :=
      C.gen (dy i) k
    rw [he,he,← map_commutatorElement,← map_pow]
    rfl
  have he (k : Fin 4) : involution C (C.q ((R.r 0).image k)) =
      MulAut.conj (C.q a) (C.q ((R.r 2).image k)) := by
    rw [involution_q,ha k,map_mul,map_mul,map_inv]
    rfl
  have h0 : shift C a 0 = 1 := rfl
  have h2 : shift C a 2 = C.q a := rfl
  rw [shifted,h0,inv_one,one_mul,mul_one,shifted,h2,ht,ht,map_pow,
    map_commutatorElement,he,he,← map_commutatorElement,← map_pow]
  rfl

theorem sub_stable {a : Base.Γ B} (ha : Paired R a) {x : Cut R.A L} (hx : x ∈ sub C a) :
    involution C x ∈ sub C a := by
  change x ∈ (sub C a).comap (involution C)
  refine N_le _ _ _ ((N_closed _ _ _).preimage (involution_cont C)) ?_ hx
  rintro _ ⟨u,hu,i,hi,rfl⟩
  change involution C _ ∈ sub C a
  rw [map_mul,map_mul,map_inv]
  apply conj_mem _ _ _ (involution_U C u hu)
  have he := involution_shift C ha
  rcases (show i = 0 ∨ i = 2 from by fin_cases i <;> first | decide | contradiction) with rfl | rfl
  · rw [he]
    exact ell_mem _ _ _ 2 rfl
  · rw [← he,involution_sq]
    exact ell_mem _ _ _ 0 rfl

end UnitDistance.MixedTower.Selective
