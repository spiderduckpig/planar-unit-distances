module

public import UnitDistance.MixedTower.Selective.Depth.Stage
public import UnitDistance.MixedTower.Selective.Depth.Proportion
public import UnitDistance.MixedTower.Selective.Paired
public import UnitDistance.MixedTower.Groups.Relations
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-!
# At least one prime in sixty-four is selected at a quaternionic place

A dihedral quotient witnesses the nontriviality of the marked involution.
Four parity checks per quaternionic row annihilate the selected line and
recover the four local generators independently.
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField UnitDistance.NumberFieldAnalysis
open Interface Groups Octic
open scoped Pointwise commutatorElement Classical

open DihedralGroup in
theorem marked_ne_one {G : Type} [Group G] {q : Bool} (P : Local.Presentation q G)
    (hq : q = true) : P.a₁ ^ 2 ≠ 1 := by
  subst q
  have hr : DRel true (sr 0 : DihedralGroup 8) 1 1 (r 1) := by
    constructor
    all_goals first | decide +kernel | skip
    intro x hx y hy
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      unfold Commute SemiconjBy <;> decide +kernel
  obtain ⟨φ,ha,_,_,hf⟩ := DRel.hom P hr
  intro h
  have hm := congrArg φ h
  rw [Local.Presentation.a₁,map_pow,map_commutatorElement,ha,hf,map_one] at hm
  exact (by decide +kernel : ⁅(r 1 : DihedralGroup 8),sr 0⁆^2 ≠ 1) hm

def parity (i : Fin 4) : Elementary.D 11 →* Elementary.D 4 where
  toFun x := Multiplicative.ofAdd ![x.toAdd 2 + x.toAdd 3, x.toAdd 3,
    x.toAdd 0 + x.toAdd (if i = 0 then 10 else 6), x.toAdd 0 + x.toAdd 1]
  map_one' := by apply Multiplicative.toAdd.injective; funext k; fin_cases k <;> rfl
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext k
    fin_cases k <;> simp [Matrix.cons_val] <;> abel

theorem parity_line (i : Fin 4) : line ≤ (parity i).ker := by
  apply Subgroup.zpowers_le.mpr
  rw [MonoidHom.mem_ker]
  apply Multiplicative.toAdd.injective
  funext j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem parity_label (i : Fin 4) (hq : quaternion i = true) (k : Fin 4) :
    parity i (Multiplicative.ofAdd (bits (label (dy i) k))) = Elementary.gen 4 k := by
  apply Multiplicative.toAdd.injective
  funext j
  fin_cases i <;> first | contradiction | fin_cases k <;> fin_cases j <;> decide +kernel

theorem line_index : line.index ≤ 1024 := by
  have hn : Multiplicative.ofAdd (bits 2019) ≠ (1 : Elementary.D 11) := by
    intro h
    have := congrArg (fun x : Elementary.D 11 => x.toAdd 0) h
    exact (by decide +kernel : bits 2019 0 ≠ 0) this
  let : Nontrivial line := ⟨⟨⟨_,Subgroup.mem_zpowers _⟩,1,
    fun h => hn (congrArg Subtype.val h)⟩⟩
  have ht : 2 ≤ Nat.card line := Finite.one_lt_card
  have hc := Nat.mul_le_mul_left line.index ht
  rw [line.index_mul_card,Elementary.card] at hc
  omega

theorem parity_bound {G : Type} [Group G] [Finite G] (γ : G →* Elementary.D 11)
    (L : Subgroup G) (i : Fin 4) (hi : quaternion i = true)
    (h : ∀ k : Fin 4, ∃ x ∈ L, (γ x).toAdd = bits (label (dy i) k)) :
    (line.comap γ).index ≤ 64 * ((line.comap γ).subgroupOf L).index := by
  have hline : (line.comap γ).index ≤ 1024 := by
    rw [Subgroup.index_comap]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.relIndex_dvd_index_of_normal _ _)).trans line_index
  let f := (parity i).comp (γ.comp L.subtype)
  have ht : Subgroup.closure (Set.range (Elementary.gen 4)) ≤ f.range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨k,rfl⟩
    obtain ⟨x,hx,he⟩ := h k
    refine ⟨⟨x,hx⟩,?_⟩
    change parity i (γ x) = _
    rw [← parity_label i hi k,← he]
    rfl
  rw [Elementary.gen_top] at ht
  have hker : (line.comap γ).subgroupOf L ≤ f.ker := fun _ hx => parity_line i hx
  have hc : f.ker.index ≤ ((line.comap γ).subgroupOf L).index :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
      (Subgroup.index_dvd_of_le hker)
  rw [Subgroup.index_ker,top_unique ht,Subgroup.card_top,Elementary.card] at hc
  omega

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Interface.Stage R)

attribute [local instance] Base.stage_finite Base.stage_galois stage_nf

abbrev fromCut := (stageEquiv s).toMonoidHom.comp s.p.toMonoidHom

def readLabel : Gal(s.K/B) →* Elementary.D 11 :=
  (Test.coord s.C.hn).comp (s.coord.comp (stageEquiv s).symm.toMonoidHom)

theorem readLabel_apply (x : s.H) :
    readLabel s (stageEquiv s x) = Test.coord s.C.hn (s.coord x) := by
  change Test.coord s.C.hn (s.coord ((stageEquiv s).symm (stageEquiv s x))) = _
  rw [MulEquiv.symm_apply_apply]

theorem readLabel_cut (x : Cut R.A s.L) :
    readLabel s (fromCut s x) = labelMap s.C.h s.C.hn x := by
  obtain ⟨g,rfl⟩ := s.C.onto x
  change readLabel s (stageEquiv s (s.p (s.C.q g))) = _
  rw [readLabel_apply,s.m_eq,s.read]
  exact (s.test_read g).symm

theorem many (a : Base.Γ B) (i : Fin 4) (hq : quaternion i = true) :
    Fintype.card (PrimeFiber B s.K (D.dyPlace i)) ≤ 64 *
      (Finset.univ.filter (fun P : PrimeFiber B s.K (D.dyPlace i) =>
        ∃ τ ∈ (Selective.sub s.C a).map ((stageEquiv s).toMonoidHom.comp s.p.toMonoidHom),
          τ • P.1.asIdeal = P.1.asIdeal ∧ τ ≠ 1)).card := by
  obtain ⟨P,hP⟩ := stabilizer s (D.dyPlace i)
  apply proportion P (line.comap (readLabel s)) _
    (fromCut s (shift s.C a i)) (fromCut s (ell R.A s.L i))
  · rw [← hP]
    refine ⟨s.localImage (dy i) ((R.A.data i).a₁ ^ 2),?_,rfl⟩
    change _ ∈ (s.decomp (Interface.Stage.whereAt (R := R) (dy i))).range
    rw [s.local_range]
    exact ⟨_,rfl⟩
  · change stageEquiv s (s.localImage (dy i) ((R.A.data i).a₁ ^ 2)) ≠ 1
    rw [Ne,map_eq_one_iff _ (stageEquiv s).injective,map_eq_one_iff _ (s.detect _)]
    exact marked_ne_one _ hq
  · intro u hu
    have hs : Function.Surjective (fromCut s) := (stageEquiv s).surjective.comp
      (Groups.Layer.ofCut_surj s.C.q s.C.onto s.U s.low)
    obtain ⟨w,rfl⟩ := hs u
    change readLabel s (fromCut s w) ∈ line at hu
    rw [readLabel_cut] at hu
    refine ⟨w * shifted (shift s.C a) i * w⁻¹,?_,?_⟩
    · exact conj_mem s.C.h s.C.hn _ hu (ell_mem s.C.h s.C.hn _ i hq)
    · change fromCut s _ = _
      simp only [shifted,map_mul,map_inv]
  · apply parity_bound _ _ i hq
    intro k
    refine ⟨stageEquiv s (s.m (R.a (dy i) k)),?_,?_⟩
    · rw [← hP]
      exact ⟨_,⟨Interface.Stage.letter R (dy i) k,rfl⟩,rfl⟩
    · rw [readLabel_apply,s.read]
      exact R.labels _ _

end UnitDistance.MixedTower.Selective.Depth
