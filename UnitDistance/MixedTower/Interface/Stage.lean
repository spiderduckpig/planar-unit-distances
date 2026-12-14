module

public import UnitDistance.MixedTower.Interface.Stable
public import UnitDistance.MixedTower.Base.Conjugation.Signature
public import UnitDistance.MixedTower.Base.Roots
public import UnitDistance.MixedTower.Groups.Layer
public import UnitDistance.MixedTower.Groups.Frobenius

@[expose] public section
set_option maxHeartbeats 1800000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Arbitrarily large stable finite quotients

The subgroup cuts out a field inside the maximal pro-two extension.
Detection in the finite test group preserves the local groups and
the elementary quotient, along with the Frobenius order tests.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Relations Groups

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B}

structure Stage (R : Rows D) where
  P : Presentation D
  L : Lifts
  C : Covers P R.A L R.a
  U : OpenNormalSubgroup (Base.Γ B)
  low : C.q.toMonoidHom.ker ≤ (U : Subgroup (Base.Γ B))
  stable : ∀ x ∈ U, D.σ x ∈ U
  high : (U : Subgroup (Base.Γ B)) ≤
    ((detector C.h C.hn).projection.comp C.q.toMonoidHom).ker

theorem Rows.stages (R : Rows D) (n : ℕ) :
    ∃ s : Stage R, n ≤ (s.U : Subgroup (Base.Γ B)).index := by
  obtain ⟨P,L,⟨C⟩⟩ := R.realized
  obtain ⟨U,h,hl,_,hs,hh⟩ := exists_layer C.h C.hn C.q C.onto D.σ D.σ_sq (R.stable C)
    n ⊤ (le_top : C.q.toMonoidHom.ker ≤ ⊤)
  exact ⟨⟨P,L,C,U,hl,hs,hh⟩,h⟩

namespace Stage
variable {R : Rows D} (s : Stage R)

abbrev H := Groups.Layer.GroupAt s.U
abbrev K := Base.stage s.U

abbrev m := QuotientGroup.mk' (s.U : Subgroup (Base.Γ B))
abbrev p := Groups.Layer.ofCut s.C.q s.C.onto s.U s.low
abbrev coord := Groups.Layer.read s.C.h s.C.hn s.C.q s.U s.high
abbrev localImage := Groups.Layer.maps s.C.q s.C.onto s.U s.low
abbrev test := (detector s.C.h s.C.hn).projection.comp s.C.q.toMonoidHom

theorem two : IsPGroup 2 s.H := Groups.Layer.hp s.C.q s.C.onto s.U s.low

theorem m_eq (x : Base.Γ B) : s.p (s.C.q x) = s.m x :=
  Groups.Layer.ofCut_apply s.C.q s.C.onto s.U s.low x

theorem detect (j : Index) : Function.Injective (s.localImage j) :=
  Groups.Layer.local_injective s.C.h s.C.hn s.C.q s.C.onto s.U s.low s.high j

theorem test_read (g : Base.Γ B) : Test.coord s.C.hn (s.test g) = D.χ g :=
  s.C.reads (detector s.C.h s.C.hn) g

theorem read (g : Base.Γ B) : Test.coord s.C.hn (s.coord (s.m g)) = D.χ g :=
  s.test_read g

theorem order_four {n : ℕ} (h : squareTest n) (g : Base.Γ B) (hg : (D.χ g).toAdd = bits n) :
    4 ∣ orderOf (s.m g) :=
  Groups.frobenius s.C.h s.C.hn s.coord h (s.m g) (by rw [s.read,hg])

theorem nontrivial (g : Base.Γ B) (hg : D.χ g ≠ 1) : s.m g ≠ 1 := by
  intro he
  apply hg
  rw [← s.read,he,map_one,map_one]

theorem fixes (g : Base.Γ B) : s.m g = 1 ↔ ∀ x : s.K, g (x : Base.Omega B) = x := by
  have he : s.K.fixingSubgroup = (s.U : Subgroup (Base.Γ B)) :=
    InfiniteGalois.fixingSubgroup_fixedField (⟨s.U,s.U.isClosed⟩ : ClosedSubgroup (Base.Γ B))
  rw [show s.m g = 1 ↔ g ∈ (s.U : Subgroup (Base.Γ B)) from QuotientGroup.eq_one_iff g,← he,
    IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h x
    exact h x x.property
  · intro h x hx
    exact h ⟨x,hx⟩

theorem elementary : D.elementary ≤ s.K := by
  intro x hx
  apply (IntermediateField.mem_fixedField_iff _ _).mpr
  intro g hg
  have he : D.χ g = 1 := by
    rw [← s.test_read,show s.test g = 1 from s.high hg,map_one]
  have hm : g ∈ D.elementary.fixingSubgroup := by rw [← D.χ_fixing]; exact he
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hm x hx

theorem index : Module.finrank B s.K = (s.U : Subgroup (Base.Γ B)).index := by
  let : FiniteDimensional B s.K := Base.stage_finite s.U
  rw [IntermediateField.finrank_eq_fixingSubgroup_index]
  exact congrArg Subgroup.index (show s.K.fixingSubgroup = (s.U : Subgroup (Base.Γ B)) from
    InfiniteGalois.fixingSubgroup_fixedField (⟨s.U,s.U.isClosed⟩ : ClosedSubgroup (Base.Γ B)))

theorem signature :
    ∃ f : s.K →+* ℂ, ∃ c : Gal(s.K/ℚ),
      NumberField.ComplexEmbedding.IsConj f c ∧
      67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(s.K/ℚ))).index ∧
      ∀ x : B, c (algebraMap B _ x) = algebraMap B _ (D.j x) :=
  D.signature s.U s.stable s.C.h s.C.hn s.test s.high s.test_read

theorem roots : ∃ a r : s.K, a ^ 2 = -2 ∧ r ^ 2 = 3 := by
  let j := IntermediateField.inclusion s.elementary
  obtain ⟨x,hx⟩ := D.elementary_isSquare_neg_two
  obtain ⟨y,hy⟩ := D.elementary_isSquare_three
  refine ⟨j x,j y,?_,?_⟩
  · rw [sq,← map_mul,← hx,map_neg,map_ofNat]
  · rw [sq,← map_mul,← hy,map_ofNat]

end Stage
end UnitDistance.MixedTower.Interface
