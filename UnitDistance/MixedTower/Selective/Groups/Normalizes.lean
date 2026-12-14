module

public import UnitDistance.MixedTower.Selective.Groups.Definitions

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L) (r : Fin 4 → Cut A L)

theorem N_le {B : Subgroup (Cut A L)} (hb : IsClosed (B : Set (Cut A L)))
    (hs : selected h hn r ⊆ B) : N h hn r ≤ B :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).mpr hs) hb

theorem N_closed : IsClosed (N h hn r : Set (Cut A L)) :=
  Subgroup.isClosed_topologicalClosure _

theorem conj_mem {u x : Cut A L} (hu : u ∈ U h hn) (hx : x ∈ N h hn r) :
    u * x * u⁻¹ ∈ N h hn r := by
  change x ∈ (N h hn r).comap (MulAut.conj u).toMonoidHom
  refine N_le h hn r ?_ ?_ hx
  · exact (N_closed h hn r).preimage
      (show Continuous (fun z : Cut A L => u * z * u⁻¹) by fun_prop)
  rintro x ⟨v,hv,i,hi,rfl⟩
  apply Subgroup.le_topologicalClosure
  apply Subgroup.subset_closure
  refine ⟨u*v,Subgroup.mul_mem _ hu hv,i,hi,?_⟩
  change u * (v * _ * v⁻¹) * u⁻¹ = _
  simp only [mul_inv_rev,mul_assoc]

theorem U_normalizes : U h hn ≤ Subgroup.normalizer (N h hn r) :=
  Subgroup.le_normalizer_iff.mpr (fun _ hu _ hx => conj_mem h hn r hu hx)

theorem ell_dimension (i : Fin 4) :
    ell A L i ∈ dimensionSubgroup (ZMod 2) (Cut A L) 4 := by
  unfold ell Local.Presentation.a₁
  rw [map_pow,map_commutatorElement]
  exact square_mem (ZMod 2) _ (n := 2)
    (commutator_mem (ZMod 2) _ (m := 1) (n := 1) (by simp) (by simp))

variable {P : Type} [Group P] [TopologicalSpace P] [DiscreteTopology P]

theorem map_N_le (f : Cut A L →ₜ* P) {B : Subgroup P}
    (hs : ∀ u ∈ U h hn, ∀ i : Fin 4, quaternion i = true →
      f u * f (shifted r i) * (f u)⁻¹ ∈ B) :
    (N h hn r).map f.toMonoidHom ≤ B := by
  apply Subgroup.map_le_iff_le_comap.mpr
  refine N_le h hn r ?_ ?_
  · exact (isClosed_discrete (B : Set P)).preimage f.continuous
  rintro _ ⟨u,hu,i,hi,rfl⟩
  change f (u * _ * u⁻¹) ∈ B
  simpa only [map_mul,map_inv] using hs u hu i hi

theorem map_N_dimension (f : Cut A L →ₜ* P) :
    (N h hn r).map f.toMonoidHom ≤ dimensionSubgroup (ZMod 2) P 4 := by
  apply map_N_le h hn r
  intro u _ i _
  have he : f (shifted r i) ∈ dimensionSubgroup (ZMod 2) P 4 :=
    map_dimensionSubgroup_le (ZMod 2) _ f.toMonoidHom _ ⟨_,Subgroup.Normal.conj_mem inferInstance _ (ell_dimension i) (r i),rfl⟩
  exact Subgroup.Normal.conj_mem inferInstance _ he _

end UnitDistance.MixedTower.Selective
