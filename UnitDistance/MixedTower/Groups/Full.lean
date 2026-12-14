module

public import UnitDistance.MixedTower.Groups.Family
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
set_option autoImplicit false

/-! # Interpolating on a list of full row rank -/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Submodule Module

variable {A B : Type} [AddCommGroup A] [Module (ZMod 2) A]
local notation "K" => ZMod 2

def spanList (s : List A) : Submodule K A := span K {x | x ∈ s}

def Full (s : List A) : Prop := s.length ≤ finrank K (spanList s)

theorem spanList_map (s : List B) (f : B → A) :
    spanList (s.map f) = span K (Set.range (fun i => f (s.get i))) := by
  unfold spanList
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,List.mem_map,Set.mem_range]
  simp only [List.mem_iff_get]
  exact ⟨fun ⟨b,⟨i,e⟩,h⟩ => ⟨i,by rw [e,h]⟩,
    fun ⟨i,h⟩ => ⟨s.get i,⟨i,rfl⟩,h⟩⟩

theorem interpolate {s : List B} {f : B → A} (h : Full (s.map f)) (b : B → K) :
    ∃ l : A →ₗ[K] K, ∀ i ∈ s, l (f i) = b i := by
  let v (i : Fin s.length) := f (s.get i)
  have hi : LinearIndependent K v := by
    apply linearIndependent_iff_card_le_finrank_span.mpr
    rw [Fintype.card_fin]
    unfold Full at h
    rw [List.length_map,spanList_map] at h
    exact h
  obtain ⟨r,hr⟩ := LinearMap.exists_leftInverse_of_injective _
    (linearIndependent_iff_ker.mp hi)
  let u (i : Fin s.length) := b (s.get i)
  refine ⟨(Finsupp.linearCombination K u).comp r,?_⟩
  intro i hi
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
  have e := LinearMap.congr_fun hr (Finsupp.single j 1)
  simp only [LinearMap.comp_apply,Finsupp.linearCombination_single,one_smul,
    LinearMap.id_apply] at e
  change Finsupp.linearCombination K u (r (v j)) = _
  rw [e,Finsupp.linearCombination_single,one_smul]

variable [FiniteDimensional K A]

theorem Full.spans {s : List A} (h : Full s) (he : s.length = finrank K A) :
    spanList s = ⊤ :=
  Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (he ▸ h))

omit [FiniteDimensional K A] in
theorem zero_on_spanning {s : List A} (h : spanList s = ⊤) (f : A →ₗ[K] K)
    (hz : ∀ x ∈ s, f x = 0) : f = 0 := by
  have hm : spanList s ≤ LinearMap.ker f := (span_le.mpr fun _ hx => hz _ hx)
  rw [h] at hm
  exact LinearMap.ker_eq_top.mp (top_unique hm)

end UnitDistance.MixedTower.Groups
