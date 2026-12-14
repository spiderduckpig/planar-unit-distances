module

public import UnitDistance.MixedTower.Selective.Groups.Pull

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open Groups.Blocks
open FilteredHilbert

variable {G : Type} [Group G]
open ProCGroups
variable {A : Dyadics} {L : Lifts} {h : Realizes L} {hn : Native A L} {r : Fin 4 → Cut A L}

namespace Sample
variable [Finite G] (s : Sample h hn r G)

variable {a : Block G} (ha : a.Fits ⊥ s.S)
variable {X : Family G} (hX : ∀ j, s.stage.major a X j)
  (hY : ∀ i, quaternion i = true → s.stage.extra a X i)

include ha hX hY

theorem flow_selected {x : Cut A L} (hx : Selective.selected h hn r x) :
    x ∈ (goodWords s.g s.hp ha ((bundle X).map (total s.g s.w))).map
      (π A L).toMonoidHom := by
  have hn' : s.out x ∈ s.S :=
    ⟨x,Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx),rfl⟩
  obtain ⟨y,hy,i,hi,rfl⟩ := hx
  obtain ⟨v,hv,hv'⟩ := hY i hi
  obtain ⟨u,hu,hu'⟩ := s.local_pull (dy i) (rotor A (dy i))
  obtain ⟨z,hz⟩ := onto_π A L (y * r i)
  let w := completedGeneratorSubstitution (L (dy i)) u
  have hp : π A L (z*w*z⁻¹) = y * shifted r i * y⁻¹ := by
    rw [map_mul,map_mul,map_inv,hz,show π A L w = ell A L i from hu,shifted]
    group
  have he : completedWordEvaluation G s.g (z*w*z⁻¹) ∈ s.S := by
    rw [s.eval,hp]
    exact hn'
  refine ⟨z*w*z⁻¹,⟨he,?_⟩,hp⟩
  change flow s.g a (z*w*z⁻¹) ∈ (bundle X).map (total s.g s.w)
  rw [flow_conj s.g s.hp ha z w he,s.eval,hz,map_mul,←delta_mul,←mul_assoc]
  have hm : a.e * delta K (s.out y) ∈ a.part s.band :=
    a.mem_part.mpr ⟨_,pool.basic (show s.out y ∈ s.band from ⟨y,hy,rfl⟩),rfl⟩
  exact s.pull hX (dy i) (a.right_M (a.mul_mem_M _) _) u hu' hv (hv' _ hm)

theorem flow_all (w : SourceWords) (hw : completedWordEvaluation G s.g w ∈ s.S) :
    flow s.g a w ∈ (bundle X).map (total s.g s.w) := by
  let Z := (bundle X).map (total s.g s.w)
  let B := goodWords s.g s.hp ha Z
  have hc : IsClosed (B : Set SourceWords) := goodWords_closed s.g s.hp ha Z
  have hle : N h hn r ≤ B.map (π A L).toMonoidHom := by
    refine N_le h hn r ?_ (fun x hx => s.flow_selected ha hX hY hx)
    exact (π A L).continuous.isClosedMap _ hc
  rw [s.eval] at hw
  obtain ⟨x,hx,he⟩ := hw
  have hk : x⁻¹ * π A L w ∈ N h hn r := by
    apply s.small
    change s.out (x⁻¹ * π A L w) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hπ : π A L w ∈ N h hn r := by simpa using (N h hn r).mul_mem hx hk
  obtain ⟨z,hz,hz'⟩ := hle hπ
  have hz0 : π A L (z⁻¹*w) = 1 := by
    rw [map_mul,map_inv,show π A L z = π A L w from hz',inv_mul_cancel]
  have hb : z⁻¹*w ∈ B := by
    refine ⟨?_,s.flow_kernel hX _ hz0⟩
    rw [s.eval,hz0,map_one]
    exact s.S.one_mem
  have hb' : w ∈ B := by simpa using B.mul_mem hz hb
  exact hb'.2

omit ha hX hY in
theorem covers : s.stage.covers := by
  intro a ha X hX hY
  change a.loops s.g ≤ (bundle X).map (total s.g s.w)
  apply Block.Fits.loops_le s.g s.hp ha s.gen
  · intro v hv
    let Z := ((bundle X).map (total s.g s.w)).comap (scale Letters a.e)
    change v ∈ Z
    rw [cycles,foxKernel_eq_span_derivatives K G s.g s.gen] at hv
    refine (Submodule.span_le.mpr ?_ : Submodule.span K _ ≤ Z) hv
    rintro _ ⟨u,hu,rfl⟩
    have hh := s.flow_all ha hX hY (wordCompletion _ u) (by
      rw [completedWordEvaluation_word,hu]
      exact s.S.one_mem)
    rw [flow,completedFoxDerivative_word] at hh
    exact hh
  · intro x hx
    obtain ⟨y,hy⟩ := s.onto x
    obtain ⟨w,hw⟩ := onto_π A L y
    have he : completedWordEvaluation G s.g w = x := by rw [s.eval,hw]; exact hy
    refine ⟨completedFoxDerivative G s.g w,?_,s.flow_all ha hX hY w (he.symm ▸ hx)⟩
    rw [completedFoxDerivative_fundamental,he]
    rfl

omit ha hX hY in
include s in
theorem impossible : False := by
  obtain ⟨u⟩ := s.relation
  exact s.stage.obstruction s.labels u s.covers

end Sample
end UnitDistance.MixedTower.Selective
