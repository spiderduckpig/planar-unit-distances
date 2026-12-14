module

public import UnitDistance.MixedTower.Selective.Groups.Literal
public import UnitDistance.MixedTower.Selective.Groups.Flow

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

theorem act_boundary {I D : Type} [Fintype I] [Group D] (f : D →* G) (g : I → D)
    (v : I → R D) :
    foxMap K G (fun i => f (g i)) (act f 1 v) = induced K D f (foxMap K D g v) := by
  simp [foxMap,act,map_sum]

theorem push_row {I : Type} [Fintype I] (g : Letters → G) (w : I → FreeGroup Letters)
    (m : R G) (v : I → R G) :
    m • foxSubstitution K G g w v = foxSubstitution K G g w (m • v) :=
  (map_smul (foxSubstitutionAlgebra K G g w) m v).symm

namespace Sample
variable [Finite G] (s : Sample h hn r G)

theorem local_pull (j : Index) (x : LocalGroup A j) :
    ∃ u : CompletedWords (Fin (arity j)),
      π A L (completedGeneratorSubstitution (L j) u) = localMap A L j x ∧
      completedWordEvaluation G (Blocks.gen s.g s.w j) u = s.f j x := by
  obtain ⟨v,rfl⟩ := local_surjective A j x
  refine ⟨wordCompletion _ v,?_,?_⟩
  · have he : (localMap A L j).comp (FreeGroup.lift (localGen A j)) =
        (project A L).toMonoidHom.comp (FreeGroup.lift (localWord L j)) := by
      apply FreeGroup.ext_hom
      intro i
      simp [localMap_gen]
    change project A L (completionMap sourceGen _) = _
    rw [completionMap_generatorSubstitution,completionMap_word]
    exact (DFunLike.congr_fun he v).symm
  · have he : FreeGroup.lift (Blocks.gen s.g s.w j) =
        (s.f j).comp (FreeGroup.lift (localGen A j)) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
      exact s.values _ _
    rw [completedWordEvaluation_word,he]
    rfl

variable {a : Block G} {X : Family G} (hX : ∀ j, s.stage.major a X j)
include hX

theorem pull (j : Index) {x : LocalGroup A j} {m : R G} (hm : m ∈ a.M)
    (u : CompletedWords (Fin (arity j)))
    (hu : completedWordEvaluation G (Blocks.gen s.g s.w j) u = s.f j x)
    {v : Fin (arity j) → R (LocalGroup A j)} (hv : foxMap K _ (localGen A j) v = letter x)
    (hmv : act (s.f j) m v ∈ X j) :
    m • completedFoxDerivative G s.g (completedGeneratorSubstitution (L j) u) ∈
      (bundle X).map (total s.g s.w) := by
  let z := completedFoxDerivative G (Blocks.gen s.g s.w j) u
  have hc : z - act (s.f j) 1 v ∈ cycles (Blocks.gen s.g s.w j) := by
    rw [mem_cycles,map_sub]
    have he : Blocks.gen s.g s.w j = (fun i => s.f j (localGen A j i)) := funext (s.values j)
    have hd : foxMap K G (Blocks.gen s.g s.w j) z = letter (s.f j x) := by
      unfold z
      rw [completedFoxDerivative_fundamental,hu]
      rfl
    rw [hd,he,act_boundary,hv]
    simp [letter]
  have hmz : m • z ∈ X j := by
    have hs := s.stage.translate hX hm j hc
    rw [smul_sub,←act_mul,mul_one] at hs
    simpa using (X j).add_mem hs hmv
  rw [completedGeneratorSubstitution_derivative_eq G s.g (L j) (s.w j) (s.affine j),
    completedFoxDerivative_substitution,push_row]
  exact total_mem j hmz

theorem flow_kernel (u : SourceWords) (hu : π A L u = 1) :
    flow s.g a u ∈ (bundle X).map (total s.g s.w) := by
  have hu' : completionMap sourceGen u ∈ (project A L).toMonoidHom.ker := hu
  rw [project_ker] at hu'
  have hv := completedFoxDerivative_mem_of_proTwo_normalClosure sourceGen
    (FiniteFreeProTwo.isFree 11) G s.hp s.g (relations A L) s.vanish u hu'
  have hi := completedRelationModule_restrict_le_blocks_of_rowCoverage G s.g
    (fun j : Index => Fin (arity j)) s.w (relations A L) (s.local_words id) hv
  let Z := ((bundle X).map (total s.g s.w)).comap (scale Letters a.e)
  change completedFoxDerivative G s.g u ∈ Z
  refine (show (⨆ j, globalFoxBlock G s.g (s.w j)) ≤ Z from iSup_le ?_) hi
  rintro j _ ⟨v,hv,rfl⟩
  change a.e • foxSubstitution K G s.g (s.w j) v ∈ (bundle X).map (total s.g s.w)
  rw [push_row]
  have hm : a.e ∈ a.M := by simpa using a.mul_mem_M 1
  exact total_mem j (s.stage.translate hX hm j hv)

end Sample
end UnitDistance.MixedTower.Selective
