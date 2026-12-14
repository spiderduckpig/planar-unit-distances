module

public import UnitDistance.MixedTower.Selective.Groups.Hit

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

def π (A : Dyadics) (L : Lifts) : SourceWords →ₜ* Cut A L :=
  (project A L).comp (completionMap sourceGen)

theorem onto_π (A : Dyadics) (L : Lifts) : Function.Surjective (π A L) :=
  (project_surjective A L).comp
    (completionMap_surjective sourceGen (FiniteFreeProTwo.isFree 11).generates_range)

namespace Sample
variable [Finite G] (s : Sample h hn r G)

theorem eval (v : SourceWords) : completedWordEvaluation G s.g v = s.out (π A L v) :=
  completedWordEvaluation_completionMap sourceGen G (s.p.comp (project A L)) v

theorem vanish (v : SourceWords) (hv : v ∈ relations A L) :
    completedWordEvaluation G s.g v = 1 := by
  rw [s.eval,show π A L v = 1 from ?_,map_one]
  change completionMap sourceGen v ∈ (project A L).toMonoidHom.ker
  rw [project_ker]
  exact Presentations.subset_closedNormalClosure _ ⟨v,hv,rfl⟩

def w : Words := fun j => (exists_literal_affine_lifts G s.g (L j)).choose

theorem affine (j : Index) (i : Fin (arity j)) :
    foxLift K G s.g (s.w j i) = completedFoxLift G s.g (L j i) :=
  (exists_literal_affine_lifts G s.g (L j)).choose_spec i

theorem values (j : Index) (i : Fin (arity j)) :
    FreeGroup.lift s.g (s.w j i) = s.f j (localGen A j i) := by
  rw [literal_affine_lifts_evaluation G s.g (L j) (s.w j) (s.affine j),s.eval,
    f,MonoidHom.comp_apply,localMap_gen]
  rfl

theorem local_words {I : Type} (p : I → Index) :
    CompletedFoxRowCoverage G s.g (fun i => Fin (arity (p i)))
      (fun i => s.w (p i)) (subfamily A L p) := by
  rintro _ ⟨j,v,hv,rfl⟩
  refine ⟨j,v,?_,?_⟩
  · change completedWordEvaluation (LocalGroup A (p j)) (localGen A (p j)) v = 1 at hv
    simp_rw [s.values]
    rw [completedWordEvaluation_naturality,hv,map_one]
  · exact completedGeneratorSubstitution_derivative_eq G s.g (L (p j)) (s.w (p j))
      (s.affine (p j)) v

def labels : Labels s.g s.w where
  χ i := (Model.component i).comp s.readBits
  gen_val i j := by
    change (s.readBits (s.g j)).toAdd i = _
    rw [s.read_gen]
    simp [Elementary.gen,Pi.single_apply]
  word_val j k i := by
    change (s.readBits (FreeGroup.lift s.g (s.w j k))).toAdd i = _
    rw [s.values,s.read_local]

abbrev pair : Fin 2 → G := Blocks.gen s.g s.w omitted

theorem common :
    foxSubstitution K G s.g (s.w omitted)
      (foxDerivative K G s.pair Short.Tame.rel) ∈
    ⨆ j : Other, globalFoxBlock G s.g (s.w j.val) := by
  have hd := completedFoxDerivative_mem_of_proTwoConsequence G s.g s.hp (others A L)
    (fun v hv => s.vanish v (others_subset A L hv)) (nativeWord L) hn
  have hb := completedRelationModule_restrict_le_blocks_of_rowCoverage G s.g
    (fun i : Other => Fin (arity i.val)) (fun i => s.w i.val)
    (others A L) (s.local_words (fun i : Other => i.val)) hd
  rw [nativeWord,completedGeneratorSubstitution_derivative_eq G s.g
    (L omitted) (s.w omitted) (s.affine omitted),completedFoxDerivative_substitution] at hb
  erw [completedFoxDerivative_word G s.pair Short.Tame.rel] at hb
  exact hb

theorem relation : Nonempty (Relation s.g s.w) := by
  have he (i : Fin 2) : s.pair i = s.f omitted (Elementary.gen 2 i) := s.values _ _
  have hs : s.pair 0 ^ 2 = 1 := by
    rw [he,←map_pow,show (Elementary.gen 2 0)^2 = 1 by
      apply Multiplicative.toAdd.injective
      ext i
      simp [pow_two,CharTwo.add_self_eq_zero],map_one]
  have hc : s.pair 1 * s.pair 0 = s.pair 0 * s.pair 1 := by
    rw [he,he,←map_mul,←map_mul,mul_comm (Elementary.gen 2 1)]
  exact relation_of_common s.labels _ (Short.Tame.cycle _ hs hc)
    (Short.Tame.first _ hs hc) (Short.Tame.second _ hs hc) s.common

def stage : Stage A G where
  g := s.g
  f := s.f
  w := s.w
  S := s.S
  U := s.band
  r := s.moveBy
  two := s.hp
  generate := s.gen
  words := s.values
  detected := s.detected
  near := s.near
  low := s.band_low
  norm := s.band_norm
  card := s.band_card
  hit := s.hit
  selected := s.selected

end Sample
end UnitDistance.MixedTower.Selective
