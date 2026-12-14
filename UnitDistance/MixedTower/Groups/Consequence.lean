module

public import UnitDistance.MixedTower.Groups.Relations
public import UnitDistance.MixedTower.Groups.Model
public import UnitDistance.Octic.Group.Word

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-!
# Consequences of the native tame relation in arbitrary finite tests

The abelian quotient at the omitted place only needs the two squares.
Commutativity follows from the other places via the native relation.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic

variable {P : Type} [Group P] [Finite P]

theorem consequence {S : Set SourceWords} {r : SourceWords} (h : CompletedProTwoConsequence S r)
    (hp : IsPGroup 2 P) (g : Letters → P)
    (hs : ∀ w ∈ S, completedWordEvaluation P g w = 1) :
    completedWordEvaluation P g r = 1 := by
  let L := FreeGroup.lift g
  have hsrc : IsPGroup 2 (FreeGroup Letters ⧸ L.ker) :=
    (hp.to_subgroup L.range).of_equiv (QuotientGroup.quotientKerEquivRange L).symm
  letI : Finite (FreeGroup Letters ⧸ L.ker) :=
    Finite.of_equiv L.range (QuotientGroup.quotientKerEquivRange L).symm.toEquiv
  have e (w : SourceWords) :
      completedFiniteMap (FreeGroup Letters ⧸ L.ker) (QuotientGroup.mk' L.ker) w = 1 ↔
        completedWordEvaluation P g w = 1 := by
    rw [completedWordEvaluation_eq_finiteMap]
    obtain ⟨u,hu,hv⟩ := exists_word_matching_pair
      (FreeGroup Letters ⧸ L.ker) P (QuotientGroup.mk' L.ker) L w
    rw [← hu]
    change _ ↔ completedFiniteMap P L w = 1
    rw [← hv]
    exact QuotientGroup.eq_one_iff u
  exact (e r).mp (h L.ker hsrc (fun s h' => (e s).mpr (hs s h')))

theorem substitution {κ : Type} [Fintype κ] [TopologicalSpace κ] [DiscreteTopology κ]
    (g : Letters → P) (l : κ → SourceWords) (w : CompletedWords κ) :
    completedWordEvaluation P g (completedGeneratorSubstitution l w) =
      completedWordEvaluation P (fun i => completedWordEvaluation P g (l i)) w := by
  obtain ⟨v,hv⟩ := exists_literal_affine_lifts P g l
  have he := literal_affine_lifts_evaluation P g l v hv
  have ha := completedGeneratorSubstitution_affine_eq P g l v hv w
  have hd := congrArg (fun x : FoxAffine (ZMod 2) P (ι := Letters) => x.right) ha
  change completedWordEvaluation P g (completedGeneratorSubstitution l w) =
    completedWordEvaluation P g (completedSubstitution v w) at hd
  rw [hd,completedWordEvaluation_substitution]
  simp_rw [he]

abbrev Family (P : Type) := ∀ j : Index, Fin (arity j) → P

def evalFamily (L : Lifts) (g : Letters → P) : Family P :=
  fun j k => completedWordEvaluation P g (L j k)

structure Partial (X : Family P) : Prop where
  dyadic : ∀ i, DRel (quaternion i) (X (dy i) (0 : Fin 4)) (X (dy i) (1 : Fin 4)) (X (dy i) (2 : Fin 4)) (X (dy i) (3 : Fin 4))
  tameSq : ∀ i (k : Fin 2), X (tame i) k ^ 2 = 1
  pair : ∀ i, i ≠ 1 → Commute (X (tame i) (0 : Fin 2)) (X (tame i) (1 : Fin 2))
  cyclic : ∀ i, X (seven i) (0 : Fin 1) ^ 2 = 1

variable {A : Dyadics} {L : Lifts}

theorem Partial.maps (A : Dyadics) {X : Family P} (h : Partial X) (j : Index)
    (hc : j = omitted → Commute (X omitted (0 : Fin 2)) (X omitted (1 : Fin 2))) :
    ∃ φ : LocalGroup A j →* P, ∀ k, φ (localGen A j k) = X j k := by
  rcases j with i | i | i
  · obtain ⟨φ,ha,hb,hc,hf⟩ := (h.dyadic i).hom (A.data i)
    refine ⟨φ,?_⟩
    intro k
    change Fin 4 at k
    fin_cases k
    · exact ha
    · exact hb
    · exact hc
    · exact hf
  · have hpair : Commute (X (tame i) (0 : Fin 2)) (X (tame i) (1 : Fin 2)) := by
      by_cases he : i = 1
      · subst i; exact hc rfl
      · exact h.pair i he
    have e : ∀ k l : Fin 2, Commute (X (tame i) k) (X (tame i) l) := by
      intro k l
      fin_cases k <;> fin_cases l <;> first | exact Commute.refl _ | exact hpair | exact hpair.symm
    exact ⟨Word.elementary (X (tame i)) (h.tameSq i) e,
      Word.elementary_gen (X (tame i)) (h.tameSq i) e⟩
  · have hs (k : Fin 1) : X (seven i) k ^ 2 = 1 := by fin_cases k; exact h.cyclic i
    have e (k l : Fin 1) : Commute (X (seven i) k) (X (seven i) l) := by
      rw [Subsingleton.elim k l]
    exact ⟨Word.elementary (X (seven i)) hs e,Word.elementary_gen (X (seven i)) hs e⟩

theorem omitted_comm (hn : Native A L) (hp : IsPGroup 2 P) (g : Letters → P)
    (h : Partial (evalFamily L g)) :
    Commute (evalFamily L g omitted (0 : Fin 2)) (evalFamily L g omitted (1 : Fin 2)) := by
  have ho (w) (hw : w ∈ others A L) : completedWordEvaluation P g w = 1 := by
    obtain ⟨j,s,hs,rfl⟩ := hw
    obtain ⟨φ,hφ⟩ := h.maps A j.val (fun e => (j.property e).elim)
    change completedWordEvaluation (LocalGroup A j.val) (localGen A j.val) s = 1 at hs
    rw [substitution]
    change completedWordEvaluation P (evalFamily L g j.val) s = 1
    rw [← funext hφ,completedWordEvaluation_naturality,hs,map_one]
  have he := consequence hn hp g ho
  erw [nativeWord,substitution,completedWordEvaluation_word] at he
  let y : Fin 2 → P := evalFamily L g omitted
  have h5 := Short.Tame.five y (h.tameSq 1 0)
  change FreeGroup.lift y Short.Tame.rel = 1 at he
  rw [Short.Tame.rel,map_mul,map_inv,mul_inv_eq_one,map_mul,map_mul,
    h5,Short.Tame.τ,Short.Tame.φ,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of] at he
  exact he.symm

end UnitDistance.MixedTower.Groups
