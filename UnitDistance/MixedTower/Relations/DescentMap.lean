module

public import UnitDistance.MixedTower.Relations.Presentation

@[expose] public section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-!
# Realization and mapping property of the cut

Descend the abstract cut to the arithmetic pro-two group. A map out of
the arithmetic group factors through this cut as soon as its values on
the local letters factor through the corresponding marked local groups.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open ProCGroups ProCGroups.ProC ProCGroups.Presentations
open Groups GroupAugmentation Octic

variable {G P : Type} [Group G] [Group P]
  [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Finite P]

abbrev Disc (P : Type) [Group P] [Finite P] := ProfiniteGrp.ofFiniteGrp (FiniteGrp.of P)

theorem finite_word {I : Type} [Fintype I] [TopologicalSpace I] [DiscreteTopology I]
    (x : I → P) (φ : P →* G) (w : CompletedWords I) :
    completionMap (fun k => φ (x k)) w = φ (completedWordEvaluation P x w) := by
  let y : I → Disc P := x
  let π : Disc P →ₜ* Disc P := ContinuousMonoidHom.id _
  let u : Disc P →ₜ* G := ⟨φ,continuous_of_discreteTopology⟩
  have hp : completedWordEvaluation P x w = completionMap y w :=
    completedWordEvaluation_completionMap y P π w
  rw [hp]
  exact (completionMap_comp_continuous y u w).symm

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B}
  {A : Dyadics} {L : Lifts}

structure Covers (P : Presentation D) (A : Dyadics) (L : Lifts)
    (a : Presentation.LettersAt (B := B)) where
  h : Realizes L
  hn : Native A L
  q : Base.Γ B →ₜ* Cut A L
  onto : Function.Surjective q
  marked : ∀ j k, P.π (localWord L j k) = a j k
  triangle : ∀ s, q (P.π s) = project A L s

namespace Presentation
variable (P : Presentation D) (a : LettersAt (B := B))

theorem cover (h : Realizes L) (hh : ∀ j, Hit A L P.π P.vec j)
    (hm : ∀ j k, P.π (localWord L j k) = a j k)
    (ht : FreeGroup.lift (a omitted) Short.Tame.rel = 1) :
    Nonempty (Covers P A L a) := by
  have hg := P.generated A L h hh
  have hn : Native A L := by
    apply Generated.native A L P.π hg
    rw [nativeWord,completionMap_generatorSubstitution,completionMap_comp_continuous]
    have ha : (fun i => P.π (completionMap sourceGen (L omitted i))) = a omitted :=
      funext (hm omitted)
    erw [ha,completionMap_word]
    exact ht
  have hk : ∀ s, P.π s = 1 → project A L s = 1 := by
    intro s hs
    exact (QuotientGroup.eq_one_iff s).mpr (Generated.le_cut A L P.π hg hs)
  obtain ⟨q,hq⟩ := pullback P.π (ContinuousMonoidHom.id _) (project A L) P.onto hk
  have htri (s) : q (P.π s) = project A L s := hq _ s rfl
  refine ⟨h,hn,q,?_,hm,htri⟩
  intro y
  obtain ⟨s,rfl⟩ := project_surjective A L y
  exact ⟨_,htri s⟩

end Presentation

namespace Covers
variable {P : Presentation D} {a : Presentation.LettersAt (B := B)} (C : Covers P A L a)

theorem gen (j : Index) (k : Fin (arity j)) :
    C.q (a j k) = localMap A L j (localGen A j k) := by
  rw [← C.marked, C.triangle,localMap_gen]

theorem reads {P' : Type} [Group P'] [Finite P'] (T : Model A L P') (g : Base.Γ B) :
    T.elementary (C.q g) = D.χ g := by
  obtain ⟨s,rfl⟩ := P.onto g
  obtain ⟨w,rfl⟩ := completionMap_surjective sourceGen (FiniteFreeProTwo.isFree 11).generates_range s
  rw [C.triangle]
  change T.coord (T.lift (completionMap sourceGen w)) = P.vec (completionMap sourceGen w)
  rw [← completedWordEvaluation_completionMap, P.vec_word]
  simp_rw [T.lift_gen]
  rw [← completedWordEvaluation_naturality]
  simp_rw [T.read]

theorem universal (r : Base.Γ B →ₜ* G)
    (he : ∀ j, ∃ f : LocalGroup A j →* G, ∀ k, r (a j k) = f (localGen A j k)) :
    C.q.toMonoidHom.ker ≤ r.toMonoidHom.ker := by
  have hle : Groups.kernel A L ≤ (r.comp P.π).toMonoidHom.ker := by
    apply closedNormalClosure_le_closed_normal (ProCGroups.ContinuousMonoidHom.isClosed_ker _)
    rintro _ ⟨_,⟨j,w,hw,rfl⟩,rfl⟩
    obtain ⟨f,hf⟩ := he j
    change r (P.π (completionMap sourceGen (completedGeneratorSubstitution (L j) w))) = 1
    rw [completionMap_generatorSubstitution,completionMap_comp_continuous,
      completionMap_comp_continuous]
    have hz : (fun i => r (P.π (completionMap sourceGen (L j i)))) =
        fun i => f (localGen A j i) := by
      funext i
      rw [show P.π (completionMap sourceGen (L j i)) = _ from C.marked j i,hf]
    change completedWordEvaluation (LocalGroup A j) (localGen A j) w = 1 at hw
    rw [hz, finite_word (localGen A j) f,hw,map_one]
  intro x hx
  obtain ⟨s,rfl⟩ := P.onto x
  change C.q (P.π s) = 1 at hx
  rw [C.triangle] at hx
  exact hle ((QuotientGroup.eq_one_iff s).mp hx)

end Covers
end UnitDistance.MixedTower.Relations
