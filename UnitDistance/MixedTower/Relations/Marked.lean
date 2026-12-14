module

public import UnitDistance.MixedTower.Relations.DescentMap

@[expose] public section
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-!
# Local input to the presentation

The six non-omitted places use the obstruction at a marked Artin
element. At the omitted place only the arithmetic tame identity is
required. For any compatible local map the action on the entire
absolute group is then fixed by the letters.
-/

noncomputable section
namespace UnitDistance.MixedTower.Relations
open Groups GroupAugmentation Octic

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B}
  {A : Dyadics} {L : Lifts}
  {a : Presentation.LettersAt (B := B)}

def Marked (D : Base.Data B) (A : Dyadics) (j : Place)
    (y : Len j → Base.Γ B) : Prop :=
  ∀ P : Presentation D, ∀ L : Lifts, Realizes L →
    (∀ k, P.π (localWord L (place j) k) = y k) → Hit A L P.π P.vec j

theorem marked (D : Base.Data B) (A : Dyadics) (j : Place)
    {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]
    (x : Len j → Y) (hx : Generates x) (hb : BlocksLift j x)
    (ρ : Y →ₜ* Base.Γ B) (δ : Y →ₜ* Disc (LocalGroup A (place j)))
    (hδ : ∀ k, δ (x k) = localGen A (place j) k) :
    Marked D A j (fun k => ρ (x k)) := by
  intro P L h hπ
  exact hit A L P.π P.vec j (has_basis B (Base.S B)) (P.reads h) P.vec_zero
    x hx hb ρ δ hπ hδ

theorem realize (D : Base.Data B) (A : Dyadics) (a : Presentation.LettersAt (B := B))
    (hl : Presentation.Labelled (D := D) a)
    (h : ∀ j, Marked D A j (a (place j)))
    (ht : a omitted (1 : Fin 2) * a omitted (0 : Fin 2) = a omitted (0 : Fin 2) ^ 5 * a omitted (1 : Fin 2)) :
    ∃ (P : Presentation D) (L : Lifts), Nonempty (Covers P A L a) := by
  obtain ⟨P⟩ := exists_presentation D
  obtain ⟨L,hr,hm⟩ := Presentation.lifts a hl P
  refine ⟨P,L,P.cover a hr (fun j => h j P L hr (hm _)) hm ?_⟩
  simp only [Short.Tame.rel,Short.Tame.φ,Short.Tame.τ,map_mul,map_inv,map_pow,
    FreeGroup.lift_apply_of]
  exact mul_inv_eq_one.mpr ht

namespace Covers
local instance (A : Dyadics) (L : Lifts) : TotallyDisconnectedSpace (Cut A L) :=
  ProCGroups.totallyDisconnectedSpace_quotient_closedNormal _ (kernel_closed A L)

variable {P : Presentation D} (C : Covers P A L a)
    {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [CompactSpace Y] [T2Space Y] [TotallyDisconnectedSpace Y]

theorem local_eq (j : Index) (x : Fin (arity j) → Y) (hx : Generates x)
    (ρ : Y →ₜ* Base.Γ B) (δ : Y →ₜ* Disc (LocalGroup A j))
    (hρ : ∀ k, ρ (x k) = a j k) (hδ : ∀ k, δ (x k) = localGen A j k)
    (y : Y) : C.q (ρ y) = localMap A L j (δ y) := by
  let : Finite (Disc (LocalGroup A j)) := inferInstanceAs (Finite (LocalGroup A j))
  obtain ⟨w,h1,h2⟩ := hx.simultaneous ρ δ (has_basis B (Base.S B)) (localIsTwo A j) y
  rw [← h1,← h2,completionMap_comp_continuous,completionMap_comp_continuous,
    completionMap_comp_continuous]
  have he : (fun k => C.q (ρ (x k))) =
      fun k => localMap A L j (localGen A j k) := by
    funext k
    rw [hρ,C.gen]
  rw [he,finite_word (localGen A j) (localMap A L j)]
  congr 1
  let u : Disc (LocalGroup A j) →ₜ* Disc (LocalGroup A j) := ContinuousMonoidHom.id _
  have hg := completedWordEvaluation_completionMap (fun i => δ (x i)) (LocalGroup A j) u w
  have he' : (fun i => u (δ (x i))) = localGen A j := funext hδ
  rw [he'] at hg
  exact hg

theorem stable (σ : Base.Γ B ≃ₜ* Base.Γ B)
    (h : ∀ j, ∃ f : LocalGroup A j →* Cut A L, ∀ k,
      C.q (σ (a j k)) = f (localGen A j k)) :
    ∀ x, C.q x = 1 → C.q (σ x) = 1 := by
  intro x hx
  let r : Base.Γ B →ₜ* Cut A L :=
    C.q.comp (⟨σ.toMonoidHom,σ.continuous⟩ : Base.Γ B →ₜ* Base.Γ B)
  exact C.universal r h hx

end Covers
end UnitDistance.MixedTower.Relations
