module

public import UnitDistance.MixedTower.Selective.Output

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open NumberField UnitDistance.NumberFieldAnalysis GroupAugmentation Octic Groups
open Interface Depth IntermediateField
open scoped Interface.Stage Pointwise commutatorElement Classical

attribute [local instance] Base.stage_finite Base.stage_galois
variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
  (s : Stage R) (a : Base.Γ B)

/-!
# From the coset index to an unbounded sequence of fields

At every size we choose a stable open normal subgroup retaining the
detector and distinguishing enough cosets. The bound is on the degree
of the selected field, not merely that of the ambient Galois extension.
-/

open Filter
structure Sequence where
  K : ℕ → Type
  [field : ∀ n, Field (K n)]
  [nf : ∀ n, NumberField (K n)]
  φ : ∀ n, K n →+* ℂ
  c : ∀ n, Gal(K n / ℚ)
  growth : Tendsto (fun n => Module.finrank ℚ (K n)) atTop atTop
  layer : ∀ n, Output (K n) (φ n) (c n)

attribute [instance] Sequence.field Sequence.nf

theorem sequence_of_index {P : Relations.Presentation D} {L : Groups.Lifts}
    (C : Relations.Covers P R.A L R.a) (ha : Paired R a)
    (h₀ : DeepRow (R.r 0)) (h₂ : DeepRow (R.r 2))
    (hi : Infinite (Cut R.A L ⧸ sub C a)) : Nonempty Sequence := by
  have ht (n : ℕ) : ∃ s : Stage R, n + 2^19 ≤ Module.finrank B (selectedField s a) := by
    obtain ⟨W,hw,hs,hv,hn⟩ := large_layer C.h C.hn C.q C.onto D.σ D.σ_sq (R.stable C)
      (shift C a) hi (n + 2^19)
    let s : Stage R := ⟨P,L,C,W,hw,hs,hv⟩
    exact ⟨s,(degree s a).symm ▸ hn⟩
  choose t ht using ht
  refine ⟨⟨fun n => selectedField (t n) a, fun n => selectedEmb (t n) a,
    fun n => selectedConj (t n) a ha,?_,fun n => output (t n) a ha h₀ h₂
      ((Nat.le_add_left _ _).trans (ht n))⟩⟩
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  change n ≤ Module.finrank ℚ (selectedField (t n) a)
  rw [← Module.finrank_mul_finrank ℚ B (selectedField (t n) a),D.degree]
  have := ht n
  omega

theorem sequence_of_infinite
    (hi : ∀ {A : Dyadics} {L : Groups.Lifts} (h : Groups.Realizes L) (hn : Native A L)
      (r : Fin 4 → Cut A L), Infinite (Cut A L ⧸ N h hn r)) :
    Nonempty Sequence := by
  obtain ⟨B,hB,hN,D,_⟩ := Base.exists_data
  obtain ⟨R,ht,h₀,h₂⟩ := Depth.exists_rows D
  obtain ⟨a,ha⟩ := paired_of_twin ht
  obtain ⟨P,L,⟨C⟩⟩ := R.realized
  exact sequence_of_index a C ha h₀ h₂ (hi C.h C.hn (shift C a))

end UnitDistance.MixedTower.Selective
