module

public import UnitDistance.MixedTower.Interface.LocalData

@[expose] public section
set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The sequence of layers needed in the unit-distance argument
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Stage Filter

structure Sequence where
  K : ℕ → Type
  [field : ∀ n, Field (K n)]
  [nf : ∀ n, NumberField (K n)]
  φ : ∀ n, K n →+* ℂ
  c : ∀ n, Gal(K n / ℚ)
  growth : Tendsto (fun n => Module.finrank ℚ (K n)) atTop atTop
  layer : ∀ n, Layer (K n) (φ n) (c n)

attribute [instance] Sequence.field Sequence.nf

attribute [local instance] Base.stage_finite Base.stage_galois

theorem sequence_of_stages {B : Type} [Field B] [NumberField B] {D : Base.Data B}
    {R : Rows D} (h : ∀ n : ℕ, ∃ s : Stage R, n ≤ Module.finrank B s.K)
    (b : ∀ s : Stage R, s.Restriction) (hD : Sieve.Higher D) :
    Nonempty Sequence := by
  choose t ht using h
  choose f c hc using fun n => (t n).arithmetic (b _) hD
  refine ⟨⟨fun n => (t n).K,f,c,?_,hc⟩⟩
  apply tendsto_atTop_mono (f := fun n : ℕ => n) _ tendsto_id
  intro n
  change n ≤ Module.finrank ℚ (t n).K
  rw [← Module.finrank_mul_finrank ℚ B (t n).K,D.degree]
  have := ht n
  omega

end UnitDistance.MixedTower.Interface
