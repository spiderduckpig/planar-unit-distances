module

public import UnitDistance.MixedTower.Selective.Groups.Bundle
public import UnitDistance.MixedTower.Selective.Groups.Induce
public import UnitDistance.MixedTower.Selective.Groups.MoveCost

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

def rotor (A : Dyadics) : ∀ j, LocalGroup A j
  | .inl i => (A.data i).a₁ ^ 2
  | .inr _ => 1

def flag : Index → Bool
  | .inl i => quaternion i
  | .inr _ => false

theorem rotor_off (A : Dyadics) (j : Index) (hj : flag j = false) : rotor A j = 1 := by
  rcases j with i|j
  · exact (A.data i).a₁_sq_of_A hj
  · rfl

theorem rotor_sq (A : Dyadics) (j : Index) : rotor A j ^ 2 = 1 := by
  rcases j with i|j
  · change ((A.data i).a₁ ^ 2)^2 = 1
    rw [←pow_mul]
    exact (A.data i).a₁_pow
  · simp [rotor]

theorem rotor_degree (A : Dyadics) (j : Index) : rotor A j ∈ D (LocalGroup A j) 4 := by
  rcases j with i|j
  · exact square_mem K _ (n := 2) (commutator_mem K _ (m := 1) (n := 1) (by simp) (by simp))
  · exact Subgroup.one_mem _

theorem weight_bound (j : Index) (k : Fin (rank j)) : weight j k < 5 := by
  rcases j with i|j|j
  · change weights (quaternion i) k < 5
    change Fin (if quaternion i then 13 else 11) at k
    revert k
    cases quaternion i <;> decide
  · exact Nat.lt_succ_of_le (by decide : 1 ≤ 4)
  · exact Nat.lt_succ_of_le (by decide : 1 ≤ 4)

theorem detected_end {A : Dyadics} {f : ∀ j, LocalGroup A j →* G} (hf : Detected A f)
    (j : Index) : D (LocalGroup A j) 5 = ⊥ := by
  obtain ⟨B⟩ := hf j
  apply bot_unique
  intro x hx
  have h := B.detect 5 (by decide) x (map_dimensionSubgroup_le K _ _ _ ⟨x,hx,rfl⟩)
  refine (show Subgroup.closure _ ≤ ⊥ from (Subgroup.closure_le _).mpr ?_) h
  rintro _ ⟨k,hk,_⟩
  exact (hk.not_gt (weight_bound j k)).elim

theorem strict_of_detected {A : Dyadics} {f : ∀ j, LocalGroup A j →* G} (hf : Detected A f)
    (j : Index) : Strict (f j) := by
  obtain ⟨B⟩ := hf j
  constructor
  · intro x y he
    have h := B.reflect 5 (by decide) (x*y⁻¹) (by rw [map_mul,map_inv,he,mul_inv_cancel];simp)
    change x*y⁻¹ ∈ D _ 5 at h
    rw [detected_end hf j,Subgroup.mem_bot] at h
    exact mul_inv_eq_one.mp h
  · intro n x hx
    cases n with
    | zero => simp [D]
    | succ n => exact B.reflect _ (by omega) x hx

/-- Group-theoretic input to the finite-dimensional obstruction. -/
structure Stage (A : Dyadics) (G : Type) [Group G] where
  g : Letters → G
  f : ∀ j, LocalGroup A j →* G
  w : Words
  S : Subgroup G
  U : Subgroup G
  r : Fin 4 → G
  two : IsPGroup 2 G
  generate : Subgroup.closure (Set.range g) = ⊤
  words : ∀ j i, FreeGroup.lift g (w j i) = f j (localGen A j i)
  detected : Detected A f
  near : S ≤ D G 4
  low : D G 2 ≤ U
  norm : U ≤ Subgroup.normalizer S
  card : 2^10 * Nat.card U = Nat.card G
  hit : ∀ j, (S ⊔ D G 5).comap (f j) = Subgroup.zpowers (rotor A j)
  selected : ∀ i, quaternion i = true → move (f (dy i)) (r i) (rotor A (dy i)) ∈ S

namespace Stage
variable {A : Dyadics} (s : Stage A G)

def T := s.S ⊔ D G 5

theorem window : Window s.S s.T :=
  Selective.window s.near ((dimensionSubgroup_antitone K G
    (by decide : 2 ≤ 5)).trans (s.low.trans s.norm))

theorem T_le : s.T ≤ s.U := sup_le
  (s.near.trans ((dimensionSubgroup_antitone K G (by decide : 2 ≤ 4)).trans s.low))
  ((dimensionSubgroup_antitone K G (by decide : 2 ≤ 5)).trans s.low)

theorem strict (j : Index) : Strict (s.f j) := strict_of_detected s.detected j

def major (a : Block G) (X : Family G) (j : Index) : Prop :=
  productRows (s.f j) a.M (cycles (localGen A j)) ≤ X j

def extra (a : Block G) (X : Family G) (i : Fin 4) : Prop :=
  ∃ v, foxMap K _ (localGen A (dy i)) v = letter (rotor A (dy i)) ∧
    ∀ m ∈ a.part s.U, act (s.f (dy i)) (m * delta K (s.r i)) v ∈ X (dy i)

def covers : Prop :=
  ∀ (a : Block G), a.Fits ⊥ s.S → ∀ X : Family G,
    (∀ j, s.major a X j) → (∀ i, quaternion i = true → s.extra a X i) →
    a.loops s.g ≤ (bundle X).map (total s.g s.w)

end Stage
end UnitDistance.MixedTower.Selective
