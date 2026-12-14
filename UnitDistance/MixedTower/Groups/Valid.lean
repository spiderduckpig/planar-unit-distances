module

public import UnitDistance.MixedTower.Groups.Rows

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# From linear readings to actual quotient probes
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic.Short (Probe letter)
open Octic GroupAugmentation
open scoped commutatorElement

namespace M

theorem second_fourth (x y : M) : ⁅x,y⁆ ^ 4 = 1 := by
  rw [fourth,comm_a,t11_zero_left,t22_zero_left]
  rfl

theorem third_square (x y z : M) : ⁅x,⁅y,z⁆⁆ ^ 2 = 1 := by
  rw [square,comm_a,comm_b,comm_a,br11]
  ext <;> simp

theorem fourth_central (x y z t r : M) : Commute x ⁅y,⁅z,⁅t,r⁆⁆⁆ := by
  change _ * _ = _ * _
  apply M.ext <;>
    simp [comm_c _ _ (comm_a _ _),comm_b,br11,br12,add_comm]

theorem second_third (x y z t r : M) : Commute ⁅x,y⁆ ⁅z,⁅t,r⁆⁆ := by
  change _ * _ = _ * _
  apply M.ext <;> simp [comm_b,br11,add_comm]

end M

namespace Reading
variable (p : Reading) (Y : Family M)

structure Valid : Prop where
  q : ∀ e ∈ qRows Y, p.Kills e.1
  c : ∀ j ∈ cRows Y, p.Kills j
  d : ∀ j ∈ dRows Y, p.Kills j

abbrev ρ := readMap p.value

theorem satisfies (h : p.Valid Y) : Partial (familyMap p.ρ Y) := by
  obtain ⟨D,T,C⟩ := (quad_all _ _ _ _).mp h.q
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    obtain ⟨bs,cs,ab,ac,bc,fc⟩ := D i
    obtain ⟨fy,ay,ax⟩ := (cubic_all _ _ _).mp h.c i
    obtain ⟨af,ys,fz,au,az,xy,bu,bz,cu,cz,xs⟩ := (quartic_all _ _ _ _ _ _).mp h.d i
    apply ShortRel.complete
    change ShortRel _ (p.ρ (a Y i)) (p.ρ (b Y i)) (p.ρ (c Y i)) (p.ρ (f Y i))
    constructor
    · rw [← map_pow,M.eighth,map_one]
    · rw [show 4 = 2*2 by rfl,pow_mul,← map_pow p.ρ]
      exact p.square _ af
    · exact p.square _ bs
    · exact p.square _ cs
    · rw [← map_commutatorElement,← map_pow,M.second_fourth,map_one]
    · simp only [← map_commutatorElement,← map_pow,M.third_square,map_one]
    · simp only [← map_commutatorElement,← map_pow,M.third_square,map_one]
    · rw [← map_commutatorElement]; exact p.square _ ys
    · simp only [← map_commutatorElement,← map_pow,M.third_square,map_one]
    · rw [commutatorElement_eq_one_iff_commute]
      simp only [← map_commutatorElement]
      exact (M.fourth_central _ _ _ _ _).map _
    · rw [commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact p.commute _ _ fy
    · exact commutatorElement_eq_one_iff_commute.mpr (p.commute _ _ fc)
    · rw [commutatorElement_eq_one_iff_commute]
      simp only [← map_commutatorElement]; exact p.commute _ _ fz
    · intro hq; rw [← map_commutatorElement]; exact p.square _ (xs hq)
    · intro hq; rw [commutatorElement_eq_one_iff_commute,← map_commutatorElement]
      exact p.commute _ _ (ax hq)
    · exact p.commute _ _ ab
    · exact p.commute _ _ ac
    · rw [← map_commutatorElement]; exact p.commute _ _ ay
    · simp only [← map_commutatorElement]; exact p.commute _ _ au
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact p.commute _ _ az
    · simp only [← map_commutatorElement]; exact p.commute _ _ xy
    · simp only [← map_commutatorElement]; exact (M.second_third _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.second_third _ _ _ _ _).map _
    · exact p.commute _ _ bc
    · simp only [← map_commutatorElement]; exact p.commute _ _ bu
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact p.commute _ _ bz
    · simp only [← map_commutatorElement]; exact p.commute _ _ cu
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact p.commute _ _ cz
    · simp only [← map_commutatorElement]; exact (M.second_third _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.second_third _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.second_third _ _ _ _ _).map _
    · simp only [← map_commutatorElement]; exact (M.fourth_central _ _ _ _ _).symm.map _
  · intro i k
    fin_cases k
    · exact p.square _ (T i).1
    · exact p.square _ (T i).2.1
  · intro i hi
    exact p.commute _ _ ((T i).2.2 hi)
  · intro i
    exact p.square _ (C i)

variable {A : Dyadics} {L : Lifts} (hn : Native A L)

include hn in
theorem omitted (h : p.Valid (X L)) : p.test (Jet.br (τ (X L) 1) (φ (X L) 1)) = 0 := by
  have e : evalFamily L (fun i => p.ρ (M.gen i)) = familyMap p.ρ (X L) := by
    funext j k
    exact completedWordEvaluation_naturality M _ _ p.ρ (L j k)
  have hh := omitted_comm hn (M.isTwo.of_surjective _ (QuotientGroup.mk'_surjective _))
    (fun i => p.ρ (M.gen i)) (e.symm ▸ p.satisfies _ h)
  rw [e] at hh
  apply p.unshift
  rw [map_mul,map_mul]
  exact hh.eq

include hn in
theorem probe (h : p.Valid (X L)) (n : ℕ) (hd : Difference.Deg n p.value) :
    ∃ q : Probe (Test.Q A L) n, ∀ x, q.φ (letter (Test.π A L x)) = p.value x :=
  probe_of_polynomial _ (Test.surj A L) n _ hd (descend hn p.value (p.satisfies _ h))
    (by simp [value])

end Reading
end UnitDistance.MixedTower.Groups
