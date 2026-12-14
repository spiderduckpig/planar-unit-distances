module

public import UnitDistance.MixedTower.Selective.Groups.Definitions
public import UnitDistance.MixedTower.Selective.Isolation

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open Octic.Short (Probe letter letter_one)
open scoped commutatorElement Classical

/-!
# Detecting the possible stabilizers at dyadic places

The two quartic probes reading a₃ and f⁴ are common to all four places.
Both vanish on every conjugate of every selected square. After correcting
the third probe by at most one local square, all remaining coordinates
vanish, and the binary frame isolates the identity.
-/

open Tier Binary
variable {P : Type} [Group P]

private def nullFourth (p : Probe P 4) : Subgroup P where
  carrier := {x | x ∈ dimensionSubgroup (ZMod 2) P 4 ∧ p.φ (letter x) = 0}
  one_mem' := ⟨Subgroup.one_mem _,by simp [letter]⟩
  mul_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    exact ⟨Subgroup.mul_mem _ hx hy, by rw [read_mul p x y hx,h,k,zero_add]⟩
  inv_mem' := by
    rintro x ⟨hx,h⟩
    refine ⟨Subgroup.inv_mem _ hx,?_⟩
    have h' := read_mul p x x⁻¹ hx
    rw [h,zero_add,mul_inv_cancel] at h'
    simpa [letter] using h'.symm

private theorem quiet5 (p : Probe P 4) :
    dimensionSubgroup (ZMod 2) P 5 ≤ nullFourth p := by
  intro x hx
  exact ⟨dimensionSubgroup_antitone (ZMod 2) P (by decide : 4 ≤ 5) hx,
    p.zero_lt (by decide : 4 < 5) hx⟩

private theorem quiet_conj (p : Probe P 4) (u x : P) (hx : x ∈ nullFourth p) :
    u*x*u⁻¹ ∈ nullFourth p := by
  have hc : ⁅u,x⁆ ∈ dimensionSubgroup (ZMod 2) P 5 :=
    commutator_mem (ZMod 2) P (m := 1) (n := 4) (by simp) hx.1
  simpa only [commutatorElement_def,inv_mul_cancel_right] using
    (nullFourth p).mul_mem (quiet5 p hc) hx

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)

include h hn in
private theorem common_fourth :
    ∃ p : Fin 3 → Probe (Test.Q A L) 4,
    ∀ (i : Fin 4) (j k : Fin 3), j.val < used (quaternion i) 3 →
    (p j).φ (letter (Test.map A L (dy i) (B4 (localGen A (dy i)) k))) =
      if k = j then 1 else 0 := by
  choose p hp using fun j => probe4 h hn (dual4 j) (good4 j)
  refine ⟨p,fun i j k hj => ?_⟩
  have hh := lead4 (X L (dy i)) (label (dy i)) (X_first h (dy i)) k
  rw [map4 _ _ _ _ (Test.map_gen A L (dy i)),hp j _ hh.1 hh.2.1,hh.2.2,dot4_read]
  exact read4 i j k hj

variable (r : Fin 4 → Cut A L)

private theorem projected (p : Probe (Test.Q A L) 4)
    (hp : ∀ i : Fin 4, p.φ (letter (Test.map A L (dy i)
      (B4 (localGen A (dy i)) 2))) = 0) :
    (N h hn r).map (detector h hn).projection ⊔
      dimensionSubgroup (ZMod 2) (Test.Q A L) 5 ≤ nullFourth p := by
  refine sup_le ((Subgroup.map_le_iff_le_comap).mpr ?_) (quiet5 p)
  let T := detector h hn
  let H := (nullFourth p).comap T.projection
  have hc : IsClosed (H : Set (Cut A L)) := by
    let : TopologicalSpace (Test.Q A L) := ⊥
    let : DiscreteTopology (Test.Q A L) := ⟨rfl⟩
    exact (isClosed_discrete (nullFourth p : Set (Test.Q A L))).preimage
      (show Continuous T.projection from T.continuousProjection.continuous_toFun)
  have hb : Subgroup.closure (selected h hn r) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨u,_,i,_,rfl⟩
    change T.projection _ ∈ nullFourth p
    rw [map_mul,map_mul,map_inv]
    apply quiet_conj
    rw [shifted,map_mul,map_mul,map_inv]
    apply quiet_conj
    change T.projection.comp (localMap A L (dy i))
      (B4 (localGen A (dy i)) 2) ∈ nullFourth p
    rw [Model.projection_local]
    exact ⟨map_dimensionSubgroup_le (ZMod 2) _ (Test.map A L (dy i)) _
      ⟨_,terms_mem (localGen A (dy i)) 3 (2 : Fin 3),rfl⟩,hp i⟩
  exact closure_minimal (show (Subgroup.closure (selected h hn r) : Set (Cut A L)) ⊆ H
    from hb) hc

private theorem off_of_deep {G : Type} [Group G] {r n k : ℕ}
    {f : G →* P} {t : Fin r → G} {x : G} (d : f x ∈ dimensionSubgroup (ZMod 2) P 4)
    (lt : n < 4) (h : Sep f t n k) : Off f x t n k := by
  intro i hi
  obtain ⟨p,hp⟩ := h i hi
  exact ⟨p,p.zero_lt lt d,hp⟩

theorem test_intersection (i : Fin 4) (x : LocalGroup A (dy i))
    (hx : Test.map A L (dy i) x ∈ (N h hn r).map (detector h hn).projection ⊔
      dimensionSubgroup (ZMod 2) (Test.Q A L) 5) :
    x ∈ Subgroup.zpowers ((A.data i).a₁ ^ 2 : LocalGroup A (dy i)) := by
  let f := Test.map A L (dy i)
  let t := localGen A (dy i)
  let z := B4 t 2
  obtain ⟨p,hp⟩ := common_fourth h hn
  have univ (j : Fin 3) (hj : j.val < 2) : f x ∈ nullFourth (p j) := by
    refine projected h hn r (p j) (fun v => ?_) hx
    have hu : j.val < used (quaternion v) 3 := by
      simp [used]
      split <;> omega
    rw [hp v j 2 hu,ite_eq_right (by omega : (2:Fin 3) ≠ j)]
  have dx : f x ∈ dimensionSubgroup (ZMod 2) (Test.Q A L) 4 := (univ 0 (by decide)).1
  have dz : f z ∈ dimensionSubgroup (ZMod 2) (Test.Q A L) 4 :=
    map_dimensionSubgroup_le (ZMod 2) _ f _ ⟨_,terms_mem t 3 (2 : Fin 3),rfl⟩
  suffices ∃ y ∈ Subgroup.zpowers z,
      ∀ j : Fin 3, j.val < used (quaternion i) 3 →
        (p j).φ (letter (f y)) = (p j).φ (letter (f x)) by
    obtain ⟨y,hy,he⟩ := this
    have dy' : f y ∈ dimensionSubgroup (ZMod 2) (Test.Q A L) 4 :=
      (show Subgroup.zpowers z ≤ (dimensionSubgroup (ZMod 2) (Test.Q A L) 4).comap f
       from Subgroup.zpowers_le.mpr dz) hy
    have d : f (x*y⁻¹) ∈ dimensionSubgroup (ZMod 2) (Test.Q A L) 4 := by
      rw [map_mul,map_inv]
      exact Subgroup.mul_mem _ dx (Subgroup.inv_mem _ dy')
    have eq : x*y⁻¹ = 1 := by
      refine isolated (quaternion i) f t (x*y⁻¹) ?_
        (off_of_deep d (by decide) (sep1 h hn _))
        (off_of_deep d (by decide) (sep2 h hn i))
        (off_of_deep d (by decide) (sep3 h hn i)) ?_
      · change _ = Nat.card (A.G i)
        rw [(A.data i).card]
        cases quaternion i <;> rfl
      · intro j hj
        refine ⟨p j,?_,fun k => hp i j k hj⟩
        have hxy := read_mul (p j) _ (f y) d
        rw [← map_mul,inv_mul_cancel_right,he j hj] at hxy
        exact add_right_cancel (hxy.symm.trans (zero_add _).symm)
    rw [mul_inv_eq_one.mp eq]
    exact hy
  let e := (p 2).φ (letter (f x))
  by_cases hz : e = 0
  · refine ⟨1,Subgroup.one_mem _,fun j _ => ?_⟩
    have h0 : (p j).φ (letter (f x)) = 0 := by
      by_cases hj : j.val < 2
      · exact (univ j hj).2
      · rw [show j = 2 by omega]; exact hz
    rw [h0,map_one]
    simp [letter]
  · have he : e = 1 := by
      exact (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide +kernel) e hz
    refine ⟨z,Subgroup.mem_zpowers z,fun j hj => ?_⟩
    rw [show (p j).φ (letter (f z)) = _ from hp i j 2 hj]
    split
    · rename_i h2
      subst j
      exact he.symm
    · rename_i h2
      exact (show (p j).φ (letter (f x)) = 0 from (univ j (by omega)).2).symm

end UnitDistance.MixedTower.Selective
