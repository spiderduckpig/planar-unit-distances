module

public import UnitDistance.MixedTower.Groups.Rank

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Interpolating the quadratic corrections

Once the shifted equations are satisfied, the quadratic coefficients
can be chosen freely on the 36 independent initial tensors. The resulting
cubic reading is used again for each shift of a quartic reading.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open Octic.Short

variable {L : Lifts} {A : Dyadics}

theorem q_mem (h : Realizes L) {j : Jet × ℕ} (hj : j ∈ qRows (X L)) :
    (j.1.b,j.2) ∈ qInit cols := by
  rw [← q_cols h]
  exact List.mem_map_of_mem hj

theorem c_mem (h : Realizes L) {j : Jet} (hj : j ∈ cRows (X L)) :
    j.c ∈ cInit cols := by
  rw [← c_cols h]
  exact List.mem_map_of_mem hj

theorem d_mem (h : Realizes L) {j : Jet} (hj : j ∈ dRows (X L)) :
    j.d ∈ dInit cols := by
  rw [← d_cols h]
  exact List.mem_map_of_mem hj

namespace Reading

variable (p : Reading) (Y : Family M)

structure Prepared : Prop where
  left : ∀ j ∈ qRows Y, p.left j.1 = 0
  right : ∀ j ∈ qRows Y, p.right j.1 = 0
  c : ∀ j ∈ cRows Y, p.test j = 0

theorem cubic_prepared (h : Realizes L) {u : U →ₗ[K] K} {v : W →ₗ[K] K}
    (hv : CubicTop v) : (Reading.mk u v 0).Prepared (X L) := by
  constructor
  · intro j hj
    apply LinearMap.ext; intro x
    rw [left_eq]
    exact (add_zero _).trans (hv.left _ (q_mem h hj) x)
  · intro j hj
    apply LinearMap.ext; intro x
    rw [right_eq]
    exact (add_zero _).trans (hv.right _ (q_mem h hj) x)
  · intro j hj
    simp [test,c_low _ _ hj,hv.third _ (c_mem h hj)]

variable {p}

theorem valid_of_prepared (h : Realizes L) (hz : QuarticTop p.z)
    (hp : p.Prepared (X L)) (hu : ∀ j ∈ qRows (X L), p.test j.1 = 0) :
    p.Valid (X L) := by
  constructor
  · intro j hj
    exact ⟨hu j hj,hp.left j hj,hp.right j hj,hz.second _ (q_mem h hj)⟩
  · intro j hj
    have e := c_low _ _ hj
    have hc := c_mem h hj
    refine ⟨hp.c j hj,?_,?_,?_⟩
    · apply LinearMap.ext; intro x
      simp [left_eq,e,hz.left _ hc]
    · apply LinearMap.ext; intro x
      simp [right_eq,e,hz.right _ hc]
    · rw [e]
      constructor <;> intros <;> simp
  · intro j hj
    obtain ⟨eb,ec⟩ := d_low _ _ hj
    refine ⟨?_,?_,?_,?_⟩
    · simp [test,eb,ec,hz.fourth _ (d_mem h hj)]
    · apply LinearMap.ext; intro x
      simp [left_eq,eb,ec]
    · apply LinearMap.ext; intro x
      simp [right_eq,eb,ec]
    · rw [eb]
      constructor <;> intros <;> simp

theorem quadratic_valid (h : Realizes L) {u : U →ₗ[K] K}
    (hu : ∀ j ∈ qInit cols, u j.1 = 0) :
    (Reading.mk u 0 0).Valid (X L) := by
  apply valid_of_prepared h quartic_zero (cubic_prepared h cubic_zero)
  intro j hj
  simpa [test] using hu _ (q_mem h hj)

theorem correct (r : RankData) (h : Realizes L) (hz : QuarticTop p.z)
    (hp : p.Prepared (X L)) : ∃ u, (Reading.mk u p.v p.z).Valid (X L) := by
  have hi : Full ((qRows (X L)).map (fun j => j.1.b)) := by
    have hi := r.second
    rw [← q_cols h,List.map_map] at hi
    exact hi
  obtain ⟨u,hu⟩ := interpolate hi (fun j => -(p.v j.1.c + p.z j.1.d))
  refine ⟨u,valid_of_prepared h hz ⟨hp.left,hp.right,?_⟩ ?_⟩
  · intro j hj
    simpa [test,c_low _ _ hj] using hp.c j hj
  · intro j hj
    simp only [test,hu j hj,add_assoc,neg_add_cancel]

theorem cubic_valid (r : RankData) (h : Realizes L) {v : W →ₗ[K] K}
    (hv : CubicTop v) : ∃ u, (Reading.mk u v 0).Valid (X L) :=
  correct (p := ⟨0,v,0⟩) r h quartic_zero (cubic_prepared h hv)

/-- Only the brackets with nonzero coefficient in the single quadratic
dependency are needed to recover the omitted shifted row. -/
structure Brackets (t : Jet → K) (Y : Family M) : Prop where
  ab : ∀ i, t (Jet.br (a Y i) (b Y i)) = 0
  fc : ∀ i, t (Jet.br (f Y i) (c Y i)) = 0
  tame : ∀ i, i ≠ 1 → t (Jet.br (τ Y i) (φ Y i)) = 0

theorem omitted_shift (r : RankData) (h : Realizes L) (hn : Native A L)
    {u : U →ₗ[K] K} {v : W →ₗ[K] K} (hv : CubicTop v)
    (hb : Brackets (fun j => u j.b + v j.c) (X L)) :
    u (Jet.br (τ (X L) 1) (φ (X L) 1)).b + v (Jet.br (τ (X L) 1) (φ (X L) 1)).c = 0 := by
  obtain ⟨u',hu'⟩ := cubic_valid r h hv
  have he := Reading.omitted _ hn hu'
  simp only [test,LinearMap.zero_apply,add_zero] at he
  have aux (j) (hj : j ∈ qRows (X L)) : u' j.1.b + v j.1.c = 0 := by
    simpa [test] using (hu'.q j hj).test
  obtain ⟨D,T,_⟩ := (quad_all _ _ _ _).mp aux
  have compare {x y : M}
      (hxy : u (Jet.br x y).b + v (Jet.br x y).c = 0)
      (hxy' : u' (Jet.br x y).b + v (Jet.br x y).c = 0) :
      (u-u') (br11 x.a y.a) = 0 := by
    rw [← Jet.br_b,LinearMap.sub_apply,sub_eq_zero]
    exact add_right_cancel (hxy.trans hxy'.symm)
  have hl : (u-u') omittedTensor = 0 := by
    apply linked (u-u')
    · intro i
      rw [← first_cols h]
      exact compare (hb.ab i) (D i).2.2.1
    · intro i
      rw [← first_cols h]
      exact compare (hb.fc i) (D i).2.2.2.2.2
    · intro i hi
      rw [← first_cols h]
      exact compare (hb.tame i hi) ((T i).2.2 hi)
  unfold omittedTensor at hl
  rw [← first_cols h,LinearMap.sub_apply,sub_eq_zero] at hl
  rw [Jet.br_b] at he ⊢
  exact (congrArg (fun y => y + _) hl).trans he

end Reading
end UnitDistance.MixedTower.Groups
