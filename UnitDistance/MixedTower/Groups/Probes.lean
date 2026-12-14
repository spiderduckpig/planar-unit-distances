module

public import UnitDistance.MixedTower.Groups.Solve
public import UnitDistance.MixedTower.Groups.CubeRank
public import UnitDistance.MixedTower.Groups.PlaneRank
public import UnitDistance.MixedTower.Groups.Certificate

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

private theorem apply_deg {D : Type} [AddCommGroup D] [Module K D]
    (t : D →ₗ[K] K) {n : ℕ} {f : M → D} (h : Difference.Deg n f) :
    Difference.Deg n (fun x => t (f x)) := by
  induction n generalizing f with
  | zero => exact fun x => congrArg t (h x)
  | succ n ih =>
    intro y
    simpa only [map_sub] using ih (h y)

private theorem raise_deg {n : ℕ} {f : M → K} (h : Difference.Deg n f) :
    Difference.Deg (n+1) f := by
  induction n generalizing f with
  | zero => exact fun y x => by dsimp; rw [h (x*y),h x,h (1*y)]
  | succ n ih => exact fun y => ih (h y)

private theorem add_deg {n : ℕ} {f g : M → K} (h : Difference.Deg n f)
    (k : Difference.Deg n g) : Difference.Deg n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x => congrArg₂ (· + ·) (h x) (k x)
  | succ n ih =>
    intro y
    simp only [add_sub_add_comm]
    exact ih (h y) (k y)

open Binary

theorem ranks : RankData := rankData_of_third third_full

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)

include hn

theorem probe1 (t : V →ₗ[K] K) :
    ∃ p : Probe (Test.Q A L) 1, ∀ x, p.φ (letter (Test.π A L x)) = t x.a := by
  apply probe_of_polynomial _ (Test.surj _ _) _ _ (apply_deg t M.deg1)
  · intro x y hxy
    exact congrArg (fun z => t (Test.coord hn z).toAdd) hxy
  · simp

include h

theorem probe2 (z : ℕ) (hz : test2 z) :
    ∃ p : Probe (Test.Q A L) 2, ∀ x, p.φ (letter (Test.π A L x)) = dot2 z x.b := by
  have hv := Reading.quadratic_valid h (test2_ok z hz)
  have hd : Difference.Deg 2 (Reading.mk (dot2 z) 0 0).value := by
    unfold Reading.value
    simpa only [LinearMap.zero_apply,add_zero] using apply_deg (dot2 z) M.deg2
  obtain ⟨p,hp⟩ := Reading.probe _ hn hv 2 hd
  exact ⟨p,fun x => (hp x).trans (by simp [Reading.value])⟩

theorem probe3 (z : ℕ) (hz : test3 z) :
    ∃ p : Probe (Test.Q A L) 3, ∀ x, x.b = 0 →
      p.φ (letter (Test.π A L x)) = dot3 z x.c := by
  obtain ⟨u,hu⟩ := Reading.cubic_valid ranks h (test3_ok z hz)
  have hd : Difference.Deg 3 (Reading.mk u (dot3 z) 0).value := by
    unfold Reading.value
    simpa only [LinearMap.zero_apply,add_zero] using
      add_deg (raise_deg (apply_deg u M.deg2)) (apply_deg (dot3 z) M.deg3)
  obtain ⟨p,hp⟩ := Reading.probe _ hn hu 3 hd
  exact ⟨p,fun x hx => (hp x).trans (by simp [Reading.value,hx])⟩

theorem probe4 (z : ℕ) (hz : test4 z) :
    ∃ p : Probe (Test.Q A L) 4, ∀ x, x.b = 0 → x.c = 0 →
      p.φ (letter (Test.π A L x)) = dot4 z x.d := by
  obtain ⟨v,u,hu⟩ := Reading.quartic_valid ranks h hn (test4_ok z hz)
  obtain ⟨p,hp⟩ := Reading.probe _ hn hu 4
    (add_deg (raise_deg (add_deg (raise_deg (apply_deg u M.deg2)) (apply_deg v M.deg3)))
      (apply_deg (dot4 z) M.deg4))
  exact ⟨p,fun x hb hc => (hp x).trans (by simp [Reading.value,hb,hc])⟩

end UnitDistance.MixedTower.Groups
