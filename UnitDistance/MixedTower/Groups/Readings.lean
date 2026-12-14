module

public import UnitDistance.MixedTower.Groups.Probes
public import UnitDistance.MixedTower.Groups.Duals
public import UnitDistance.MixedTower.Groups.Tiers

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

namespace Tier
open Binary

def T2 (t : Fin 4 → ℕ) : Fin 4 → ℕ :=
  ![ten 11 11 (t 0) (t 0),r11 (t 3) (t 0),r11 (t 3) (t 1),ten 11 11 (t 3) (t 3)]

def T3 (t : Fin 4 → ℕ) : Fin 2 → ℕ :=
  ![r12 (t 3) (r11 (t 3) (t 0)), r12 (t 0) (r11 (t 3) (t 0))]

def T4 (t : Fin 4 → ℕ) : Fin 3 → ℕ :=
  ![r13 (t 3) (r12 (t 3) (r11 (t 3) (t 0))),
    ten 121 121 (ten 11 11 (t 3) (t 3)) (ten 11 11 (t 3) (t 3)),
    ten 121 121 (r11 (t 3) (t 0)) (r11 (t 3) (t 0))]

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

theorem read2 : ∀ (i : Fin 4) (j k : Fin 4),
    j.val < used (quaternion i) 1 →
    pair2 (dual2 j) (T2 (label (dy i)) k) = if k = j then 1 else 0 := by
  decide +kernel

theorem read3 : ∀ (i : Fin 4) (j k : Fin 2),
    j.val < used (quaternion i) 2 →
    pair3 (dual3 j) (T3 (label (dy i)) k) = if k = j then 1 else 0 := by
  decide +kernel

theorem read4 : ∀ (i : Fin 4) (j k : Fin 3),
    j.val < used (quaternion i) 3 →
    pair4 (dual4 j) (T4 (label (dy i)) k) = if k = j then 1 else 0 := by
  decide +kernel

variable {G P : Type} [Group G] [Group P]

theorem map2 (f : G →* P) (g : M →* P) (x : Fin 4 → G) (y : Fin 4 → M)
    (h : ∀ i, f (x i) = g (y i)) (k : Fin 4) :
    f (B2 x k) = g (B2 y k) := by
  fin_cases k <;> simp [B2,map_commutatorElement,h,map_pow]

theorem map3 (f : G →* P) (g : M →* P) (x : Fin 4 → G) (y : Fin 4 → M)
    (h : ∀ i, f (x i) = g (y i)) (k : Fin 2) :
    f (B3 x k) = g (B3 y k) := by
  fin_cases k <;> simp [B3,map_commutatorElement,h]

theorem map4 (f : G →* P) (g : M →* P) (x : Fin 4 → G) (y : Fin 4 → M)
    (h : ∀ i, f (x i) = g (y i)) (k : Fin 3) :
    f (B4 x k) = g (B4 y k) := by
  fin_cases k <;> simp [B4,map_commutatorElement,h,map_pow]

variable (y : Fin 4 → M) (t : Fin 4 → ℕ) (ht : ∀ i, (y i).a = vec (t i))
include ht

theorem lead2 (k : Fin 4) : (B2 y k).b = mat (T2 t k) := by
  fin_cases k <;> simp [B2,T2,M.square,M.comm_b,ht,ten11,read11]

theorem lead3 (k : Fin 2) : (B3 y k).b = 0 ∧ (B3 y k).c = cube (T3 t k) := by
  fin_cases k <;> simp [B3,T3,M.comm_b,M.comm_c,ht,read12,read11,br11]

theorem lead4 (k : Fin 3) :
    (B4 y k).b = 0 ∧ (B4 y k).c = 0 ∧ (B4 y k).d = quart (T4 t k) := by
  have hz (u v w : M) : ⁅u,⁅v,w⁆⁆.b = 0 := by simp [M.comm_b,br11]
  fin_cases k <;>
    simp [B4,T4,M.square,M.fourth,M.comm_d _ _ (M.comm_a ..) (hz ..),M.comm_c,
      M.comm_b,ht,read11,read12,read13,ten11,ten22,br11,br12]

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
omit ht
include h hn

theorem sep1 (i : Index) : Sep (Test.map A L i) (localGen A i) 1 (arity i) := by
  intro j _
  obtain ⟨p,hp⟩ := probe1 hn (Blocks.mask (Blocks.dual i j))
  refine ⟨p,fun k => ?_⟩
  rw [Test.map_gen,hp,X_first h]
  exact Blocks.dual_reads i j k

theorem sep2 (i : Fin 4) : Sep (Test.map A L (dy i)) (B2 (localGen A (dy i))) 2
    (used (quaternion i) 1) := by
  intro j hj
  obtain ⟨p,hp⟩ := probe2 h hn (dual2 j) (good2 j)
  refine ⟨p,fun k => ?_⟩
  have hh := lead2 (X L (dy i)) (label (dy i)) (X_first h (dy i)) k
  rw [map2 _ _ _ _ (Test.map_gen A L (dy i)),hp,hh,dot2_read]
  exact read2 i j k hj

theorem sep3 (i : Fin 4) : Sep (Test.map A L (dy i)) (B3 (localGen A (dy i))) 3
    (used (quaternion i) 2) := by
  intro j hj
  obtain ⟨p,hp⟩ := probe3 h hn (dual3 j) (good3 j)
  refine ⟨p,fun k => ?_⟩
  have hh := lead3 (X L (dy i)) (label (dy i)) (X_first h (dy i)) k
  rw [map3 _ _ _ _ (Test.map_gen A L (dy i)),hp _ hh.1,hh.2,dot3_read]
  exact read3 i j k hj

theorem sep4 (i : Fin 4) : Sep (Test.map A L (dy i)) (B4 (localGen A (dy i))) 4
    (used (quaternion i) 3) := by
  intro j hj
  obtain ⟨p,hp⟩ := probe4 h hn (dual4 j) (good4 j)
  refine ⟨p,fun k => ?_⟩
  have hh := lead4 (X L (dy i)) (label (dy i)) (X_first h (dy i)) k
  rw [map4 _ _ _ _ (Test.map_gen A L (dy i)),hp _ hh.1 hh.2.1,hh.2.2,dot4_read]
  exact read4 i j k hj

end Tier
end UnitDistance.MixedTower.Groups
