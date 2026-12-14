module

public import UnitDistance.MixedTower.Groups.Orbit

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

/-- Columns in the binary action of complex conjugation. -/
def J : Letters → ℕ := ![2018,321,1380,1563,1712,128,1760,32,256,1024,512]

namespace Orbit
open Binary

def cols₁ : Fin 5 → Letters := ![0,1,2,3,5]
def mask₁ : Fin 5 → ℕ := ![528,1296,1536,16,656]

def mask₂ : Fin 14 → ℕ := ![
  0x6f48a06d0760d00000000000000000,
  0xa402b0c406c0280500000000000000,
  0x128ae0370540a40300000000000000,
  0xdecd185a0ce0c40700000000000000,
  0xe64d185606e0e40400000000000000,
  0x4ac0e8c90160d00300000000000000,
  0xaa43e8560ce0f40700000000000000,
  0xfe0978f506c0780e00000000000000,
  0x754268cd0b60680f00000000000000,
  0x660b20f10ba0000700000000000000,
  0xbd0770320b40780b00000000000000,
  0x144948900cc0400b00000000000000,
  0xc50ac06d06e0880c00000000000000,
  0x4a4ed8ac06c0580f00000000000000]

def aux (i : Fin 14) : Letters := ⟨if i.val < 5 then i.val else i.val - 4,by split <;> omega⟩
def at2 (x : Letters → ℕ) (i : Fin 14) :=
  if i.val < 5 then x (aux i) else x 0 ^^^ x (aux i)

def pairSq (z x : ℕ) := pair2 z (ten 11 11 x x)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

theorem certify₁ : ∀ i j,
    pair1 (mask₁ i) (coord (cols₁ j)) + pair1 (mask₁ i) (J (cols₁ j)) =
      if i = j then 1 else 0 := by decide +kernel

theorem certify₂ : ∀ i j,
    pairSq (mask₂ i) (at2 coord j) + pairSq (mask₂ i) (at2 J j) =
      if i = j then 1 else 0 := by decide +kernel

theorem good₂ : ∀ i, test2 (mask₂ i) = true := by decide +kernel

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
variable {H : Type} [Group H] (x : Letters → H)

def mix (j : Fin 14) := if j.val < 5 then x (aux j) else x 0 * x (aux j)

theorem mix_first (f : H →* Test.Q A L) (v : Letters → ℕ)
    (hv : ∀ i, (Test.coord hn (f (x i))).toAdd = bits (v i)) (j : Fin 14) :
    (Test.coord hn (f (mix x j))).toAdd = vec (at2 v j) := by
  unfold mix at2
  split
  · exact hv _
  · rw [map_mul,map_mul]
    change (Test.coord hn (f (x 0))).toAdd + (Test.coord hn (f (x (aux j)))).toAdd = _
    rw [hv,hv]
    exact (line.xor _ _).symm

variable (f g : H →* Test.Q A L)
  (hf : ∀ i, (Test.coord hn (f (x i))).toAdd = bits (2^i.val))
  (hg : ∀ i, (Test.coord hn (g (x i))).toAdd = bits (J i))

include hf hg

theorem low (i : Fin 5) : ∃ p : Probe (Test.Q A L) 1,
    ∀ j, diff f g p (x (cols₁ j)) = if i = j then 1 else 0 := by
  obtain ⟨p,hp⟩ := probe1 hn (dot1 (mask₁ i))
  have read (y : Test.Q A L) (n : ℕ) (hy : (Test.coord hn y).toAdd = bits n) :
      p.φ (letter y) = pair1 (mask₁ i) n := by
    obtain ⟨y,rfl⟩ := Test.surj A L y
    change y.a = vec n at hy
    rw [hp,hy,dot1_read]
  refine ⟨p,fun j => ?_⟩
  rw [diff,read _ _ (hf _),read _ _ (hg _)]
  exact certify₁ i j

include h

theorem high (i : Fin 14) : ∃ p : Probe (Test.Q A L) 2,
    ∀ j, diff f g p (mix x j ^ 2) = if i = j then 1 else 0 := by
  obtain ⟨p,hp⟩ := probe2 h hn (mask₂ i) (good₂ i)
  have read (y : Test.Q A L) (n : ℕ) (hy : (Test.coord hn y).toAdd = vec n) :
      p.φ (letter (y^2)) = pairSq (mask₂ i) n := by
    obtain ⟨y,rfl⟩ := Test.surj A L y
    change y.a = vec n at hy
    rw [← map_pow,hp,M.square,hy,← ten11,dot2_read]
    rfl
  refine ⟨p,fun j => ?_⟩
  rw [diff,map_pow,map_pow,read _ _ (mix_first hn x f coord hf j),
    read _ _ (mix_first hn x g J hg j)]
  exact certify₂ i j

theorem index {G : Type} [Group G] [Finite G] (ι : H →* G)
    (F : Subgroup G) (he : ∀ a, ι a ∈ F → f a = g a) : 524288 ≤ F.index := by
  apply index_of_separation f g (fun j => x (cols₁ j)) (fun j => mix x j ^ 2)
    (low hn x f g hf hg) (high h hn x f g hf hg) _ ι F he
  exact fun _ => square_mem K H (n := 1) (by simp)

end Orbit

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
variable {H : Type} [Group H] (φ : H →* Test.Q A L) (σ : H →* H) (x : Letters → H)
  (hf : ∀ i, (Test.coord hn (φ (x i))).toAdd = bits (2^i.val))
  (hg : ∀ i, (Test.coord hn (φ (σ (x i)))).toAdd = bits (J i))

include h hf hg

theorem fixed_index [Finite H] (F : Subgroup H) (he : ∀ a ∈ F, σ a = a) :
    524288 ≤ F.index := by
  apply Orbit.index h hn x φ (φ.comp σ) hf hg (MonoidHom.id H) F
  intro a ha
  rw [MonoidHom.comp_apply,he a ha]

theorem centralizer_index {G : Type} [Group G] [Finite G] (ι : H →* G)
    (hi : Function.Injective ι) (c : G) (hc : ∀ a, ι (σ a) = c * ι a * c⁻¹) :
    524288 ≤ (Subgroup.centralizer ({c} : Set G)).index := by
  apply Orbit.index h hn x φ (φ.comp σ) hf hg ι _
  intro a ha
  apply congrArg φ
  apply hi
  rw [hc,(Subgroup.mem_centralizer_iff.mp ha) c (Set.mem_singleton _),mul_inv_cancel_right]

end UnitDistance.MixedTower.Groups
