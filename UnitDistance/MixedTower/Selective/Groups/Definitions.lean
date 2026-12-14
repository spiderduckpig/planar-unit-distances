module

public import UnitDistance.MixedTower.Groups.Layer

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical

/-! The subgroup of the mixed tower with selected local involutions killed. -/

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)

def labelMap : Cut A L →* Elementary.D 11 :=
  (Test.coord hn).comp (detector h hn).projection

def line : Subgroup (Elementary.D 11) :=
  Subgroup.zpowers (Multiplicative.ofAdd (bits 2019))

def U : Subgroup (Cut A L) := line.comap (labelMap h hn)

def ell (A : Dyadics) (L : Lifts) (i : Fin 4) : Cut A L :=
  localMap A L (dy i) ((A.data i).a₁ ^ 2)

variable (r : Fin 4 → Cut A L)

/-- The shift permits any choice of the absolute primes extending the dyadic places. -/
def shifted (r : Fin 4 → Cut A L) (i : Fin 4) : Cut A L :=
  r i * ell A L i * (r i)⁻¹

def selected : Set (Cut A L) :=
  {x | ∃ u : Cut A L, u ∈ U h hn ∧ ∃ i : Fin 4, quaternion i = true ∧
    x = u * shifted r i * u⁻¹}

def N : Subgroup (Cut A L) := (Subgroup.closure (selected h hn r)).topologicalClosure

theorem ell_mem (i : Fin 4) (hi : quaternion i = true) : shifted r i ∈ N h hn r := by
  apply Subgroup.le_topologicalClosure
  exact Subgroup.subset_closure (show shifted r i ∈ selected h hn r from
    ⟨1,Subgroup.one_mem _,i,hi,by simp⟩)

end UnitDistance.MixedTower.Selective
