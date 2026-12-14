module

public import UnitDistance.MixedTower.Selective.Groups.Core
public import UnitDistance.MixedTower.Selective.Groups.Boundary

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open JenningsCollection

variable {G : Type} [Group G]

variable {I L : Type} [Group L] (f : L →* G)

def act (a : R G) : (I → R L) →ₗ[K] (I → R G) where
  toFun v i := a * induced K L f (v i)
  map_add' x y := by funext i; simp [mul_add]
  map_smul' r x := by funext i; simp

def coeff (v : I → R L) : R G →ₗ[K] (I → R G) where
  toFun a := act f a v
  map_add' a b := by funext i; simp [act,add_mul]
  map_smul' r a := by funext i; simp [act]

theorem act_add (a b : R G) (v : I → R L) :
    act f (a+b) v = act f a v + act f b v := map_add (coeff f v) a b

theorem act_mul (a b : R G) (v : I → R L) :
    act f (a*b) v = a • act f b v := by funext i; simp [act,mul_assoc]

theorem act_comp (a : R G) (b : R L) (v : I → R L) :
    act f (a * induced K L f b) v = act f a (b • v) := by funext i; simp [act,mul_assoc]

theorem act_letter (a : R G) (x : L) (v : I → R L) :
    act f (a * letter (f x)) v = act f a (letter x • v) := by
  simpa [letter] using act_comp f a (letter x) v

theorem act_mem {a : R G} {m n : ℕ} {v : I → R L} (ha : a ∈ Fil G m)
    (hv : v ∈ row L I n) : act f a v ∈ row G I (n+m) := by
  rw [add_comm]
  exact mem_row.mpr fun i => mul_mem_add K G ha (induced_mem_power K L f _ _ (mem_row.mp hv i))

def productRows (X : Submodule K (R G)) (Y : Submodule K (I → R L)) :=
  Submodule.span K {v | ∃ a ∈ X, ∃ u ∈ Y, v = act f a u}

theorem productRows_le {X : Submodule K (R G)} {Y : Submodule K (I → R L)}
    {Z : Submodule K (I → R G)}
    (h : ∀ a ∈ X, ∀ u ∈ Y, act f a u ∈ Z) : productRows f X Y ≤ Z := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,u,hu,rfl⟩
  exact h a ha u hu

theorem productRows_mem {X : Submodule K (R G)} {Y : Submodule K (I → R L)}
    {a : R G} {u : I → R L} (ha : a ∈ X) (hu : u ∈ Y) :
    act f a u ∈ productRows f X Y :=
  Submodule.subset_span ⟨a,ha,u,hu,rfl⟩

theorem productRows_core (a b : Block G) (Y : Submodule K (I → R L)) :
    productRows f (a.core b) Y = ⨆ z, Y.map (act f (a.rel b z)) := by
  refine le_antisymm (productRows_le f ?_) (iSup_le ?_)
  · intro x hx u hu
    change x ∈ (⨆ z, Y.map (act f (a.rel b z))).comap (coeff f u)
    refine (show a.core b ≤ _ from Submodule.span_le.mpr ?_) hx
    rintro _ ⟨z,rfl⟩
    exact (le_iSup (fun z => Y.map (act f (a.rel b z))) z) ⟨u,hu,rfl⟩
  · rintro z _ ⟨u,hu,rfl⟩
    exact productRows_mem f (a.core_mem b z) hu

theorem productRows_mass [Finite G] [Finite L] [Fintype I] {N : ℕ} {t : ℝ}
    (hg : Good (Fil G) N t) (hl : Good (Fil L) N t)
    (a b : Block G) (Y : Submodule K (I → R L)) :
    mass (row G I) (productRows f (a.core b) Y) N t ≤
      t^a.maxWt * b.cost t * mass (row L I) Y N t := by
  rw [productRows_core,Block.cost,Finset.mul_sum,Finset.sum_mul]
  refine ((hg.vec I).sum _).trans (Finset.sum_le_sum (fun z _ => ?_))
  rw [←pow_add]
  apply (hl.vec I).map_shift (hg.vec I)
  rintro n _ ⟨x,hx,rfl⟩
  exact act_mem f (mul_mem_add K G a.e_mem (b.mon_mem z)) hx.2

end UnitDistance.MixedTower.Selective
