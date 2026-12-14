module

public import UnitDistance.MixedTower.Selective.Groups.Saving
public import UnitDistance.MixedTower.Selective.Groups.Tuples
public import UnitDistance.MixedTower.Groups.Obstruction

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

abbrev Family (G : Type) [Group G] := ∀ j : Index, Submodule K (Fin (arity j) → R G)

def bundle (X : Family G) := Submodule.pi Set.univ X

def level (G : Type) [Group G] (n : ℕ) : Submodule K (Rows G) :=
  bundle (fun j => row G (Fin (arity j)) n)

theorem mem_bundle {x : Rows G} {X : Family G} : x ∈ bundle X ↔ ∀ j, x j ∈ X j := by
  simp [bundle,Submodule.mem_pi]

theorem mem_level {x : Rows G} {n : ℕ} :
    x ∈ level G n ↔ ∀ j i, x j i ∈ Fil G n := by
  simp only [level,mem_bundle,mem_row]

def bundleEquiv (X : Family G) : bundle X ≃ₗ[K] (∀ j : Index, X j) where
  toFun x j := ⟨x.val j,mem_bundle.mp x.property j⟩
  invFun x := ⟨fun j => x j,mem_bundle.mpr fun j => (x j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ} {t : ℝ}

theorem good_level (hg : Good (Fil G) n t) : Good (level G) n t := by
  refine ⟨?_,?_,?_,hg.pos,hg.one⟩
  · intro i k hi x hx
    exact mem_level.mpr fun j y => hg.anti hi (mem_level.mp hx j y)
  · apply top_unique
    exact fun x _ => mem_level.mpr fun _ _ => by simp [Fil]
  · apply bot_unique
    intro x hx
    change x = 0
    funext j i
    exact show x j i ∈ (⊥ : Submodule K (R G)) by rw [←hg.bot]; exact mem_level.mp hx j i

variable [Finite G]

theorem bundle_mass (X : Family G) :
    mass (level G) (bundle X) n t = ∑ j, mass (row G (Fin (arity j))) (X j) n t := by
  have hr (k : ℕ) : Module.finrank K ↥(bundle X ⊓ level G k) =
      ∑ j, Module.finrank K ↥(X j ⊓ row G (Fin (arity j)) k) := by
    have he : bundle X ⊓ level G k = bundle (fun j => X j ⊓ row G _ k) := by
      ext x
      simp only [Submodule.mem_inf,level,mem_bundle,forall_and]
    rw [he,(bundleEquiv _).finrank_eq,Module.finrank_pi_fintype]
  unfold mass value
  simp_rw [hr,Nat.cast_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.sum_sub_distrib,Finset.sum_mul]

variable {g : Letters → G} {w : Words}

omit [Finite G] in
theorem total_filtered (k : ℕ) : (level G k).map (total g w) ≤ row G Letters k := by
  rintro _ ⟨x,hx,rfl⟩
  rw [total_eq]
  apply Submodule.sum_mem
  intro j _
  exact foxSubstitution_filtered K G g (w j) k ⟨x j,mem_bundle.mp hx j,rfl⟩

omit [Finite G] in
theorem total_mem {X : Family G} (j : Index) {x : Fin (arity j) → R G} (hx : x ∈ X j) :
    foxSubstitution K G g (w j) x ∈ (bundle X).map (total g w) := by
  refine ⟨Pi.single j x,mem_bundle.mpr ?_,total_single j x⟩
  intro k
  by_cases hk : k = j
  · subst k
    rwa [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hk]
    exact Submodule.zero_mem _

theorem total_cost (hg : Good (Fil G) n t) {S : Subgroup G} {b : Block G}
    (hb : b.Fits ⊥ S) (hs : S ≤ D G 2) (q : Labels g w) (s : Relation g w)
    (X : Family G) (hx : ∀ a ∈ b.M, ∀ j, a • s.row j ∈ X j) :
    mass (row G Letters) ((bundle X).map (total g w)) n t +
      t * (1-(t/(1+t))^4) * mass (Fil G) b.M n t ≤
      ∑ j, mass (row G (Fin (arity j))) (X j) n t := by
  let Z := bundle X ⊓ (total g w).ker
  have hmem (k : ℕ) : (b.M ⊓ Fil G k).map s.multiply ≤ Z ⊓ level G (k+1) := by
    rintro _ ⟨a,ha,rfl⟩
    refine ⟨⟨mem_bundle.mpr (hx a ha.1),?_⟩,mem_level.mpr ?_⟩
    · change total g w (a • s.row) = 0
      rw [total_smul,s.zero,smul_zero]
    · intro j i
      exact mul_mem_add K G ha.2 (((mem_succ g w 1 _).mp s.mem j).1 i)
  have hdet (k : ℕ) : Fil G k ⊓ (level G (k+2)).comap s.multiply ≤ q.four.common.sub k := by
    intro x hx
    refine (s.exactLoss q).detect k ⟨hx.1,?_⟩
    intro i
    exact mem_bundle.mp (show s.multiply x ∈ level G (k+2) from hx.2) (tame i)
  have h := Share.saving hg (good_level hg) hb hs q.four s.multiply Z hmem hdet
  rw [←bundle_mass]
  exact (add_le_add_right h _).trans ((good_level hg).map (hg.vec Letters)
    (total g w) (bundle X) (fun k => (Submodule.map_mono inf_le_right).trans (total_filtered k)))

end UnitDistance.MixedTower.Selective
