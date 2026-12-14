module

public import UnitDistance.MixedTower.Selective.Groups.Mass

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

open FilteredHilbert
variable {V : Type} [AddCommGroup V] [Module K V] {N : ℕ} {t : ℝ}

theorem jump (U : Submodule K V) {d : ℕ} (hd : d < N) (t : ℝ) :
    value K V (fun n => if n ≤ d then U else ⊥) N t =
      Module.finrank K U * t^d := by
  let J := fun n : ℕ => if n ≤ d then U else ⊥
  have hr (n : ℕ) : Module.finrank K ↥(J n) =
      if n ≤ d then Module.finrank K U else 0 := by
    by_cases hn : n ≤ d
    · rw [show J n = U by simp [J,hn],ite_eq_left hn]
    · rw [show J n = ⊥ by simp [J,hn],ite_eq_right hn,finrank_bot]
  change value K V J N t = _
  unfold value
  simp_rw [hr]
  rw [Finset.sum_eq_single d]
  · rw [ite_eq_left (le_refl d),ite_eq_right (Nat.not_succ_le_self _)]
    simp
  · intro n _ hn
    by_cases h : n < d
    · rw [ite_eq_left (show n ≤ d by omega),ite_eq_left (show n+1 ≤ d by omega)];simp
    · rw [ite_eq_right (show ¬ n ≤ d by omega),ite_eq_right (show ¬ n+1 ≤ d by omega)];simp
  · exact fun h => (h (Finset.mem_range.mpr hd)).elim

theorem Good.line [FiniteDimensional K V] {F : ℕ → Submodule K V} (h : Good F N t)
    {d : ℕ} {x : V} (hx : x ∈ F d) :
    mass F (Submodule.span K {x}) N t ≤ t^d := by
  by_cases h0 : x = 0
  · subst x
    have hz : (fun n => Submodule.span K {(0 : V)} ⊓ F n) = fun _ => ⊥ :=
      funext fun _ => by rw [Submodule.span_zero_singleton,bot_inf_eq]
    rw [mass,hz]
    simpa [value] using (pow_pos h.pos d).le
  have hd : d < N := by
    by_contra! he
    rw [h.ends he,Submodule.mem_bot] at hx
    exact h0 hx
  let U := Submodule.span K {x}
  have hi : U ≤ F d := (Submodule.span_singleton_le_iff_mem ..).mpr hx
  have he : Module.finrank K U = 1 := finrank_span_singleton h0
  have ht := jump U hd t
  rw [he,Nat.cast_one,one_mul] at ht
  rw [←ht]
  apply value_le_of_stage_le K V _ _ _ _ _ _ _ t h.pos.le h.one
  · rw [h.top,inf_top_eq,ite_eq_left (Nat.zero_le d)]
  · intro n
    split
    · rename_i hn
      exact le_inf le_rfl (hi.trans (h.anti hn))
    · exact bot_le
  · rw [ite_eq_right hd.not_ge]
  · rw [h.bot,inf_bot_eq]

def vec (I : Type) (U : Submodule K V) := piSpace K V (fun _ : I => U)

def vf (I : Type) (F : ℕ → Submodule K V) (n : ℕ) := vec I (F n)

variable {I : Type} {F : ℕ → Submodule K V}

theorem mem_vec {x : I → V} {U : Submodule K V} :
    x ∈ vec I U ↔ ∀ i, x i ∈ U := by simp [vec,piSpace,Submodule.mem_pi]

theorem vec_inf (I : Type) (U Z : Submodule K V) : vec I (U ⊓ Z) = vec I U ⊓ vec I Z := by
  ext x
  simp only [Submodule.mem_inf,mem_vec,forall_and]

theorem vec_top (I : Type) : vec I (⊤ : Submodule K V) = ⊤ := by
  ext; simp [mem_vec]

theorem vec_bot (I : Type) : vec I (⊥ : Submodule K V) = ⊥ := by
  ext; simp [mem_vec,funext_iff]

theorem Good.vec (h : Good F N t) (I : Type) : Good (vf I F) N t := by
  refine ⟨?_,by rw [vf,h.top,vec_top],by rw [vf,h.bot,vec_bot],h.pos,h.one⟩
  intro m n hmn x hx
  exact mem_vec.mpr fun i => h.anti hmn (mem_vec.mp hx i)

theorem mass_vec [Fintype I] [FiniteDimensional K V] (U : Submodule K V) :
    mass (vf I F) (vec I U) N t = Fintype.card I * mass F U N t := by
  have he : (fun n => vec I U ⊓ vf I F n) =
      fun n => piSpace K V (fun _ : I => U ⊓ F n) := funext fun _ => (vec_inf _ _ _).symm
  rw [mass,he,value_piSpace K V (fun _ : I => fun n => U ⊓ F n)]
  simp [mass]

abbrev row (G : Type) [Group G] (I : Type) := vf I (Fil G)

theorem mem_row {n : ℕ} {x : I → R G} :
    x ∈ row G I n ↔ ∀ i, x i ∈ Fil G n := mem_vec

def scale (I : Type) (a : R G) : (I → R G) →ₗ[K] (I → R G) where
  toFun x i := a * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp

theorem smul_mem_row {n m : ℕ} {x : I → R G} {a : R G}
    (ha : a ∈ Fil G m) (hx : x ∈ row G I n) : a • x ∈ row G I (m+n) :=
  mem_row.mpr fun i => mul_mem_add K G ha (mem_row.mp hx i)

end UnitDistance.MixedTower.Selective
