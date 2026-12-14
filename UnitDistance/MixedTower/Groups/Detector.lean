module

public import UnitDistance.MixedTower.Groups.Magnus
public import UnitDistance.MixedTower.Groups.Consequence

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# A finite test quotient keeping all four Magnus degrees

Quotient the actual finite group by the images of the local word kernels.
No presentation bound for this quotient is needed. A reading descends
when invariant under the translated local relations. For the omitted
tame pair we prove the required invariance via the native consequence.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic
open scoped commutatorElement

abbrev X (L : Lifts) : Family M := evalFamily L M.gen

theorem X_first {L : Lifts} (h : Realizes L) (j : Index) (k : Fin (arity j)) :
    (X L j k).a = bits (label j k) := by
  change (M.first (completedWordEvaluation M M.gen (L j k))).toAdd = _
  rw [← completedWordEvaluation_naturality]
  exact h j k

namespace Test

variable (A : Dyadics) (L : Lifts)

def rels : Set M :=
  {x | ∃ (j : Index) (w : FreeGroup (Fin (arity j))),
    FreeGroup.lift (localGen A j) w = 1 ∧ FreeGroup.lift (X L j) w = x}

abbrev N := Subgroup.normalClosure (rels A L)
abbrev Q := M ⧸ N A L
abbrev π : M →* Q A L := QuotientGroup.mk' (N A L)

theorem surj : Function.Surjective (π A L) := QuotientGroup.mk'_surjective _
theorem hp : IsPGroup 2 (Q A L) := M.isTwo.of_surjective (π A L) (surj A L)

theorem local_ker (j : Index) : (FreeGroup.lift (localGen A j)).ker ≤
    (FreeGroup.lift (fun i => π A L (X L j i))).ker := by
  intro w hw
  change FreeGroup.lift (fun i => π A L (X L j i)) w = 1
  have he : (π A L).comp (FreeGroup.lift (X L j)) =
      FreeGroup.lift (fun i => π A L (X L j i)) := by
    apply FreeGroup.ext_hom
    intro i
    simp
  rw [← he,MonoidHom.comp_apply]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure
    (show FreeGroup.lift (X L j) w ∈ rels A L from ⟨j,w,hw,rfl⟩))

def map (j : Index) : LocalGroup A j →* Q A L :=
  (FreeGroup.lift (localGen A j)).liftOfSurjective (local_surjective A j)
    ⟨FreeGroup.lift (fun i => π A L (X L j i)), local_ker A L j⟩

theorem map_gen (j : Index) (i : Fin (arity j)) :
    map A L j (localGen A j i) = π A L (X L j i) := by
  have h : map A L j (FreeGroup.lift (localGen A j) (FreeGroup.of i)) =
      FreeGroup.lift (fun k => π A L (X L j k)) (FreeGroup.of i) :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  simpa only [FreeGroup.lift_apply_of] using h

variable {A L}

theorem factor (hn : Native A L) {P : Type} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (u : M →* P) (hu : Partial (fun j i => u (X L j i))) : N A L ≤ u.ker := by
  have eq : evalFamily L (fun i => u (M.gen i)) = (fun j i => u (X L j i)) := by
    funext j k
    exact completedWordEvaluation_naturality M P M.gen u (L j k)
  have ho := omitted_comm hn hp (fun i => u (M.gen i)) (eq.symm ▸ hu)
  rw [eq] at ho
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j,w,hw,rfl⟩
  obtain ⟨φ,hφ⟩ := hu.maps A j (fun _ => ho)
  have he : u.comp (FreeGroup.lift (X L j)) = φ.comp (FreeGroup.lift (localGen A j)) := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply,FreeGroup.lift_apply_of,hφ]
  change u.comp (FreeGroup.lift (X L j)) w = 1
  rw [he,MonoidHom.comp_apply,hw,map_one]

theorem elementary (Y : Family (Elementary.D 11)) : Partial Y := by
  have sq (v : Elementary.D 11) : v ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [pow_two,CharTwo.add_self_eq_zero]
  have com (u v : Elementary.D 11) : ⁅u,v⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  refine ⟨?_,fun _ _ => sq _,fun _ _ => mul_comm _ _,fun _ => sq _⟩
  intro i
  have fourth (x : Elementary.D 11) : x ^ 4 = 1 := by
    rw [show 4 = 2*2 by rfl,pow_mul,sq x,one_pow]
  have eighth (x : Elementary.D 11) : x ^ 8 = 1 := by
    rw [show 8 = 2*4 by rfl,pow_mul,sq x,one_pow]
  exact ⟨eighth _,fourth _,sq _,sq _,fourth _,sq _,sq _,sq _,sq _,com _ _,com _ _,com _ _,
    com _ _,fun _ => sq _,fun _ => com _ _,fun x _ y _ => mul_comm x y⟩

def coord (hn : Native A L) : Q A L →* Elementary.D 11 :=
  QuotientGroup.lift (N A L) M.first (factor hn (Elementary.isTwo 11) M.first (elementary _))

def model (hn : Native A L) (hd : Detected A (map A L)) : Model A L (Q A L) where
  hp := hp A L
  gen i := π A L (M.gen i)
  coord := coord hn
  read _ := rfl
  maps := map A L
  eval j k := by rw [map_gen,completedWordEvaluation_naturality]; rfl
  detect := hd

end Test

/-- Left and right translation kernel of a single reading. -/
def invariant (t : M → Octic.Short.K) : Subgroup M where
  carrier := {x | ∀ l r, t (l*x*r) = t (l*r)}
  one_mem' _ _ := by simp
  mul_mem' {x y} hx hy l r := by
    rw [← mul_assoc,hy (l*x) r,hx]
  inv_mem' {x} hx l r := by
    simpa using (hx (l*x⁻¹) r).symm

instance invariant_normal (t : M → Octic.Short.K) : (invariant t).Normal where
  conj_mem x hx g := by
    intro l r
    have h := hx (l*g) (g⁻¹*r)
    simpa [mul_assoc] using h

abbrev readMap (t : M → Octic.Short.K) : M →* (M ⧸ invariant t) :=
  QuotientGroup.mk' (invariant t)

theorem readMap_eq (t : M → Octic.Short.K) (x y : M) :
    readMap t x = readMap t y ↔ ∀ l r, t (l*x*r) = t (l*y*r) := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  change QuotientGroup.mk (x*y⁻¹) = (1 : M ⧸ invariant t) ↔ _
  rw [QuotientGroup.eq_one_iff]
  constructor
  · intro h l r
    simpa [mul_assoc] using h l (y*r)
  · intro h l r
    simpa [mul_assoc] using h l (y⁻¹*r)

theorem descend {A : Dyadics} {L : Lifts} (hn : Native A L)
    (t : M → Octic.Short.K) (h : Partial (fun j i => readMap t (X L j i)))
    (x y : M) (he : Test.π A L x = Test.π A L y) : t x = t y := by
  have hle := Test.factor hn (M.isTwo.of_surjective _ (QuotientGroup.mk'_surjective _))
    (readMap t) h
  have hx : x*y⁻¹ ∈ Test.N A L := by
    apply (QuotientGroup.eq_one_iff _).mp
    change Test.π A L (x*y⁻¹) = 1
    rw [map_mul,map_inv,he,mul_inv_cancel]
  have hy : readMap t x = readMap t y := by
    rw [← mul_inv_eq_one,← map_inv,← map_mul]
    exact hle hx
  simpa using (readMap_eq t x y).mp hy 1 1

end UnitDistance.MixedTower.Groups
