module

public import Mathlib.GroupTheory.Index
public import UnitDistance.MixedTower.Selective.Groups.Coset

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

namespace Block

variable {a b c : Block G} {T S H J : Subgroup G}

theorem Fits.exchange (ha : a.Fits T S) (hb : b.Fits S H) (hc : c.Fits H J) :
    ((a.join c).join b).Fits T J where
  le := (ha.join (hb.join hc)).le
  inside := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro k
      refine Fin.addCases ?_ ?_ k
      · intro x
        simpa [Block.join] using hc.le (hb.le (ha.inside x))
      · intro x
        simpa [Block.join] using hc.inside x
    · intro k
      simpa [Block.join] using hc.le (hb.inside k)
  gen n := by
    have he := ((ha.join hb).join hc).gen n
    simp only [dirs_join,sup_assoc] at he ⊢
    rwa [sup_comm (c.dirs n) (b.dirs n)]
  card := by
    have he := ((ha.join hb).join hc).card
    simp only [Block.join,add_assoc] at he ⊢
    rwa [add_comm c.r b.r]

/-- Adjoin directions from a subgroup modulo its intersection with a normal
subgroup that is comparable with every dimension subgroup. -/
theorem Fits.over [Finite G] [T.Normal] (hb : b.Fits (T ⊓ S) S)
    (ht : ∀ n, T ≤ D G n ∨ D G n ≤ T) : b.Fits T (T ⊔ S) where
  le := le_sup_left
  inside i := (le_sup_right : S ≤ T ⊔ S) (hb.inside i)
  gen n := by
    rcases ht n with h|h
    · rintro x ⟨hx,hx'⟩
      obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
      have hz' : z ∈ D G n := by simpa using (D G n).mul_mem ((D G n).inv_mem (h hy)) hx'
      apply Subgroup.mul_mem
      · exact (le_sup_left : T ⊓ D G n ≤ T ⊓ D G n ⊔ b.dirs n) ⟨hy,h hy⟩
      · exact (hb.gen n |>.trans (sup_le_sup_right (inf_le_inf_right _
          (inf_le_left : T ⊓ S ≤ T)) _)) ⟨hz,hz'⟩
    · exact (le_inf (inf_le_right.trans h) inf_le_right).trans le_sup_left
  card := by
    have he : 2^b.r = T.relIndex S := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(T ⊓ S)))
      rw [hb.card,mul_comm,Subgroup.relIndex_mul_card]
    rw [he,←Subgroup.relIndex_sup_left,mul_comm]
    simpa using Subgroup.relIndex_mul_card T (T ⊔ S)

variable {L : Type} [Group L] (f : L →* G)

def push (b : Block L) : Block G where
  r := b.r
  g i := f (b.g i)
  w := b.w
  pos := b.pos
  mem i := map_dimensionSubgroup_le K L f _ ⟨_,b.mem i,rfl⟩

theorem push_cost (b : Block L) (t : ℝ) : (b.push f).cost t = b.cost t := rfl

theorem push_mon (b : Block L) (z : b.Choice) :
    (b.push f).mon z = induced K L f (b.mon z) := by
  simp only [mon,binaryMonomial,map_list_prod,List.map_ofFn,push]
  congr 2
  funext i
  cases h : z i <;> simp [Function.comp,letter,h]

theorem Fits.push {b : Block L} {S T : Subgroup L} (hb : b.Fits T S)
    (hi : Function.Injective f) (hr : ∀ n x, f x ∈ D G n → x ∈ D L n) :
    (b.push f).Fits (T.map f) (S.map f) where
  le := Subgroup.map_mono hb.le
  inside i := ⟨_,hb.inside i,rfl⟩
  gen n := by
    rintro _ ⟨⟨x,hx,rfl⟩,hx'⟩
    let Z := T.map f ⊓ D G n ⊔ (b.push f).dirs n
    change x ∈ Z.comap f
    refine (hb.gen n |>.trans (sup_le ?_ ?_)) ⟨hx,hr n x hx'⟩
    · rintro y ⟨hy,hy'⟩
      exact (le_sup_left : T.map f ⊓ D G n ≤ Z) ⟨⟨y,hy,rfl⟩,
        map_dimensionSubgroup_le K L f _ ⟨y,hy',rfl⟩⟩
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i,hi,rfl⟩
      exact (le_sup_right : (b.push f).dirs n ≤ Z) (Subgroup.subset_closure ⟨i,hi,rfl⟩)
  card := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective T f hi).toEquiv.symm,
        Nat.card_congr (Subgroup.equivMapOfInjective S f hi).toEquiv.symm]
    exact hb.card

end Block
end UnitDistance.MixedTower.Selective
