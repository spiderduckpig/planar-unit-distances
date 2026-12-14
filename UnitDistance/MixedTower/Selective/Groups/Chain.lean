module

public import UnitDistance.Octic.Short.Graded
public import UnitDistance.JenningsAdaptedProduct
public import UnitDistance.JenningsBinaryHilbert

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

abbrev D (G : Type) [Group G] := dimensionSubgroup K G

/-! A relative family of homogeneous directions.  The subgroups use the
ambient dimension filtration even when their intrinsic filtrations differ. -/

structure Block (G : Type) [Group G] where
  r : ℕ
  g : Fin r → G
  w : Fin r → ℕ
  pos : ∀ i, 1 ≤ w i
  mem : ∀ i, g i ∈ D G (w i)

namespace Block
variable (b c : Block G)

def dirs (n : ℕ) : Subgroup G :=
  Subgroup.closure {x | ∃ i, n ≤ b.w i ∧ x = b.g i}

structure Fits (T S : Subgroup G) : Prop where
  le : T ≤ S
  inside : ∀ i, b.g i ∈ S
  gen : ∀ n, S ⊓ D G n ≤ T ⊓ D G n ⊔ b.dirs n
  card : Nat.card T * 2^b.r = Nat.card S

def join : Block G where
  r := b.r + c.r
  g := Fin.addCases b.g c.g
  w := Fin.addCases b.w c.w
  pos := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using b.pos j
    · intro j; simpa using c.pos j
  mem := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa using b.mem j
    · intro j; simpa using c.mem j

theorem dirs_join (n : ℕ) : (b.join c).dirs n = b.dirs n ⊔ c.dirs n := by
  refine le_antisymm (Subgroup.closure_le _ |>.mpr ?_) (sup_le
    ((Subgroup.closure_le _).mpr ?_) ((Subgroup.closure_le _).mpr ?_))
  · rintro x ⟨i,hi,rfl⟩
    change Fin (b.r+c.r) at i
    revert hi
    refine Fin.addCases ?_ ?_ i
    · intro j hj
      apply (le_sup_left : b.dirs n ≤ b.dirs n ⊔ c.dirs n)
      exact Subgroup.subset_closure ⟨j,by simpa [join] using hj,by simp [join]⟩
    · intro j hj
      apply (le_sup_right : c.dirs n ≤ b.dirs n ⊔ c.dirs n)
      exact Subgroup.subset_closure ⟨j,by simpa [join] using hj,by simp [join]⟩
  · rintro x ⟨i,hi,rfl⟩
    exact Subgroup.subset_closure ⟨Fin.castAdd c.r i,by simpa [join],by simp [join]⟩
  · rintro x ⟨i,hi,rfl⟩
    exact Subgroup.subset_closure ⟨Fin.natAdd b.r i,by simpa [join],by simp [join]⟩

variable {b c} {T S H : Subgroup G}

theorem Fits.join (hb : b.Fits T S) (hc : c.Fits S H) : (b.join c).Fits T H where
  le := hb.le.trans hc.le
  inside := by
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simpa [Block.join] using hc.le (hb.inside j)
    · intro j; simpa [Block.join] using hc.inside j
  gen n := by
    rw [dirs_join, ←sup_assoc]
    exact (hc.gen n).trans (sup_le_sup_right (hb.gen n) _)
  card := by
    change Nat.card T * 2^(b.r+c.r) = _
    rw [pow_add, ←mul_assoc, hb.card, hc.card]

def empty (G : Type) [Group G] : Block G :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem empty_fits (S : Subgroup G) : (empty G).Fits S S :=
  ⟨le_rfl, fun i => i.elim0, fun _ => le_sup_left, by simp [empty]⟩

def single (x : G) (n : ℕ) (hn : 1 ≤ n) (hx : x ∈ D G n) : Block G :=
  ⟨1,fun _ => x, fun _ => n, fun _ => hn, fun _ => hx⟩

private theorem enlarge [Finite G] (T : Subgroup G) (x : G) (hx : x ∉ T)
    (hs : x^2 ∈ T) (hc : ∀ a ∈ T, x*a*x⁻¹ ∈ T) :
    ∃ Z : Subgroup G, (∀ a, a ∈ Z ↔ a ∈ T ∨ ∃ t ∈ T, a = t*x) ∧
      Nat.card T * 2 = Nat.card Z := by
  let Z : Subgroup G := {
    carrier := {a | a ∈ T ∨ ∃ t ∈ T, a = t*x}
    one_mem' := .inl T.one_mem
    mul_mem' := by
      rintro a b (ha|⟨t,ht,rfl⟩) (hb|⟨u,hu,rfl⟩)
      · exact .inl (T.mul_mem ha hb)
      · exact .inr ⟨_, T.mul_mem ha hu, by group⟩
      · exact .inr ⟨_, T.mul_mem ht (hc b hb), by group⟩
      · exact .inl (by simpa only [pow_two,mul_assoc,inv_mul_cancel_left]
          using T.mul_mem (T.mul_mem ht (hc u hu)) hs)
    inv_mem' := by
      rintro a (ha|⟨t,ht,rfl⟩)
      · exact .inl (T.inv_mem ha)
      · exact .inr ⟨_, T.mul_mem (T.inv_mem hs) (hc _ (T.inv_mem ht)), by group⟩ }
  let f : T ⊕ T → Z := Sum.elim
    (fun a => ⟨a,.inl a.property⟩) (fun a => ⟨a.val*x,.inr ⟨_,a.property,rfl⟩⟩)
  have hne (a b : T) (he : a.val = b.val*x) : False := by
    have := T.mul_mem (T.inv_mem b.property) a.property
    rw [he,inv_mul_cancel_left] at this
    exact hx this
  have hf : Function.Bijective f := by
    constructor
    · rintro (a|a) (b|b) he <;> have h := congrArg Subtype.val he
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact (hne a b h).elim
      · exact (hne b a h.symm).elim
      · exact congrArg Sum.inr (Subtype.ext (mul_right_cancel (show a.val*x = b.val*x from h)))
    · rintro ⟨a,ha|⟨t,ht,rfl⟩⟩
      · exact ⟨.inl ⟨a,ha⟩,rfl⟩
      · exact ⟨.inr ⟨t,ht⟩,rfl⟩
  exact ⟨Z,fun _ => Iff.rfl,by simpa [Nat.card_sum,mul_two] using Nat.card_congr (Equiv.ofBijective f hf)⟩

variable [Finite G] (hG : IsPGroup 2 G)

include hG in
private theorem step (h : T < S) : ∃ Z : Subgroup G, T < Z ∧ Z ≤ S ∧
    ∃ b : Block G, b.Fits T Z := by
  have hex : ∃ k, S ⊓ D G (k+1) ≤ T :=
    ⟨Nat.card G, by rw [D, dimensionSubgroup_eq_bot_of_card_le G 2 hG _ (by omega),inf_bot_eq]
                    exact bot_le⟩
  let n := Nat.find hex
  have hnext : S ⊓ D G (n+1) ≤ T := Nat.find_spec hex
  have hn : 1 ≤ n := by
    by_contra! hn
    rw [show n = 0 by omega,zero_add,D,dimensionSubgroup_one,inf_top_eq] at hnext
    exact h.not_ge hnext
  have hnle : ¬ S ⊓ D G n ≤ T := by
    intro hnle
    have := Nat.find_min hex (show n-1 < n by omega)
    exact this (by rwa [Nat.sub_add_cancel hn])
  obtain ⟨x,⟨hx,hxn⟩,hxt⟩ := Set.not_subset.mp (show ¬ (↑(S ⊓ D G n) : Set G) ⊆ T from hnle)
  have hs : x^2 ∈ T := hnext ⟨S.pow_mem hx _,
    dimensionSubgroup_antitone K G (show n+1 ≤ 2*n by omega) (square_mem K G hxn)⟩
  have hc (a : G) (ha : a ∈ T) : x*a*x⁻¹ ∈ T := by
    have hm := hnext (show x*a*x⁻¹*a⁻¹ ∈ S ⊓ D G (n+1) from
      ⟨S.mul_mem (S.mul_mem (S.mul_mem hx (h.le ha)) (S.inv_mem hx)) (S.inv_mem (h.le ha)),
        commutator_mem K G hxn (by simp)⟩)
    simpa using T.mul_mem hm ha
  obtain ⟨Z,hZ,hcard⟩ := enlarge T x hxt hs hc
  have htz : T ≤ Z := fun a ha => (hZ a).mpr (.inl ha)
  have hxz : x ∈ Z := (hZ x).mpr (.inr ⟨1,T.one_mem,(one_mul x).symm⟩)
  have hzs : Z ≤ S := by
    intro a ha
    rcases (hZ a).mp ha with ha|⟨t,ht,rfl⟩
    · exact h.le ha
    · exact S.mul_mem (h.le ht) hx
  refine ⟨Z,⟨htz,fun hz => hxt (hz hxz)⟩,hzs,single x n hn hxn,htz,fun _ => hxz,?_,?_⟩
  · intro k a ha
    by_cases hk : k ≤ n
    · rcases (hZ a).mp ha.1 with ht|⟨t,ht,rfl⟩
      · exact le_sup_left (a := T ⊓ D G k) ⟨ht,ha.2⟩
      have htk : t ∈ D G k := by
        simpa using (D G k).mul_mem ha.2 ((D G k).inv_mem
          (dimensionSubgroup_antitone K G hk hxn))
      apply Subgroup.mul_mem
      · exact le_sup_left (a := T ⊓ D G k) ⟨ht,htk⟩
      · apply (le_sup_right : (single x n hn hxn).dirs k ≤ _ ⊔ (single x n hn hxn).dirs k)
        exact Subgroup.subset_closure ⟨(0 : Fin 1),hk,rfl⟩
    · exact le_sup_left (a := T ⊓ D G k) ⟨hnext ⟨hzs ha.1,
        dimensionSubgroup_antitone K G (by omega : n+1 ≤ k) ha.2⟩,ha.2⟩
  · simpa [single] using hcard

include hG in
theorem exists_fits {T : Subgroup G} (h : T ≤ S) : ∃ b : Block G, b.Fits T S := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact ⟨_,empty_fits _⟩
  obtain ⟨Z,hz,hle,b,hb⟩ := step hG hlt
  obtain ⟨c,hc⟩ := exists_fits hle
  exact ⟨_,hb.join hc⟩
termination_by Nat.card G - Nat.card T
decreasing_by
  have h₁ : Nat.card T < Nat.card Z := Set.ncard_lt_ncard
    (show (T : Set G) ⊂ Z from hz) (Set.toFinite _)
  have h₂ : Nat.card Z ≤ Nat.card G := Nat.card_le_card_of_injective _ (Subtype.val_injective)
  omega

end Block
end UnitDistance.MixedTower.Selective
