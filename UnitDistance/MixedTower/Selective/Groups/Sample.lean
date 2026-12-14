module

public import UnitDistance.MixedTower.Selective.Groups.Obstruction
public import UnitDistance.MixedTower.Selective.Intersection
public import UnitDistance.MixedTower.Selective.Groups.Normalizes

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open FilteredHilbert

variable {G : Type} [Group G]

open ProCGroups
variable {A : Dyadics} {L : Lifts} {h : Realizes L} {hn : Native A L} {r : Fin 4 → Cut A L}

theorem line_index : line.index = 2^10 := by
  have he : (Multiplicative.ofAdd (bits 2019) : Elementary.D 11)^2 = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [pow_two,CharTwo.add_self_eq_zero]
  have hn' : (Multiplicative.ofAdd (bits 2019) : Elementary.D 11) ≠ 1 := by
    intro he
    exact (by decide : bits 2019 0 ≠ 0) (congrArg (fun v : Elementary.D 11 => v.toAdd 0) he)
  have hc : Nat.card line = 2 := by rw [line,Nat.card_zpowers,orderOf_eq_prime he hn']
  have hu := line.index_mul_card
  rw [hc,Elementary.card] at hu
  omega

/-- A hypothetical finite coset stage retaining the detector. -/
structure Sample (h : Realizes L) (hn : Native A L) (r : Fin 4 → Cut A L)
    (G : Type) [Group G] [Finite G] where
  p : Cut A L →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of G)
  onto : Function.Surjective p
  test : G →* Test.Q A L
  read : ∀ x, test (p x) = (detector h hn).projection x
  small : p.toMonoidHom.ker ≤ N h hn r

namespace Sample
variable [Finite G] (s : Sample h hn r G)

def out : Cut A L →* G := s.p.toMonoidHom
def g (i : Letters) : G := s.out (project A L (sourceGen i))
def f (j : Index) : LocalGroup A j →* G := s.out.comp (localMap A L j)
def S := (N h hn r).map s.out
def band := (U h hn).map s.out
def moveBy (i : Fin 4) := s.out (r i)
def readBits : G →* Elementary.D 11 := (Test.coord hn).comp s.test

include s in
theorem hp : IsPGroup 2 G := by
  have he := isPGroup_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 11)
    (s.p.comp (project A L)) (s.onto.comp (project_surjective A L))

  exact he

theorem gen : Subgroup.closure (Set.range s.g) = ⊤ :=
  generates_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 11)
    (s.p.comp (project A L)) (s.onto.comp (project_surjective A L))

theorem read_out (x : Cut A L) : s.readBits (s.out x) = labelMap h hn x := by
  change Test.coord hn (s.test (s.p x)) = _
  rw [s.read]
  rfl

theorem read_gen (i : Letters) : s.readBits (s.g i) = Elementary.gen 11 i := by
  rw [g,read_out]
  change (detector h hn).coord ((detector h hn).lift (sourceGen i)) = _
  rw [Model.lift_gen,Model.read]

theorem read_local (j : Index) (i : Fin (arity j)) :
    (s.readBits (s.f j (localGen A j i))).toAdd = bits (label j i) := by
  rw [f,MonoidHom.comp_apply,read_out]
  exact (detector h hn).elementary_local h j i

theorem read_surj : Function.Surjective s.readBits := by
  have hu : Subgroup.closure (Set.range (Elementary.gen 11)) ≤ s.readBits.range := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,s.read_gen i⟩
  exact fun y => hu (show y ∈ Subgroup.closure (Set.range (Elementary.gen 11)) by
    rw [Elementary.gen_top];trivial)

theorem band_eq : s.band = line.comap s.readBits := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [Subgroup.mem_comap,s.read_out]
    exact hy
  · intro hx
    obtain ⟨y,hy⟩ := s.onto x
    change s.out y = x at hy
    subst x
    rw [Subgroup.mem_comap,s.read_out] at hx
    exact ⟨y,hx,rfl⟩

theorem band_card : 2^10 * Nat.card s.band = Nat.card G := by
  have hi : s.band.index = 2^10 := by
    rw [s.band_eq,Subgroup.index_comap_of_surjective line s.read_surj,line_index]
  rw [←hi,Subgroup.index_mul_card]

theorem band_low : D G 2 ≤ s.band := by
  rw [s.band_eq]
  intro x hx
  have he : s.readBits x = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    let χ := (Model.component i).comp s.readBits
    have hv : (Short.Probe.ofChar χ).φ (letter x) = 0 := (Short.Probe.ofChar χ).kill hx
    rwa [Short.Probe.ofChar_letter] at hv
  rw [Subgroup.mem_comap,he]
  exact line.one_mem

theorem band_norm : s.band ≤ Subgroup.normalizer s.S := by
  apply Subgroup.le_normalizer_iff.mpr
  rintro _ ⟨u,hu,rfl⟩ _ ⟨x,hx,rfl⟩
  exact ⟨_,conj_mem h hn r hu hx,by rw [map_mul,map_mul,map_inv]⟩

theorem near : s.S ≤ D G 4 := map_N_dimension h hn r s.p

theorem selected (i : Fin 4) (hi : quaternion i = true) :
    move (s.f (dy i)) (s.moveBy i) (rotor A (dy i)) ∈ s.S := by
  refine ⟨_,ell_mem h hn r i hi,?_⟩
  rw [shifted,map_mul,map_mul,map_inv]
  rfl

end Sample
end UnitDistance.MixedTower.Selective
