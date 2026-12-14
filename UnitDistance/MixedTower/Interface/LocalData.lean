module

public import UnitDistance.MixedTower.Layers.Unramified
public import UnitDistance.MixedTower.Layers.Sparse
public import UnitDistance.MixedTower.Sieve.Apply
public import UnitDistance.MixedTower.Interface.Existence

@[expose] public section
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The arithmetic layer from local restrictions

The local field is the adjoin of the chosen global field inside the
algebraic closure of the adic completion. Its Galois group is the
image of the absolute local group by restriction.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface.Stage
open Layers

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D} (s : Stage R)

attribute [local instance] Base.stage_finite Base.stage_galois

scoped instance nf (U : OpenNormalSubgroup (Base.Γ B)) : NumberField (Base.stage U) :=
  NumberField.of_module_finite B _

abbrev inclusion : s.K →ₐ[B] AlgebraicClosure B := (Base.Omega B).val.comp s.K.val

theorem inside (x : s.K) : s.inclusion x ∈ Base.Omega B := x.val.property

abbrev E (v : Base.Place B) := Adjoined.field v s.inclusion

structure Restriction : Prop where
  card : ∀ v : Base.Place B,
    Nat.card Gal(s.E v / Base.completion v) = Nat.card (s.decomp v).range
  fixed : ∀ v : Base.Place B, (s.E v).fixingSubgroup = (s.decomp v).ker
  square : ∀ (i : Fin 3) (g : Gal(s.E (D.tmPlace i) / Base.completion (D.tmPlace i))),
    g ^ 2 = 1

def localData (b : s.Restriction) : LocalData B s.K where
  dy := D.dyPlace
  injective := D.dyPlace_injective
  norm := D.dyPlace_norm
  two i := by
    let v := D.dyPlace i
    let : FiniteDimensional (Base.completion v) (s.E v) := Adjoined.finite v s.inclusion
    let : IsGalois (Base.completion v) (s.E v) := Adjoined.galois v s.inclusion
    have h := (R.r i).bound.bounds (s.E v) ((b.fixed v).trans (s.dy_ker i))
    apply Adjoined.localDyadic v s.inclusion i h
    exact (b.card v).trans ((s.dy_card i).trans (by unfold e₂; split <;> decide))
  tame v h := by
    obtain ⟨i,rfl⟩ := D.tmPlace_exhaust v h.symm
    exact Adjoined.tame _ s.inclusion
      (by rw [D.tmPlace_norm]; split <;> norm_num)
      ((b.card _).trans (s.tm_card i)) (b.square i)
  seven v h := by
    obtain ⟨i,rfl⟩ := R.u.exhaust v h
    exact Adjoined.seven _ s.inclusion D s.inside h ((b.card _).trans (s.sv_card i))
  away v h := Adjoined.away v s.inclusion s.inside h

theorem sparse (b : s.Restriction) (h : Sieve.Higher D) : Sparse s.K := by
  apply Adjoined.sparse D (s.localData b).splitting s.inclusion
  intro v hv p d hp hl hd he
  exact (b.card v).symm ▸ Sieve.frobenius_bound s h v hv p d hp hl hd he

theorem arithmetic (b : s.Restriction) (h : Sieve.Higher D) :
    ∃ f : s.K →+* ℂ, ∃ c : Gal(s.K/ℚ), Layer s.K f c := by
  obtain ⟨f,c,hc,hi,_⟩ := s.signature
  obtain ⟨a,r,ha,hr⟩ := s.roots
  exact ⟨f,c,layer_of_local D (s.localData b) f c hc a r ha hr hi (s.sparse b h)⟩

end UnitDistance.MixedTower.Interface.Stage
