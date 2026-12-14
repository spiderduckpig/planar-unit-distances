module

public import UnitDistance.MixedTower.Interface.Bounded
public import UnitDistance.MixedTower.Base.Labels.Table
public import UnitDistance.MixedTower.Local.Generation
public import UnitDistance.MixedTower.Relations.Blocked

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The four dyadic rows
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Groups Relations Base.Labels
open scoped ValuativeRel

variable {B : Type} [Field B] [NumberField B] (D : Base.Data B) (i : Fin 4)

structure DyRow where
  G : Type
  [group : Group G]
  [finite : Finite G]
  p : Local.Presentation (quaternion i) G
  s : Local.Lifts (D.dyadic i)
  δ : Abs (D.dyPlace i) →ₜ* Disc G
  letters : ∀ j, δ (dyLetter s j) = ![p.a,p.b,p.c,p.f] j
  bound : Bounded δ (quaternion i)

attribute [instance] DyRow.group DyRow.finite

theorem dyRow_of_field
    (E : IntermediateField (Base.completion (D.dyPlace i))
      (AlgebraicClosure (Base.completion (D.dyPlace i))))
    [FiniteDimensional (Base.completion (D.dyPlace i)) E]
    [IsGalois (Base.completion (D.dyPlace i)) E]
    (P : Local.Presentation (quaternion i) Gal(E/Base.completion (D.dyPlace i)))
    (s : Local.Lifts (D.dyadic i))
    (b : Local.LocalBounds (Base.completion (D.dyPlace i)) E (quaternion i))
    (ha : AlgEquiv.restrictNormalHom E s.a = P.a)
    (hb : AlgEquiv.restrictNormalHom E s.b = P.b)
    (hc : AlgEquiv.restrictNormalHom E s.c = P.c)
    (hf : AlgEquiv.restrictNormalHom E s.f = P.f) :
    Nonempty (DyRow D i) := by
  let ψ : Gal(E/Base.completion (D.dyPlace i)) →ₜ* Disc Gal(E/Base.completion (D.dyPlace i)) :=
    ⟨MonoidHom.id _,continuous_of_discreteTopology⟩
  let δ := ψ.comp (⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩ :
    Abs (D.dyPlace i) →ₜ* Gal(E/Base.completion (D.dyPlace i)))
  refine ⟨⟨_,P,s,δ,?_,⟨E,inferInstance,inferInstance,E.restrictNormalHom_ker.symm,b⟩⟩⟩
  intro j
  fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hf

variable {D i} (r : DyRow D i)

abbrev DyRow.x := dyLetter r.s

theorem DyRow.gen : Generates r.x := by
  intro H _ _ _ _ ρ hp hs
  have he : Set.range (fun j => ρ (r.x j)) = {ρ r.s.a,ρ r.s.b,ρ r.s.c,ρ r.s.f} := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [DyRow.x,dyLetter]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  rw [he]
  exact r.s.generates H ρ hp hs

theorem DyRow.reads (j : Fin 4) :
    (D.χ (restrict _ (r.x j))).toAdd = bits (Groups.label (dy i) j) := by
  funext n
  exact label _ D _ _ _ (D.dy_label i r.s j n)

theorem DyRow.blocks (j : Relations.Place) (x : Len j → Abs (D.dyPlace i))
    (hx : Generates x) (hc : x (mark j) = r.s.c)
    (hl : ∀ k, ∃ l : Fin 4, x k = r.x l ∧ (k ≠ last j ↔ l ≠ 3)) :
    BlocksLift j x := by
  let u := (D.dyadic i).uc
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (Base.completion (D.dyPlace i)) (AlgebraicClosure (Base.completion (D.dyPlace i)))
      (u : Base.completion (D.dyPlace i)))
    (by decide : 0 < 2)
  have ha : Local.HasArtin _ (x (mark j)) u := by rw [hc]; exact r.s.hc
  apply Relations.blocked hz j x hx ha
  intro k
  obtain ⟨l,he,hm⟩ := hl k
  rw [he,hm]
  apply D.dy_tau i r.s l z
  simpa only [u,Local.Dyadic.coe_uc,map_ofNat] using hz

end UnitDistance.MixedTower.Interface
