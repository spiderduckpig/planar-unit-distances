module

public import UnitDistance.MixedTower.Local.Compositum
public import UnitDistance.MixedTower.Local.PresentationMap
public import UnitDistance.MixedTower.Local.ArtinLifts
public import UnitDistance.MixedTower.Local.Different

@[expose] public section

/-!
# Dyadic local realizations of types A and Q

Over a local field of characteristic zero with residue cardinality two
and absolute ramification index two, realize either presentation with
the required upper ramification bounds. The four generators lift to
absolute Galois elements with prescribed reciprocity classes.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalFieldTheory

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] {π : K} {D : Dyadic K π}

theorem Letters.embed_with_depth {Q : Bool} {E : Type} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (P : Presentation Q Gal(E/K))
    (b : LocalBounds K E Q) (s : Letters D P.a P.b P.c P.f) :
    ∃ (Y : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K Y)
      (_ : IsGalois K Y) (B : Presentation Q Gal(Y/K)),
      LocalBounds K Y Q ∧
        (Deep K E Q P.a P.f → Deep K Y Q B.a B.f) ∧ Letters D B.a B.b B.c B.f := by
  let i : E →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let Y := i.fieldRange
  let e : E ≃ₐ[K] Y := i.equivFieldRange
  let : FiniteDimensional K Y := Module.Finite.equiv e.toLinearEquiv
  let : IsGalois K Y := IsGalois.of_algEquiv e
  let : Algebra Y E := e.symm.toAlgHom.toRingHom.toAlgebra
  let : IsScalarTower K Y E := IsScalarTower.of_algebraMap_eq fun x => (e.symm.commutes x).symm
  have hc : Nat.card Gal(Y/K) = if Q then 8192 else 2048 :=
    (Nat.card_congr (AlgEquiv.autCongr e).symm.toEquiv).trans P.card
  have hp : IsPGroup 2 Gal(Y/K) := by
    apply IsPGroup.of_card (n := if Q then 13 else 11)
    rw [hc]
    cases Q <;> decide
  have h := s.restrict Y
  refine ⟨Y,inferInstance,inferInstance,P.map (res K Y E) hc (h.closure hp),b.congr e,?_,h⟩
  intro d
  have he (g : Gal(E/K)) : res K Y E g = AlgEquiv.autCongr e g := by
    apply AlgEquiv.ext
    intro x
    apply e.symm.injective
    change e.symm (res K Y E g x) = e.symm (e (g (e.symm x)))
    rw [e.symm_apply_apply]
    exact g.restrictNormal_commutes Y x
  change Deep K Y Q (res K Y E P.a) (res K Y E P.f)
  rw [he,he]
  exact d.congr e

theorem Letters.embed {Q : Bool} {E : Type} [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] (P : Presentation Q Gal(E/K))
    (b : LocalBounds K E Q) (s : Letters D P.a P.b P.c P.f) :
    ∃ (Y : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K Y)
      (_ : IsGalois K Y) (B : Presentation Q Gal(Y/K)),
      LocalBounds K Y Q ∧ Letters D B.a B.b B.c B.f := by
  obtain ⟨Y,hf,hg,B,hb,_,hs⟩ := s.embed_with_depth P b
  exact ⟨Y,hf,hg,B,hb,hs⟩

set_option synthInstance.maxHeartbeats 100000 in
theorem Dyadic.exists_deep_realization (D : Dyadic K π) (Q : Bool) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)) (s : Lifts D),
      LocalBounds K E Q ∧ Deep K E Q P.a P.f ∧ AlgEquiv.restrictNormalHom E s.a = P.a ∧
        AlgEquiv.restrictNormalHom E s.b = P.b ∧ AlgEquiv.restrictNormalHom E s.c = P.c ∧
        AlgEquiv.restrictNormalHom E s.f = P.f := by
  obtain ⟨d⟩ := exists_octicData D
  obtain ⟨T,hT,aT,fT,gT,B,hb,hd,hs⟩ := d.realize_with_depth Q
  obtain ⟨E,hf,hg,P,b,dh,s⟩ := hs.embed_with_depth B hb
  obtain ⟨a,ha,ea⟩ := exists_hasArtin_restrict D.ua E P.a s.ha
  obtain ⟨u,hu,eu⟩ := exists_hasArtin_restrict D.ub E P.b s.hb
  obtain ⟨c,hc,ec⟩ := exists_hasArtin_restrict D.uc E P.c s.hc
  obtain ⟨f,ht,ef⟩ := exists_hasArtin_restrict D.uf E P.f s.hf
  exact ⟨E,hf,hg,P,⟨a,u,c,f,ha,hu,hc,ht⟩,b,dh hd,ea,eu,ec,ef⟩

theorem Dyadic.exists_realization (D : Dyadic K π) (Q : Bool) :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (_ : IsGalois K E) (P : Presentation Q Gal(E/K)) (s : Lifts D),
      LocalBounds K E Q ∧ AlgEquiv.restrictNormalHom E s.a = P.a ∧
        AlgEquiv.restrictNormalHom E s.b = P.b ∧ AlgEquiv.restrictNormalHom E s.c = P.c ∧
        AlgEquiv.restrictNormalHom E s.f = P.f := by
  obtain ⟨E,hf,hg,P,s,b,_,ea,eu,ec,ef⟩ := D.exists_deep_realization Q
  exact ⟨E,hf,hg,P,s,b,ea,eu,ec,ef⟩

end UnitDistance.MixedTower.Local

