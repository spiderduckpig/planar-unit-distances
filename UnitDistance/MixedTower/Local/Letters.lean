module

public import UnitDistance.MixedTower.Local.FiniteSymbol
public import UnitDistance.MixedTower.Local.Generation
public import UnitDistance.MixedTower.Local.Octic
public import UnitDistance.MixedTower.Local.Presentation

@[expose] public section

/-!
# The four prescribed Artin images generate every finite two-group quotient
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory ClassFieldTower.ProP

variable {K E : Type} [Field K] [Field E] [Algebra K E]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [FiniteDimensional K E] [IsGalois K E]
    {π : K} (D : Dyadic K π)

/-- The finite restrictions of the four chosen letters. -/
structure Letters (D : Dyadic K π) (a b c f : Gal(E/K)) : Prop where
  ha : IsSymbol K E a D.ua
  hb : IsSymbol K E b D.ub
  hc : IsSymbol K E c D.uc
  hf : IsSymbol K E f D.uf

variable {D} {a b c f : Gal(E/K)} (s : Letters D a b c f)
include s

theorem Letters.generates : GeneratesTwo a b c f := by
  intro G _ _ p hp h2 H ha hb hc hf
  by_contra hn
  obtain ⟨M,hM,hsub⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  let : M.Normal := isCoatom_normal_of_isPGroup h2 hM
  have hcard : Nat.card (G ⧸ M) = 2 := card_quotient_eq_prime_of_isCoatom_isPGroup h2 hM
  let : IsCyclic (G ⧸ M) := isCyclic_of_prime_card hcard
  let χ := (QuotientGroup.mk' M).comp p
  let ρ := (Abelianization.lift χ).comp (localArtinMonoidHom K E)
  have hχ (g : Gal(E/K)) (u : Kˣ) (hg : IsSymbol K E g u) (hh : p g ∈ H) :
      ρ u = 1 := by
    rw [show ρ u = Abelianization.lift χ (localArtinMonoidHom K E u) from rfl,
      ← hg,Abelianization.lift_apply_of]
    exact (QuotientGroup.eq_one_iff _).mpr (hsub hh)
  have hsq (g : G ⧸ M) : g^2 = 1 := by rw [← hcard,pow_card_eq_one']
  have hr := D.kill_all ρ hsq (hχ _ _ s.ha ha) (hχ _ _ s.hb hb)
    (hχ _ _ s.hc hc) (hχ _ _ s.hf hf)
  apply hM.1
  apply top_unique
  intro g _
  obtain ⟨σ,rfl⟩ := hp g
  obtain ⟨u,hu⟩ := localArtinMonoidHom_surjective K E (Abelianization.of σ)
  have hh := hr u
  rw [show ρ u = Abelianization.lift χ (localArtinMonoidHom K E u) from rfl,
    hu,Abelianization.lift_apply_of] at hh
  exact (QuotientGroup.eq_one_iff _).mp hh

theorem Letters.restrict (T : Type) [Field T] [Algebra K T] [Algebra T E]
    [IsScalarTower K T E] [FiniteDimensional K T] [IsGalois K T] :
    Letters D (res K T E a) (res K T E b) (res K T E c) (res K T E f) :=
  ⟨s.ha.restrict _,s.hb.restrict _,s.hc.restrict _,s.hf.restrict _⟩

theorem Letters.closure (hp : IsPGroup 2 Gal(E/K)) :
    Subgroup.closure (Set.range ![a,b,c,f]) = ⊤ := by
  apply s.generates (MonoidHom.id Gal(E/K)) Function.surjective_id hp
  · exact Subgroup.subset_closure ⟨0,rfl⟩
  · exact Subgroup.subset_closure ⟨1,rfl⟩
  · exact Subgroup.subset_closure ⟨2,rfl⟩
  · exact Subgroup.subset_closure ⟨3,rfl⟩

end UnitDistance.MixedTower.Local

