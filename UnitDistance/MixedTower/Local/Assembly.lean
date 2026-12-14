module

public import UnitDistance.MixedTower.Local.Fixed
public import UnitDistance.MixedTower.Local.JointDeep

@[expose] public section

/-!
# Gluing the two local layers

Reciprocity identifies the quartic quotient in the two layers. Only the
inclusion of kernels is needed, so we avoid choosing an embedding of
the quartic field in the Lubin–Tate level.
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open RamificationTheory.LocalField

theorem Graded.exists_small {A : Type} [CommGroup A] {U : ℕ → Subgroup A}
    {φ : A →* A} {a b c : A} (g : Graded A U φ a b c) (Q : Bool) :
    ∃ (M : Type) (_ : CommGroup M) (q : A →* M) (ψ : M →* M),
      Small U φ a b c (width Q) q ψ :=
  ⟨_,inferInstance,_,_,g.small (width_le Q)⟩

variable {K L T : Type} [Field K] [Field L] [Field T] [Algebra K L] [Algebra L T]
    [ValuativeRel L] [UniformSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional L T] [IsAbelianGalois L T]
    [Algebra K T] [IsScalarTower K L T] [IsAbelianGalois K L] {p : Lˣ}

theorem Small.eighth [FiniteDimensional K T] (l : Level K L T p)
    (f : Gal(T/K)) (h8 : (res K L T f)^8 = 1)
    {M : Type} [CommGroup M] {U : ℕ → Subgroup Gal(T/L)}
    {a b c : Gal(T/L)} {s : ℕ} {q : Gal(T/L) →* M} {ψ : M →* M}
    (S : Small U (action K L T f).toMonoidHom a b c s q ψ)
    (y : Gal(T/L)) (hy : inc K L T y = f^8) : q y = 1 := by
  obtain ⟨w,hw,hw8⟩ := l.split _ h8
  obtain ⟨x,hx⟩ := inc_lift K L T (g := f*w⁻¹) (by rw [map_mul,map_inv,hw,mul_inv_cancel])
  have he : f = inc K L T x * w := by rw [hx,inv_mul_cancel_right]
  refine S.lift_power (inc K L T) (inc_inj K L T) w hw8 ?_ x y (hy.trans (congrArg (·^8) he))
  intro z
  change w * inc K L T z = inc K L T (action K L T f z) * w
  rw [← action_eq_of_res K L T w f hw,action_spec,inv_mul_cancel_right]

variable {R N : Type} [Field R] [Field N] [Algebra L R] [Algebra L N]
    [FiniteDimensional L R] [FiniteDimensional L N] [IsGalois L R] [IsGalois L N]
    [Algebra T N] [Algebra R N] [IsScalarTower L T N] [IsScalarTower L R N]

omit [Algebra K T] [IsScalarTower K L T] [IsAbelianGalois K L] in
theorem QLayer.factors (l : Level K L T p) (h : QLayer K L R p)
    (hp : (ValuativeRel.valuation L).IsUniformizer (p : L))
    (x : Gal(N/L)) (hx : res L T N x = 1) :
    res L h.X R (res L R N x) = 1 := by
  obtain ⟨y,hy⟩ := localArtinMonoidHom_surjective L N (Abelianization.of x)
  have hs : IsSymbol L N x y := hy.symm
  rw [((hs.restrict R).restrict h.X).abelian]
  exact l.kernel hp _ h.uniformizer h.principal ((hs.restrict T).abelian.symm.trans hx)

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    [Algebra K N] [Algebra K R] [IsScalarTower K L N] [IsScalarTower K L R]
    [IsScalarTower K T N] [IsScalarTower K R N]
    [FiniteDimensional K L] [FiniteDimensional K T]
    [FiniteDimensional K R] [FiniteDimensional K N]
    [IsGalois K T] [IsGalois K R] [IsGalois K N]
    {π : K} {D : Dyadic K π} (d : OcticData L D)

include d

set_option maxHeartbeats 1200000 in
theorem OcticData.assemble_with_depth (l : Level K L T (Units.map (algebraMap K L) D.uf))
    (h : QLayer K L R (Units.map (algebraMap K L) D.uf)) (Q : Bool) :
    ∃ (E : IntermediateField K N) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (P : Presentation Q Gal(E/K)), LocalBounds K E Q ∧
        ((∀ σ : Gal(R/L), σ^2 ∈ localUpperRamificationGroup L R (3/2)) → Deep K E Q P.a P.f) ∧ Letters D P.a P.b P.c P.f := by
  obtain ⟨a,ha⟩ := exists_symbol L N (integerUnitsToFieldUnits L d.a)
  obtain ⟨b,hb⟩ := exists_symbol L N (integerUnitsToFieldUnits L d.b)
  obtain ⟨c,hc⟩ := exists_symbol L N (integerUnitsToFieldUnits L d.c)
  obtain ⟨f,hf⟩ := exists_symbol K N D.uf
  have letters : Letters D (inc K L N a) (inc K L N b) (inc K L N c) f :=
    ⟨d.na ▸ ha.norm K,d.nb ▸ hb.norm K,d.nc ▸ hc.norm K,hf⟩
  let t := res K T N f
  let v := res K R N f
  let p := res L T N
  let u := res L R N
  have haT : p a = unitArtin L T d.a := (ha.restrict T).abelian
  have hbT : p b = unitArtin L T d.b := (hb.restrict T).abelian
  have hcT : p c = unitArtin L T d.c := (hc.restrict T).abelian
  have hg := d.graded l t (hf.restrict T)
  rw [← haT,← hbT,← hcT] at hg
  obtain ⟨g⟩ := hg
  obtain ⟨M,inst,q,ψ,S⟩ := g.exists_small Q
  have h8 (x : Gal(L/K)) : x^8 = 1 := by rw [← d.group_card]; exact pow_card_eq_one'
  have h8r := h.eighth v (h8 _)
  have hm : Nonempty (Mix Q (inc K L N) a b c f (localUpperRamificationGroup L N)
      p q u (res L h.X R)) := by
    refine ⟨⟨(action K L N f).toMonoidHom,(action K L T t).toMonoidHom,ψ,
      action K L R v,h.z,fun i => (principalUnits L i).map (unitArtin L T),
      action_spec K L N f,res_action K L N T f,res_action K L N R f,h.labels,
      h.labels.square_action _ (conjOn_eight _ _ _ _ h8r),S,
      AlgEquiv.restrictNormalHom_surjective N,h.factors l d.uniformizer,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · unfold u
      rw [((hb.restrict R).restrict h.X).abelian]
      exact h.principal _ (principalUnits_antitone L (by decide : 2 ≤ 3) d.b3)
    · unfold u
      rw [((hc.restrict R).restrict h.X).abelian]
      exact h.principal _ (principalUnits_antitone L (by decide : 2 ≤ 4) d.c4)
    · obtain ⟨x,hx⟩ := inc_lift K L N (g := f^8) (by rw [map_pow,h8])
      refine ⟨x,hx,S.eighth l t (h8 _) _ ?_,inc_inj K L R ?_⟩
      · unfold p t
        rw [← res_inc K L N T,hx,map_pow]
      · unfold u
        rw [← res_inc K L N R,hx,map_pow,map_one]
        exact h8r
    · unfold p
      rw [upper_restrict,← l.grades 0 (by decide)]
      exact localUpperRamificationGroup_antitone L T (Nat.cast_nonneg _)
    · rw [← l.ker]
      apply bot_unique
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro n hn r hr
      unfold p
      rw [upper_restrict]
      exact l.upper n hn r hr
    · unfold u
      rw [upper_restrict,h.inertia]
    · intro r hr
      unfold u
      rw [upper_restrict]
      exact h.after_one r hr
    · intro r hr
      unfold u
      rw [upper_restrict]
      exact h.after_half r hr
  obtain ⟨m⟩ := hm
  obtain ⟨E,he,hg,P,hb,hd,hs⟩ := m.fixed_with_depth (d.octic f hf) d.unram letters
  refine ⟨E,he,hg,P,hb,fun hq => hd ?_,hs⟩
  exact l.joint_square h (gradeTwo_of_valuation d.uniformizer d.two) Q q S.whole hq


theorem OcticData.assemble (l : Level K L T (Units.map (algebraMap K L) D.uf))
    (h : QLayer K L R (Units.map (algebraMap K L) D.uf)) (Q : Bool) :
    ∃ (E : IntermediateField K N) (_ : FiniteDimensional K E) (_ : IsGalois K E)
      (P : Presentation Q Gal(E/K)), LocalBounds K E Q ∧ Letters D P.a P.b P.c P.f := by
  obtain ⟨E,he,hg,P,hb,_,hs⟩ := d.assemble_with_depth (N := N) l h Q
  exact ⟨E,he,hg,P,hb,hs⟩

end UnitDistance.MixedTower.Local

