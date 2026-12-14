module

public import UnitDistance.MixedTower.Interface.Dyadic

@[expose] public section
set_option maxHeartbeats 1900000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Pairing the dyadic primes under complex conjugation

The pairs use the same abstract presentation. The absolute Artin
generators are transported along the chosen isomorphism, with a
single inner conjugation correcting the global embeddings.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Groups Relations Base.Labels

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {i j : Fin 4}

abbrev DyRow.genAt (r : DyRow D i) : Fin 4 → r.G := ![r.p.a,r.p.b,r.p.c,r.p.f]

abbrev DyRow.image (r : DyRow D i) (k : Fin 4) := restrict _ (r.x k)

def Twin (r : DyRow D i) (s : DyRow D j) : Prop :=
  ∃ (e : r.G ≃* s.G) (a : Base.Γ B), ∀ k : Fin 4,
    e (r.genAt k) = s.genAt k ∧ D.σ (r.image k) = a * s.image k * a⁻¹

theorem Twin.symm {r : DyRow D i} {s : DyRow D j} (h : Twin r s) : Twin s r := by
  obtain ⟨e,a,h⟩ := h
  refine ⟨e.symm,(D.σ a)⁻¹,fun k => ⟨e.symm_apply_eq.mpr (h k).1.symm,?_⟩⟩
  have hh := congrArg D.σ (h k).2
  rw [D.σ_sq,map_mul,map_mul,map_inv] at hh
  rw [hh]
  group

theorem conjugate_lifts (r : DyRow D i) (T : Base.Transport D (D.dyPlace i) (D.dyPlace j))
    (hpi : D.j (D.dyPi i) = D.dyPi j) :
    ∃ s : Local.Lifts (D.dyadic j), ∀ k, T.aut (r.x k) = dyLetter s k := by
  have he := (T.localMap_base (D.dyPi i)).trans
    (congrArg (algebraMap B (Base.completion (D.dyPlace j))) hpi)
  have ha : Units.map T.localMap.toMonoidHom (D.dyadic i).ua = (D.dyadic j).ua := by
    apply Units.ext
    change T.localMap (1 + algebraMap B _ (D.dyPi i)) = 1 + algebraMap B _ (D.dyPi j)
    rw [map_add,map_one,he]
  have hb : Units.map T.localMap.toMonoidHom (D.dyadic i).ub = (D.dyadic j).ub := by
    apply Units.ext
    change T.localMap (1 + algebraMap B _ (D.dyPi i)^3) = 1 + algebraMap B _ (D.dyPi j)^3
    rw [map_add,map_one,map_pow,he]
  have hc : Units.map T.localMap.toMonoidHom (D.dyadic i).uc = (D.dyadic j).uc := by
    apply Units.ext
    exact map_ofNat T.localMap 5
  have hf : Units.map T.localMap.toMonoidHom (D.dyadic i).uf = (D.dyadic j).uf :=
    Units.ext he
  refine ⟨⟨T.aut r.s.a,T.aut r.s.b,T.aut r.s.c,T.aut r.s.f,
    ha ▸ T.artin r.s.ha,hb ▸ T.artin r.s.hb,hc ▸ T.artin r.s.hc,hf ▸ T.artin r.s.hf⟩,?_⟩
  intro k
  fin_cases k <;> rfl

theorem copy_presentation {Q R : Bool} {G : Type} [Group G] (p : Local.Presentation Q G)
    (h : Q = R) : ∃ q : Local.Presentation R G, ![p.a,p.b,p.c,p.f] = ![q.a,q.b,q.c,q.f] := by
  subst R
  exact ⟨p,rfl⟩

theorem exists_twin (r : DyRow D i) : ∃ s : DyRow D (i+2), Twin r s := by
  let T := D.transport _ _ (D.j_dyPlace i)
  obtain ⟨s,hs⟩ := conjugate_lifts r T (D.j_dyPi i)
  have hq : quaternion i = quaternion (i+2) := by fin_cases i <;> rfl
  obtain ⟨p,hp⟩ := copy_presentation r.p hq
  let δ := r.δ.comp (⟨T.aut.symm.toMonoidHom,T.aut.symm.continuous⟩ :
    Abs (D.dyPlace (i+2)) →ₜ* Abs (D.dyPlace i))
  have hδ (g) : δ (T.aut g) = r.δ g := congrArg r.δ (T.aut.symm_apply_apply g)
  have b := transport_bounds T r.bound δ hδ
  rw [hq] at b
  have h (k) : δ (dyLetter s k) = ![p.a,p.b,p.c,p.f] k := by
    rw [← hs,hδ,← hp]
    exact r.letters k
  refine ⟨⟨r.G,p,s,δ,h,b⟩,MulEquiv.refl _,T.adjust,fun k => ⟨congrFun hp k,?_⟩⟩
  change D.σ (restrict _ (r.x k)) = T.adjust * restrict _ (dyLetter s k) * T.adjust⁻¹
  rw [T.restrict,hs]

end UnitDistance.MixedTower.Interface
