module

public import UnitDistance.MixedTower.Interface.Rows
public import UnitDistance.MixedTower.Local.Realization

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-!
# Paired type Q rows with marked upper depth
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open Interface Groups Relations Base.Labels LocalFieldTheory
open scoped ValuativeRel

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {i j : Fin 4}

/-- Depth is attached to the quotient via its kernel, so this applies
directly to every stage realizing that quotient. -/
def DeepRow (r : DyRow D i) : Prop :=
  ∀ (E : IntermediateField (Base.completion (D.dyPlace i))
      (AlgebraicClosure (Base.completion (D.dyPlace i))))
    [FiniteDimensional (Base.completion (D.dyPlace i)) E]
    [IsGalois (Base.completion (D.dyPlace i)) E],
    E.fixingSubgroup = r.δ.toMonoidHom.ker →
      Local.Deep (Base.completion (D.dyPlace i)) E (quaternion i)
        (AlgEquiv.restrictNormalHom E r.s.a) (AlgEquiv.restrictNormalHom E r.s.f)

theorem first_row (D : Base.Data B) (i : Fin 4) : ∃ r : DyRow D i, DeepRow r := by
  obtain ⟨E,hE,hG,P,s,b,d,ha,hb,hc,hf⟩ := (D.dyadic i).exists_deep_realization (quaternion i)
  let ψ : Gal(E/Base.completion (D.dyPlace i)) →ₜ* Disc Gal(E/Base.completion (D.dyPlace i)) :=
    ⟨MonoidHom.id _,continuous_of_discreteTopology⟩
  let δ := ψ.comp (⟨AlgEquiv.restrictNormalHom E, InfiniteGalois.restrictNormalHom_continuous E⟩ :
    Abs (D.dyPlace i) →ₜ* Gal(E/Base.completion (D.dyPlace i)))
  have hk : E.fixingSubgroup = δ.toMonoidHom.ker := E.restrictNormalHom_ker.symm
  have h (j : Fin 4) : δ (dyLetter s j) = ![P.a,P.b,P.c,P.f] j := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hf
  refine ⟨⟨_,P,s,δ,h,⟨E,hE,hG,hk,b⟩⟩,?_⟩
  intro F _ _ he
  have e : F = E := by
    change F.fixingSubgroup = δ.toMonoidHom.ker at he
    rw [← InfiniteGalois.fixedField_fixingSubgroup F,he,← hk,
      InfiniteGalois.fixedField_fixingSubgroup]
  subst F
  rw [← ha,← hf] at d
  exact d

theorem transport_row {r : DyRow D i} {s : DyRow D j} (hr : DeepRow r)
    (T : Base.Transport D (D.dyPlace i) (D.dyPlace j))
    (ht : ∀ x, s.δ (T.aut x) = 1 ↔ r.δ x = 1)
    (ha : T.aut r.s.a = s.s.a) (hg : T.aut r.s.f = s.s.f)
    (hq : quaternion i = quaternion j) : DeepRow s := by
  intro F hF hG' hf
  obtain ⟨E,hE,hG,hk,_⟩ := r.bound
  have hd := hr E hk
  rw [hq] at hd
  have hm (x) : T.extend x ∈ F ↔ x ∈ E := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E,hk,
      ← InfiniteGalois.fixedField_fixingSubgroup F,hf,
      IntermediateField.mem_fixedField_iff,IntermediateField.mem_fixedField_iff]
    constructor
    · intro h g hg
      apply T.extend.injective
      rw [← T.aut_apply]
      exact h (T.aut g) (show s.δ (T.aut g) = 1 from (ht g).mpr hg)
    · intro h g hg
      obtain ⟨g,rfl⟩ := T.aut.surjective g
      rw [T.aut_apply,h g (show r.δ g = 1 from (ht g).mp hg)]
  let f : E →+* F :=
    { toFun := fun x => ⟨T.extend x,(hm x).mpr x.property⟩
      map_zero' := Subtype.ext (map_zero _)
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul T.extend x.val y.val)
      map_add' := fun x y => Subtype.ext (map_add T.extend x.val y.val) }
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := T.extend.surjective y
    exact ⟨⟨x,(hm x).mp (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩

  let e := RingEquiv.ofBijective f ⟨f.injective,hs⟩
  have aux (x : Abs (D.dyPlace i)) (y : Abs (D.dyPlace j)) (h : T.aut x = y) (z : E) :
      e (AlgEquiv.restrictNormalHom E x z) = AlgEquiv.restrictNormalHom F y (e z) := by
    subst y
    apply Subtype.ext
    change T.extend (algebraMap E _ (x.restrictNormal E z)) =
      algebraMap F _ ((T.aut x).restrictNormal F (e z))
    rw [x.restrictNormal_commutes,(T.aut x).restrictNormal_commutes]
    exact (T.aut_apply x (z : AlgebraicClosure _)).symm
  exact hd.transport T.localMap e
    (fun x => Subtype.ext (T.extend_base x))
    (Local.valuation_le_one_iff_of_continuous T.localMap T.continuous T.continuous_symm)
    (aux _ _ ha) (aux _ _ hg)

theorem deep_twin (r : DyRow D i) (hr : DeepRow r) :
    ∃ s : DyRow D (i+2), Twin r s ∧ DeepRow s := by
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
  let r' : DyRow D (i+2) := ⟨r.G,p,s,δ,h,b⟩
  refine ⟨r',⟨MulEquiv.refl _,T.adjust,fun k => ⟨congrFun hp k,?_⟩⟩,?_⟩
  · rename_i k
    change D.σ (restrict _ (r.x k)) = T.adjust * restrict _ (dyLetter s k) * T.adjust⁻¹
    rw [T.restrict,hs]
  · exact transport_row hr T (fun x => iff_of_eq (congrArg (· = 1) (hδ x)))
      (hs 0) (hs 3) hq

theorem exists_rows (D : Base.Data B) :
    ∃ R : Rows D, Twin (R.r 0) (R.r 2) ∧ DeepRow (R.r 0) ∧ DeepRow (R.r 2) := by
  obtain ⟨r,hr⟩ := first_row D 0
  obtain ⟨s,_⟩ := first_row D 1
  obtain ⟨r',ht,hr'⟩ := deep_twin r hr
  obtain ⟨s',hs⟩ := exists_twin s
  let R : ∀ i, DyRow D i := Fin.cons r (Fin.cons s (Fin.cons r' (Fin.cons s' (fun k => Fin.elim0 k))))
  have h (i : Fin 4) : ∃ j, Twin (R i) (R j) := by
    fin_cases i
    · exact ⟨2,ht⟩
    · exact ⟨3,hs⟩
    · exact ⟨0,ht.symm⟩
    · exact ⟨1,hs.symm⟩
  exact ⟨⟨R,h,atSeven D⟩,ht,hr,hr'⟩

end UnitDistance.MixedTower.Selective.Depth

