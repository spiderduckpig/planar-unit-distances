module

public import UnitDistance.MixedTower.Groups.Infinite

public import UnitDistance.Upstream.Yamaguchi.ProCGroups.ProC.Quotients.ClosedNormal
public import Mathlib.Topology.Algebra.ClopenNhdofOne

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Groups
open GroupAugmentation Octic Octic.Short
open scoped commutatorElement

open ProCGroups ProCGroups.ProC
variable {A : Dyadics} {L : Lifts}
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

def Model.continuousProjection {P : Type} [Group P] [Finite P] (T : Model A L P) :
    Cut A L →ₜ* ProfiniteGrp.ofFiniteGrp (FiniteGrp.of P) :=
  ⟨T.projection, by
    apply (QuotientGroup.isQuotientMap_mk (kernel A L)).continuous_iff.mpr
    exact T.lift.continuous_toFun⟩

private theorem separating_open {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [Infinite G] (n : ℕ) :
    ∃ (V : OpenNormalSubgroup G) (x : Fin n → G),
      ∀ i j, (x i)⁻¹ * x j ∈ V → i = j := by
  let x : Fin n → G := fun i => Infinite.natEmbedding G i.val
  let bad := Set.range (fun p : Fin n × Fin n => (x p.1)⁻¹ * x p.2) \ {1}
  have hf : bad.Finite := (Set.finite_range _).subset Set.diff_subset
  obtain ⟨V,hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    hf.isClosed.isOpen_compl (by simp [bad])
  refine ⟨V,x,fun i j he => ?_⟩
  have hx : x i = x j := inv_mul_eq_one.mp (by
    by_contra hn
    exact hV he ⟨⟨(i,j),rfl⟩,hn⟩)
  exact Fin.ext ((Infinite.natEmbedding G).injective hx)

variable (h : Realizes L) (hn : Native A L)
variable (q : H →ₜ* Cut A L) (hq : Function.Surjective q)
  (σ : H ≃ₜ* H) (hs : ∀ x, σ (σ x) = x) (hk : ∀ x, q x = 1 → q (σ x) = 1)

include hq hs hk in
/-- Stable finite layers can retain any additional finite quotient of the cut. -/
theorem exists_layer (n : ℕ) (B : OpenNormalSubgroup H)
    (hB : q.toMonoidHom.ker ≤ (B : Subgroup H)) :
    ∃ U : OpenNormalSubgroup H, n ≤ (U : Subgroup H).index ∧
      q.toMonoidHom.ker ≤ (U : Subgroup H) ∧ U ≤ B ∧
      (∀ x ∈ U, σ x ∈ U) ∧
      (U : Subgroup H) ≤ ((detector h hn).projection.comp q.toMonoidHom).ker := by
  let : Infinite (Cut A L) := infinite h hn
  let : TotallyDisconnectedSpace (Cut A L) :=
    totallyDisconnectedSpace_quotient_closedNormal _ (kernel_closed A L)
  obtain ⟨V,x,hx⟩ := separating_open (G := Cut A L) n
  let W := OpenNormalSubgroup.comap q.toMonoidHom q.continuous_toFun V
  let D := OpenNormalSubgroup.ker ((detector h hn).continuousProjection.comp q)
  let R := B ⊓ W ⊓ D
  let U := R ⊓ OpenNormalSubgroup.comap σ.toMulEquiv.toMonoidHom σ.continuous_toFun R
  have hR : ∀ a : H, q a = 1 → a ∈ R := by
    intro a ha
    exact ⟨⟨hB ha,show q a ∈ V from ha ▸ V.one_mem⟩,
      show (detector h hn).projection (q a) = 1 by rw [ha,map_one]⟩
  refine ⟨U,?_,fun {a} ha => ⟨hR a ha,hR _ (hk a ha)⟩,fun _ ha => ha.1.1.1,
    ?_,fun {_} ha => ha.1.2⟩
  · choose y hy using fun i => hq (x i)
    have inj : Function.Injective (fun i => QuotientGroup.mk' (U : Subgroup H) (y i)) := by
      intro i j he
      have hm : (y i)⁻¹ * y j ∈ U := QuotientGroup.eq.mp he
      apply hx i j
      have hv : q ((y i)⁻¹ * y j) ∈ V := hm.1.1.2
      rwa [map_mul,map_inv,hy,hy] at hv
    exact (Nat.card_fin n).symm.le.trans (Nat.card_le_card_of_injective _ inj)
  · intro a ha
    exact ⟨ha.2,show σ (σ a) ∈ R by rw [hs]; exact ha.1⟩


namespace Layer

variable (U : OpenNormalSubgroup H)
  (hu : q.toMonoidHom.ker ≤ (U : Subgroup H))
  (hv : (U : Subgroup H) ≤ ((detector h hn).projection.comp q.toMonoidHom).ker)

abbrev GroupAt := H ⧸ (U : Subgroup H)

def read : GroupAt U →* Test.Q A L :=
  QuotientGroup.lift _ ((detector h hn).projection.comp q.toMonoidHom) hv

theorem read_mk (a : H) :
    read h hn q U hv (QuotientGroup.mk' (U : Subgroup H) a) =
      (detector h hn).projection (q a) := rfl

def ofCutHom : Cut A L →* GroupAt U :=
  q.toMonoidHom.liftOfSurjective hq
    ⟨QuotientGroup.mk' (U : Subgroup H),by rw [QuotientGroup.ker_mk']; exact hu⟩

theorem ofCutHom_apply (a : H) :
    ofCutHom q hq U hu (q a) = QuotientGroup.mk' (U : Subgroup H) a :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

def ofCut : Cut A L →ₜ* GroupAt U :=
  ⟨ofCutHom q hq U hu, by
    apply (q.continuous_toFun.isClosedMap.isQuotientMap q.continuous_toFun hq).continuous_iff.mpr
    change Continuous (fun a => ofCutHom q hq U hu (q a))
    simp_rw [ofCutHom_apply]
    exact QuotientGroup.continuous_mk⟩

theorem ofCut_apply (a : H) :
    ofCut q hq U hu (q a) = QuotientGroup.mk' (U : Subgroup H) a :=
  ofCutHom_apply q hq U hu a

theorem ofCut_surj : Function.Surjective (ofCut q hq U hu) := by
  intro x
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (U : Subgroup H) x
  exact ⟨q a,ofCut_apply q hq U hu a⟩

include hq hu in
theorem hp : IsPGroup 2 (GroupAt U) :=
  isPGroup_of_freeProTwo_surjective sourceGen (FiniteFreeProTwo.isFree 11)
    ((ofCut q hq U hu).comp (project A L)) ((ofCut_surj q hq U hu).comp (project_surjective _ _))

theorem read_ofCut (x : Cut A L) :
    read h hn q U hv (ofCut q hq U hu x) = (detector h hn).projection x := by
  obtain ⟨a,rfl⟩ := hq x
  rw [ofCut_apply,read_mk]

def maps (j : Index) : LocalGroup A j →* GroupAt U :=
  (ofCut q hq U hu).toMonoidHom.comp (localMap A L j)

theorem read_local (j : Index) (g : LocalGroup A j) :
    read h hn q U hv (maps q hq U hu j g) = Test.map A L j g := by
  change read h hn q U hv (ofCut q hq U hu (localMap A L j g)) = _
  rw [read_ofCut]
  exact DFunLike.congr_fun ((detector h hn).projection_local j) g

theorem read_label (j : Index) (k : Fin (arity j)) :
    (Test.coord hn (read h hn q U hv (maps q hq U hu j (localGen A j k)))).toAdd =
      bits (label j k) := by
  rw [read_local,Test.map_gen]
  exact X_first h j k

include hv in
theorem detected : Detected A (maps q hq U hu) := by
  intro j
  obtain ⟨d⟩ := Groups.detected h hn j
  refine ⟨⟨d.g,d.card,d.positive,d.mem,?_⟩⟩
  intro n hn' x hx
  apply d.detect n hn' x
  rw [← read_local h hn q hq U hu hv j x]
  exact map_dimensionSubgroup_le (ZMod 2) _ (read h hn q U hv) n ⟨_,hx,rfl⟩

include hv in
theorem local_injective (j : Index) : Function.Injective (maps q hq U hu j) :=
  injective_of_detected (detected h hn q hq U hu hv) j

end Layer

end UnitDistance.MixedTower.Groups
