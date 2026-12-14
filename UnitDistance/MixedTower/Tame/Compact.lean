module

public import UnitDistance.MixedTower.Relations.Simultaneous
public import UnitDistance.MixedTower.Relations.Root

@[expose] public section
set_option maxHeartbeats 1600000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A single generating tame pair in all finite two-group images

A product of two finite tests is again a test. The element used for
inertia is required to lie in a fixed closed set, which will be the
stabilizer of the square root of a unit.
-/

noncomputable section
namespace UnitDistance.MixedTower.Tame

open Relations ProCGroups ProCGroups.ProC

variable (A : Type) [Group A] [TopologicalSpace A]

structure Test where
  G : Type
  [group : Group G]
  [finite : Finite G]
  [top : TopologicalSpace G]
  [disc : DiscreteTopology G]
  ρ : A →ₜ* G
  hp : IsPGroup 2 G

attribute [instance] Test.group Test.finite Test.top Test.disc

variable {A}

def Good {G : Type} [Group G] (ρ : A →* G) (q : ℕ) (t f : A) : Prop :=
  ρ f * ρ t = ρ t ^ q * ρ f ∧
    ∀ a : A, ρ a ∈ Subgroup.closure ({ρ t,ρ f} : Set G)

theorem Good.map {G H : Type} [Group G] [Group H] {ρ : A →* G}
    {q : ℕ} {t f : A} (h : Good ρ q t f) (ψ : G →* H) :
    Good (ψ.comp ρ) q t f := by
  constructor
  · simpa only [map_mul,map_pow,MonoidHom.comp_apply] using congrArg ψ h.1
  · intro a
    have ht : ψ (ρ a) ∈ (Subgroup.closure ({ρ t,ρ f} : Set G)).map ψ :=
      ⟨_,h.2 a,rfl⟩
    simpa only [MonoidHom.comp_apply,MonoidHom.map_closure,Set.image_insert_eq,
      Set.image_singleton] using ht

def Test.prod (T U : Test A) : Test A where
  G := T.G × U.G
  ρ := T.ρ.prod U.ρ
  hp := prod_two T.hp U.hp

instance : Nonempty (Test A) :=
  ⟨{ G := Multiplicative (ZMod 2)
     ρ := 1
     hp := IsPGroup.of_card (n := 1) (by
       change Nat.card (ZMod 2) = _
       rw [Nat.card_zmod,pow_one]) }⟩

def Pair (q : ℕ) (t f : A) : Prop := ∀ T : Test A, Good T.ρ.toMonoidHom q t f

theorem compact [CompactSpace A] (q : ℕ) (S : Set A) (hc : IsClosed S)
    (h : ∀ T : Test A, ∃ t f, t ∈ S ∧ Good T.ρ.toMonoidHom q t f) :
    ∃ t f, t ∈ S ∧ Pair q t f := by
  let C (T : Test A) : Set (A × A) := {x | x.1 ∈ S ∧ Good T.ρ.toMonoidHom q x.1 x.2}
  have hcl (T : Test A) : IsClosed (C T) := by
    let K : Set (T.G × T.G) := {y | y.2 * y.1 = y.1 ^ q * y.2 ∧
      ∀ a : A, T.ρ a ∈ Subgroup.closure ({y.1,y.2} : Set T.G)}
    exact (hc.preimage continuous_fst).inter ((isClosed_discrete K).preimage
      ((T.ρ.continuous.comp continuous_fst).prodMk (T.ρ.continuous.comp continuous_snd)))
  have hd : Directed (· ⊇ ·) C := by
    intro T U
    refine ⟨T.prod U,?_,?_⟩
    · intro p hp
      exact ⟨hp.1,hp.2.map (MonoidHom.fst T.G U.G)⟩
    · intro p hp
      exact ⟨hp.1,hp.2.map (MonoidHom.snd T.G U.G)⟩
  have hn (T : Test A) : (C T).Nonempty := by
    obtain ⟨t,f,ht,hf⟩ := h T
    exact ⟨(t,f),ht,hf⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hd hn (fun T => (hcl T).isCompact) hcl
  exact ⟨x.1,x.2,(Set.mem_iInter.mp hx Classical.ofNonempty).1,
    fun T => (Set.mem_iInter.mp hx T).2⟩

variable {q : ℕ} {t f : A}

theorem Pair.generates (h : Pair q t f) : Generates ![t,f] := by
  intro G _ _ _ _ ρ hp hρ
  have hv := h (⟨G,ρ,hp⟩ : Test A)
  have he : Set.range (fun k => ρ (![t,f] k)) = {ρ t,ρ f} := by
    ext g
    simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  rw [he]
  apply top_unique
  intro y _
  obtain ⟨a,rfl⟩ := hρ y
  exact hv.2 a

theorem Pair.relation (h : Pair q t f) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (hg : HasPGroupOpenNormalBasis 2 G)
    (ρ : A →ₜ* G) : ρ f * ρ t = ρ t ^ q * ρ f := by
  apply HasOpenNormalBasisInClass.eq_of_forall_openNormalSubgroupInClassProj_eq hg
  intro U
  let m := OpenNormalSubgroupInClass.quotientProj U
  let : Finite (G ⧸ (U.1 : Subgroup G)) := U.2.1
  have h1 := (h ⟨_,m.comp ρ,U.2.2⟩).1
  change m (ρ f * ρ t) = m (ρ t ^ q * ρ f)
  rw [map_mul,map_mul,map_pow]
  exact h1

end UnitDistance.MixedTower.Tame
