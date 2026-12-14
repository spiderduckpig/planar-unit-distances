module

public import UnitDistance.MixedTower.Selective.Groups.Normalizes

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic Groups
open Octic.Short (Probe letter letter_one)
open scoped commutatorElement Classical

/-!
# Choosing finite stages above a closed subgroup

Separate any prescribed finite family of cosets before passing to
a stable finite quotient. The closed subgroup can be nonnormal.
-/

open ProCGroups ProCGroups.ProC

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

theorem separate_cosets (B : Subgroup G) (hB : IsClosed (B : Set G))
    (hi : Infinite (G ⧸ B)) (n : ℕ) :
    ∃ (W : OpenNormalSubgroup G) (x : Fin n → G),
      ∀ i j, (x i)⁻¹ * x j ∈ B ⊔ (W : Subgroup G) → i = j := by
  let q : Fin n → G ⧸ B := fun i => Infinite.natEmbedding (G ⧸ B) i.val
  choose x hx using fun i => QuotientGroup.mk_surjective (q i)
  have hinj : Function.Injective q :=
    fun _ _ e => Fin.ext ((Infinite.natEmbedding (G ⧸ B)).injective e)
  let I := {p : Fin n × Fin n // p.1 ≠ p.2}
  let E (p : I) : Set G :=
    {z | (x p.1.1)⁻¹ * x p.1.2 * z⁻¹ ∈ B}
  have closed : IsClosed (⋃ p : I, E p) := by
    apply isClosed_iUnion_of_finite
    intro p
    exact hB.preimage (show Continuous (fun z : G => (x p.1.1)⁻¹ * x p.1.2 * z⁻¹)
      by fun_prop)
  have good : (1:G) ∈ (⋃ p : I, E p)ᶜ := by
    intro h
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp h
    apply p.2
    apply hinj
    rw [← hx,← hx]
    apply QuotientGroup.eq.mpr
    simpa only [E,Set.mem_ofPred_eq,inv_one,mul_one] using hp
  obtain ⟨W,hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    closed.isOpen_compl good
  refine ⟨W,x,fun i j h => ?_⟩
  by_contra ne
  obtain ⟨y,hy,z,hz,he⟩ := Subgroup.mem_sup_of_normal_right.mp h
  apply hW hz
  apply Set.mem_iUnion.mpr
  refine ⟨⟨(i,j),ne⟩,?_⟩
  change (x i)⁻¹ * x j * z⁻¹ ∈ B
  rwa [← he,mul_inv_cancel_right]

variable {A : Dyadics} {L : Lifts} (h : Realizes L) (hn : Native A L)
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

theorem large_layer (q : H →ₜ* Cut A L) (hq : Function.Surjective q)
    (σ : H ≃ₜ* H) (hs : ∀ x, σ (σ x) = x) (hk : ∀ x, q x = 1 → q (σ x) = 1)
    (r : Fin 4 → Cut A L) (hi : Infinite (Cut A L ⧸ N h hn r)) (n : ℕ) :
    ∃ (W : OpenNormalSubgroup H) (hw : q.toMonoidHom.ker ≤ (W : Subgroup H)),
      (∀ x ∈ W, σ x ∈ W) ∧
      (W : Subgroup H) ≤ ((detector h hn).projection.comp q.toMonoidHom).ker ∧
      n ≤ ((N h hn r).map (Groups.Layer.ofCut q hq W hw).toMonoidHom).index := by
  let : TotallyDisconnectedSpace (Cut A L) :=
    totallyDisconnectedSpace_quotient_closedNormal _ (kernel_closed A L)
  obtain ⟨V,x,hx⟩ := separate_cosets _ (N_closed h hn r) hi n
  let B := OpenNormalSubgroup.comap q.toMonoidHom q.continuous_toFun V
  have hb : q.toMonoidHom.ker ≤ (B : Subgroup H) := by
    intro g hg
    change q g ∈ V
    rw [show q g = 1 from hg]
    exact V.one_mem
  obtain ⟨W,_,hw,hwb,hs',hv⟩ := exists_layer h hn q hq σ hs hk 0 B hb
  let p := Groups.Layer.ofCut q hq W hw
  have hp : p.toMonoidHom.ker ≤ (V : Subgroup (Cut A L)) := by
    intro z hz
    obtain ⟨g,rfl⟩ := hq z
    change Groups.Layer.ofCut q hq W hw (q g) = 1 at hz
    rw [Groups.Layer.ofCut_apply] at hz
    exact hwb ((QuotientGroup.eq_one_iff _).mp hz)
  let M := (N h hn r).map p.toMonoidHom
  let y := fun i => (QuotientGroup.mk (p (x i)) : Groups.Layer.GroupAt W ⧸ M)
  have hinj : Function.Injective y := by
    intro i j he
    apply hx i j
    apply (sup_le_sup_left hp (N h hn r))
    rw [← Subgroup.comap_map_eq,Subgroup.mem_comap,map_mul,map_inv]
    exact QuotientGroup.eq.mp he
  exact ⟨W,hw,hs',hv,(Nat.card_fin n).symm.le.trans (Nat.card_le_card_of_injective _ hinj)⟩

end UnitDistance.MixedTower.Selective
