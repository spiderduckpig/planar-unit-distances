module

public import UnitDistance.MixedTower.Selective.Groups.Weight

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
namespace UnitDistance.MixedTower.Selective
open GroupAugmentation Octic
open scoped commutatorElement Classical
open Octic.Short (K R Fil letter)
open JenningsCollection

variable {G : Type} [Group G]

/-! The intermediate group T sits between consecutive ambient dimension
subgroups. Its intersections determine which local involutions to remove. -/

structure Window (N T : Subgroup G) : Prop where
  le : N ≤ T
  norm : T ≤ Subgroup.normalizer N
  near : ∀ n, T ≤ D G n ∨ D G n ≤ T
  normal : T.Normal

variable {N T : Subgroup G}

theorem window (hn : N ≤ D G 4) (hk : D G 5 ≤ Subgroup.normalizer N) :
    Window N (N ⊔ D G 5) := by
  have hlo : D G 5 ≤ N ⊔ D G 5 := le_sup_right
  have hhi : N ⊔ D G 5 ≤ D G 4 := sup_le hn (dimensionSubgroup_antitone K G (by decide))
  refine ⟨le_sup_left,sup_le Subgroup.le_normalizer hk,?_,⟨?_⟩⟩
  · intro n
    rcases le_or_gt n 4 with h|h
    · exact .inl (hhi.trans (dimensionSubgroup_antitone K G h))
    · exact .inr ((dimensionSubgroup_antitone K G h).trans hlo)
  intro x hx u
  have he := hlo (commutator_mem K G (m := 1) (n := 4) (g := u) (by simp) (hhi hx))
  simpa using (N ⊔ D G 5).mul_mem he hx

variable {L : Type} [Group L] {f : L →* G}

structure Strict (f : L →* G) : Prop where
  inj : Function.Injective f
  reflect : ∀ n x, f x ∈ D G n → x ∈ D L n

theorem Strict.push (hf : Strict f) {a : Block L} {S U : Subgroup L} (ha : a.Fits S U) :
    (a.push f).Fits (S.map f) (U.map f) :=
  ha.push f hf.inj hf.reflect

theorem Strict.over [Finite G] (hf : Strict f) (hw : Window N T)
    {a : Block L} {V H : Subgroup L} (ha : a.Fits V H) (he : V.map f = T ⊓ H.map f) :
    (a.push f).Fits T (T ⊔ H.map f) := by
  letI := hw.normal
  have hu := hf.push ha
  rw [he] at hu
  exact hu.over hw.near

theorem Strict.whole [Finite G] (hf : Strict f) (hw : Window N T)
    {a : Block L} {x : L} (ha : a.Fits (Subgroup.zpowers x) ⊤)
    (he : T.comap f = Subgroup.zpowers x) :
    (a.push f).Fits T (T ⊔ f.range) := by
  have h : (Subgroup.zpowers x).map f = T ⊓ (⊤ : Subgroup L).map f := by
    rw [←he,Subgroup.map_comap_eq,MonoidHom.range_eq_map,inf_comm]
  simpa only [MonoidHom.range_eq_map] using hf.over hw ha h

end UnitDistance.MixedTower.Selective
