module

public import UnitDistance.MixedTower.Selective.Groups.Packet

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

variable {I L : Type} [Fintype I] [Group L] [Finite G] [Finite L]
variable {N T U : Subgroup G} {a : Block G} {f : L →* G}

theorem move_comap (f : L →* G) (r : G) (T : Subgroup G) [T.Normal] :
    T.comap (move f r) = T.comap f := by
  ext x
  exact (Subgroup.mem_normalizer_iff.mp
    (show r ∈ Subgroup.normalizer T by rw [Subgroup.normalizer_eq_top];trivial) (f x)).symm

theorem Strict.move_strict (hf : Strict f) (r : G) : Strict (move f r) where
  inj := (MulAut.conj r).injective.comp hf.inj
  reflect n x hx := by
    apply hf.reflect
    change x ∈ (D G n).comap f
    rw [←move_comap f r]
    exact hx

theorem move_cost (hG : IsPGroup 2 G) (hL : IsPGroup 2 L)
    (hw : Window N T) (ha : a.Fits ⊥ N)
    (hu : U ≤ Subgroup.normalizer N) (hu' : D G 2 ≤ U) (htu : T ≤ U)
    (hcard : 2^10 * Nat.card U = Nat.card G)
    (hf : Strict f) {x : L} (he : T.comap f = Subgroup.zpowers x)
    (r : G) (hn : move f r x ∈ N)
    (h2 : x^2 = 1) (h4 : x ∈ D L 4) (h5 : D L 5 = ⊥)
    (g : I → L) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (v : I → R L) (hv : foxMap K L g v = letter x) (hv' : v ∈ row L I 3)
    {n : ℕ} {t : ℝ} (hg : Good (Fil G) n t) (hl : Good (Fil L) n t)
    (hm : mass (Fil L) ⊤ n t < (1+t)^5) :
    ∃ Z : Submodule K (I → R G),
      t * mass (row G I) Z n t ≤
        t^4*(1+t^4)/((1+t)^6*mass (Fil L) ⊤ n t) * mass (Fil G) a.M n t ∧
      ∀ m ∈ a.part U, act f (m * delta K r) v ∈ productRows f a.M (cycles g) ⊔ Z := by
  let hT := hw.normal
  have hx : ∀ y : L, y*x = x*y := by
    intro y
    have hxy := commutator_mem K L (g := y) (m := 1) (by simp) h4
    change y*x*y⁻¹*x⁻¹ ∈ D L 5 at hxy
    rw [h5,Subgroup.mem_bot] at hxy
    exact mul_inv_eq_one.mp (by simpa [mul_inv_rev,mul_assoc] using hxy)
  have hu0 : ∃ u : Block L, u.Fits ⊥ (Subgroup.zpowers x) ∧ u.cost t ≤ 1+t^4 := by
    by_cases hx' : x = 1
    · subst x
      refine ⟨Block.empty _,by simpa using Block.empty_fits (⊥ : Subgroup L),?_⟩
      rw [Block.empty_cost]
      exact le_add_of_nonneg_right (pow_pos hg.pos _).le
    · refine ⟨_,Block.involution hx' h2 h4 (by simpa [h5] using hx'),?_⟩
      rw [Block.single_cost]
  obtain ⟨u,hu0,hu1⟩ := hu0
  obtain ⟨c,hc⟩ := Block.exists_fits hL (Subgroup.zpowers_le.mpr
    (dimensionSubgroup_antitone K L (by decide : 2 ≤ 4) h4))
  obtain ⟨w,hw'⟩ := Block.exists_fits hL (le_top : D L 2 ≤ ⊤)
  have he' : (Subgroup.zpowers x).map (move f r) = T ⊓ (D L 2).map (move f r) := by
    have hle : T.comap (move f r) ≤ D L 2 := by rw [move_comap,he];exact hc.le
    rw [←he,←move_comap f r]
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨hy,⟨y,hle hy,rfl⟩⟩
    · rintro _ ⟨hy,y,_,rfl⟩
      exact ⟨y,hy,rfl⟩
  have hc' := (hf.move_strict r).over hw hc he'
  obtain ⟨b,hb⟩ := Block.exists_fits hG hw.le
  obtain ⟨d,hd⟩ := Block.exists_fits hG (sup_le htu
    ((map_dimensionSubgroup_le K L (move f r) 2).trans hu'))
  refine ⟨packet f r a (b.join d) v,?_,moving_span f r g hG ha hb hc' hd
    (fun z => ⟨_,c.push_mon _ z⟩) hu hn v hv hx hgen _ le_sup_left
      (fun _ hm => Submodule.mem_sup_right (packet_mem _ _ hm))⟩
  have hR := hw'.width_bound hL hl le_rfl (r := 4) hm
  have ht := hg.pos
  have hw4 : w.cost t ≤ (1+t)^4 := by
    rw [hw'.width hL le_rfl]
    exact pow_le_pow_right₀ (by linarith) hR
  have hp : mass (Fil L) ⊤ n t = u.cost t * c.cost t * w.cost t := by
    rw [←pool_top,((hu0.join hc).join hw').mass_pool hL hl,Block.cost_join,Block.cost_join]
  have hm' : mass (Fil G) a.M n t = t^a.maxWt * (b.join d).cost t * c.cost t * (1+t)^10 := by
    rw [ha.part_ratio hG hg (hw.le.trans htu) hu' hcard,ha.split_cost hG hg hb hc' hd]
    rfl
  refine (packet_mass _ _ hg _ _ v hv').trans ?_
  apply packet_arith ht _ _ (c.cost_pos ht) (w.cost_pos ht) hu1 hw4 hp hm'
  · rw [hp]
    exact mul_pos (mul_pos (u.cost_pos ht) (c.cost_pos ht)) (w.cost_pos ht)
  · exact mul_pos (pow_pos ht _) ((b.join d).cost_pos ht)

end UnitDistance.MixedTower.Selective
