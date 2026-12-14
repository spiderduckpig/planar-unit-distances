module

public import UnitDistance.MixedTower.Selective.Groups.Move
public import UnitDistance.MixedTower.Selective.Groups.Width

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

open Octic.Short (rightMul)
variable {I L : Type} [Fintype I] [Group L] (f : L →* G) (r : G)
variable [Finite G] {n : ℕ} {t : ℝ}

def packet (a b : Block G) (v : I → R L) :=
  (a.core b).map ((coeff f v).comp (rightMul (delta K r)))

theorem packet_mem {a b : Block G} {v : I → R L} {y : R G}
    (hy : y ∈ a.core b) : act f (y * delta K r) v ∈ packet f r a b v :=
  ⟨y,hy,rfl⟩

theorem packet_mass (hg : Good (Fil G) n t) (a b : Block G)
    (v : I → R L) (hv : v ∈ row L I 3) :
    t * mass (row G I) (packet f r a b v) n t ≤ t^4 * (t^a.maxWt * b.cost t) := by
  let Q := (coeff f v).comp (rightMul (delta K r))
  let U (z : b.Choice) := Submodule.span K {Q (a.rel b z)}
  have h : packet f r a b v ≤ ⨆ z, U z := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    exact le_iSup U z (Submodule.subset_span rfl)
  have hm (z : b.Choice) :
      Q (a.rel b z) ∈ row G I (3+(a.maxWt+b.wt z)) :=
    act_mem f (mul_mem_right K G _ _ _ (mul_mem_add K G a.e_mem (b.mon_mem z))) hv
  have hi := ((hg.vec I).mono h).trans (((hg.vec I).sum U).trans
    (Finset.sum_le_sum (fun z _ => (hg.vec I).line (hm z))))
  refine (mul_le_mul_of_nonneg_left hi hg.pos.le).trans_eq ?_
  rw [Block.cost,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [pow_add,pow_add];ring

theorem packet_arith {q p b c w a t : ℝ}
    (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (hw' : 0 < w)
    (hb : b ≤ 1 + t^4) (hw : w ≤ (1+t)^4) (he : p = b*c*w)
    (ha : a = q*c*(1+t)^10) :
    t^4*q ≤ t^4*(1+t^4)/((1+t)^6*p)*a := by
  have hi : b*w ≤ (1+t^4)*(1+t)^4 := by
    exact mul_le_mul hb hw hw'.le (by positivity)
  subst a
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [he]
  calc
    _ = t^4*q*(1+t)^6*c*(b*w) := by ring
    _ ≤ t^4*q*(1+t)^6*c*((1+t^4)*(1+t)^4) :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by ring

end UnitDistance.MixedTower.Selective
