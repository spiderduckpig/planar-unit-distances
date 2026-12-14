module

public import UnitDistance.MixedTower.Interface.Range
public import UnitDistance.MixedTower.Local.AdicKernel
public import UnitDistance.MixedTower.Selective.Depth.Attachment
public import UnitDistance.MixedTower.Selective.Depth.Rows

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-!
# Choosing compatible primes in stable finite stages
-/

noncomputable section
namespace UnitDistance.MixedTower.Selective.Depth

open NumberField UnitDistance.NumberFieldAnalysis
open ArithmeticProP Interface Groups
open scoped Pointwise commutatorElement

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B} {R : Rows D}
    (s : Interface.Stage R)

attribute [local instance] Base.stage_finite Base.stage_galois
local instance stage_nf (U : OpenNormalSubgroup (Base.Γ B)) : NumberField (Base.stage U) :=
  NumberField.of_module_finite B _

abbrev stageEquiv : s.H ≃* Gal(s.K/B) :=
  openNormalQuotientEquivFiniteGaloisField B (Base.Omega B) s.U

def image (v : Base.Place B) : Abs v →* Gal(s.K/B) :=
  (stageEquiv s).toMonoidHom.comp (s.decomp v)

theorem image_spec (v : Base.Place B) (g : Abs v) (x : s.K) :
    Interface.restrict v g (s.K.val x) = s.K.val (image s v g x) :=
  (openNormalQuotientEquivFiniteGaloisField_apply B (Base.Omega B) s.U
    (Interface.restrict v g) x).symm

theorem image_range (v : Base.Place B) :
    (image s v).range = (s.decomp v).range.map (stageEquiv s).toMonoidHom := by
  rw [← MonoidHom.range_comp]
  rfl

theorem stabilizer (v : Base.Place B) :
    ∃ P : PrimeFiber B s.K v, (s.decomp v).range.map (stageEquiv s).toMonoidHom =
      MulAction.stabilizer Gal(s.K/B) P.1.asIdeal := by
  obtain ⟨P,hP,_⟩ := attach v s.K.val (image s v) (image_spec s v)
  exact ⟨P,(image_range s v).symm.trans hP⟩

theorem image_commutator (i : Fin 4) :
    image s (D.dyPlace i) (⁅(R.r i).s.f,(R.r i).s.a⁆^2) =
      stageEquiv s (s.localImage (dy i) ((R.A.data i).a₁ ^ 2)) := by
  have ha : R.dyMap i (R.r i).s.a = (R.A.data i).a := (R.r i).letters 0
  have hf : R.dyMap i (R.r i).s.f = (R.A.data i).f := (R.r i).letters 3
  change stageEquiv s (s.decomp (D.dyPlace i) _) = _
  rw [s.dy_action,map_pow,map_commutatorElement,ha,hf]

theorem dyadic (i : Fin 4) (hq : Groups.quaternion i = true) (h : DeepRow (R.r i)) :
    ∃ P : PrimeFiber B s.K (D.dyPlace i),
      (s.decomp (D.dyPlace i)).range.map (stageEquiv s).toMonoidHom =
        MulAction.stabilizer Gal(s.K/B) P.1.asIdeal ∧
      ∀ x : 𝓞 s.K, stageEquiv s (s.localImage (dy i) ((R.A.data i).a₁ ^ 2)) • x - x ∈
        P.1.asIdeal ^ 10 := by
  let v := D.dyPlace i
  obtain ⟨P,hP,hc⟩ := attach v s.K.val (image s v) (image_spec s v)
  let F := adjoined v s.K.val
  let : FiniteDimensional (Base.completion v) F := Layers.Adjoined.finite v _
  let : IsGalois (Base.completion v) F := Layers.Adjoined.galois v _
  have hk : F.fixingSubgroup = (R.r i).δ.toMonoidHom.ker :=
    (Local.AdicKernel.ker v s.K.val s.m s.fixes).trans (s.dy_ker i)
  have hd := h F hk
  have hb := (R.r i).bound.bounds F hk
  rw [hq] at hb hd
  refine ⟨P,(image_range s v).symm.trans hP,?_⟩
  rw [← image_commutator s i]
  exact hc _ _ hb hd

end UnitDistance.MixedTower.Selective.Depth

