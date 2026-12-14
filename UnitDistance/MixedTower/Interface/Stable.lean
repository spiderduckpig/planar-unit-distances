module

public import UnitDistance.MixedTower.Interface.Realize

@[expose] public section
set_option maxHeartbeats 2000000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Stability under complex conjugation

Each conjugated list of local generators factors through its
specified finite group. At the odd primes this follows from the
elementary abelian nature of the target local groups.
-/

noncomputable section
namespace UnitDistance.MixedTower.Interface

open Relations Groups Octic Base.Labels

def lin {d : ℕ} (f : Fin d → Elementary.D d) : Elementary.D d →* Elementary.D d where
  toFun x := Multiplicative.ofAdd (∑ i, x.toAdd i • (f i).toAdd)
  map_one' := by
    change Multiplicative.ofAdd (∑ i, (0 : F) • (f i).toAdd) = _
    simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change (∑ i, (x.toAdd i + y.toAdd i) • (f i).toAdd) = _
    simp only [add_smul,Finset.sum_add_distrib]
    rfl

theorem lin_gen {d : ℕ} (f : Fin d → Elementary.D d) (k : Fin d) :
    lin f (Elementary.gen d k) = f k := by
  apply Multiplicative.toAdd.injective
  change (∑ i, (Pi.single k 1 : Fin d → F) i • (f i).toAdd) = _
  simp [Pi.single_apply]

theorem factor_elementary {d : ℕ} {G : Type} [Group G]
    (p : Elementary.D d →* G) (x : Fin d → G) (h : ∀ i, x i ∈ p.range) :
    ∃ f : Elementary.D d →* G, ∀ i, x i = f (Elementary.gen d i) := by
  choose y hy using (show ∀ i, ∃ z, p z = x i from h)
  exact ⟨p.comp (lin y),fun i => by rw [MonoidHom.comp_apply,lin_gen,hy]⟩

variable {B : Type} [Field B] [NumberField B] {D : Base.Data B}
namespace Rows
variable (R : Rows D) {P : Presentation D} {L : Lifts} (C : Covers P R.A L R.a)

theorem seven_mem (i : Fin 4) (g : Abs (R.u.v i)) :
    C.q (restrict _ g) ∈ (localMap R.A L (seven i)).range := by
  let H := (localMap R.A L (seven i)).range
  have h : (Subgroup.zpowers (restrict (R.u.v i) (R.u.f i)) : Set (Base.Γ B)) ⊆
      C.q ⁻¹' (H : Set (Cut R.A L)) := by
    change Subgroup.zpowers _ ≤ H.comap C.q.toMonoidHom
    apply Subgroup.zpowers_le.mpr
    exact ⟨_,(C.gen (seven i) (0 : Fin 1)).symm⟩
  have hf : Set.Finite (H : Set (Cut R.A L)) := Set.finite_range _
  exact closure_minimal h (hf.isClosed.preimage C.q.continuous) (R.u.cyclic i g)

theorem tm_transport (D : Base.Data B) (i : Fin 3) :
    ∃ j, Nonempty (Base.Transport D (D.tmPlace i) (D.tmPlace j)) := by
  have e : (move D.j (D.tmPlace i)).asIdeal.absNorm = 9 ∨
      (move D.j (D.tmPlace i)).asIdeal.absNorm = 5 := by
    by_cases hi : i = 0
    · left
      refine (D.norm_at (by decide) D.type_three _).mp ?_
      rw [move_nat,D.norm_at (by decide) D.type_three,D.tmPlace_norm,ite_eq_left hi]
      decide
    · right
      refine (D.norm_at (by decide) D.type_five _).mp ?_
      rw [move_nat,D.norm_at (by decide) D.type_five,D.tmPlace_norm,ite_eq_right hi]
      decide
  obtain ⟨j,hj⟩ := D.tmPlace_exhaust _ e
  exact ⟨j,⟨D.transport _ _ (by rw [hj,D.j_move])⟩⟩

theorem seven_transport (i : Fin 4) :
    ∃ j, Nonempty (Base.Transport D (R.u.v i) (R.u.v j)) := by
  have e : (move D.j (R.u.v i)).asIdeal.absNorm = 49 := by
    refine (D.norm_at (by decide) D.type_seven _).mp ?_
    rw [move_nat,D.norm_at (by decide) D.type_seven,R.u.norm]
    decide
  obtain ⟨j,hj⟩ := R.u.exhaust _ e
  exact ⟨j,⟨D.transport _ _ (by rw [hj,D.j_move])⟩⟩

theorem stable : ∀ x, C.q x = 1 → C.q (D.σ x) = 1 := by
  apply C.stable
  rintro (i|i|i)
  · obtain ⟨j,e,a,h⟩ := R.twin i
    let f : LocalGroup R.A (dy i) →* Cut R.A L :=
      (localMap R.A L (dy j)).comp e.toMonoidHom
    refine ⟨(MulAut.conj (C.q a)).toMonoidHom.comp f,fun k => ?_⟩
    change C.q (D.σ ((R.r i).image k)) =
      C.q a * localMap R.A L (dy j) (e ((R.r i).genAt k)) * (C.q a)⁻¹
    rw [(h k).1,(h k).2,map_mul,map_mul,map_inv]
    exact congrArg (fun z => C.q a * z * (C.q a)⁻¹) (C.gen (dy j) k)
  · obtain ⟨j,⟨T⟩⟩ := tm_transport D i
    let p : Elementary.D 2 →* Cut R.A L :=
      (MulAut.conj (C.q T.adjust)).toMonoidHom.comp (localMap R.A L (tame j))
    apply factor_elementary p (fun k => C.q (D.σ (R.a (tame i) k)))
    intro k
    let g := (Tame.row D i).x k
    refine ⟨(Tame.row D j).map R.A (T.aut g),?_⟩
    change C.q T.adjust * localMap R.A L (tame j) _ * (C.q T.adjust)⁻¹ =
      C.q (D.σ (restrict _ g))
    rw [T.restrict,map_mul,map_mul,map_inv,R.tm_eq C j]
  · obtain ⟨j,⟨T⟩⟩ := R.seven_transport i
    let p : Elementary.D 1 →* Cut R.A L :=
      (MulAut.conj (C.q T.adjust)).toMonoidHom.comp (localMap R.A L (seven j))
    apply factor_elementary p (fun k => C.q (D.σ (R.a (seven i) k)))
    intro k
    obtain ⟨x,hx⟩ := R.seven_mem C j (T.aut (R.u.f i))
    refine ⟨x,?_⟩
    change C.q T.adjust * localMap R.A L (seven j) x * (C.q T.adjust)⁻¹ =
      C.q (D.σ (restrict _ (R.u.f i)))
    rw [T.restrict,map_mul,map_mul,map_inv,hx]

end Rows
end UnitDistance.MixedTower.Interface
