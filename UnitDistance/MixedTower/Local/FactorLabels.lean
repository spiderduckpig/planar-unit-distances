module

public import UnitDistance.MixedTower.Local.Joint
public import UnitDistance.MixedTower.Local.SmallPower

@[expose] public section

/-!
# The elementary quaternion quotient factors through the small module
-/

noncomputable section
namespace UnitDistance.MixedTower.Local
open Quaternion

variable {A M H X I : Type} [CommGroup A] [CommGroup M] [Group H]
    [CommGroup X] [Group I] {U : ℕ → Subgroup A} {φ : A →* A}
    {a b c : A} {s : ℕ} {q : A →* M} {ψ : M →* M}

theorem Small.factor_labels (S : Small U φ a b c s q ψ)
    (p : I →* A) (hp : Function.Surjective p) (u : I →* H)
    {z : H} {r : H →* X} (l : Labels z r)
    (h : ∀ x, p x = 1 → r (u x) = 1)
    (F : I →* I) (hF : ∀ x, p (F x) = φ (p x))
    (h2 : ∀ x, r (u (F (F x))) = r (u x))
    (x : I) (hx : q (p x) = 1) : r (u x) = 1 := by
  let e := QuotientGroup.quotientKerEquivOfSurjective p hp
  let χ := (QuotientGroup.lift p.ker (r.comp u) (fun x hx => h x hx)).comp
    e.symm.toMonoidHom
  have he (y : I) : χ (p y) = r (u y) := by
    have h' : e.symm (p y) = QuotientGroup.mk' p.ker y := e.symm_apply_apply (QuotientGroup.mk' p.ker y)
    unfold χ
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,h']
    rfl
  have hc (y : A) : χ (φ (φ y)) = χ y := by
    obtain ⟨v,rfl⟩ := hp y
    rw [← hF,← hF,he,he,h2]
  rw [← he]
  exact S.factors χ l.elementary hc (show p x ∈ q.ker from hx)

end UnitDistance.MixedTower.Local

