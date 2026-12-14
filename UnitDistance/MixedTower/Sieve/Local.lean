module

public import UnitDistance.MixedTower.Base.Seven.Criterion
public import UnitDistance.MixedTower.Base.Roots

@[expose] public section
set_option maxHeartbeats 1500000
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A zero label forces splitting for every residual frame

The elementary field contains the roots of the conjugates of each
radicand. A zero Frobenius label at one place therefore gives the
square tests for all choices of the frame in its residue field.
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Data
open NumberField Sieve

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem frob_squares (w : Place B) (hw : w ∉ S B)
    (hz : D.χ (Interface.restrict w (Seven.frob w)) = 1) (k : Fin 11) :
    IsSquare (algebraMap B (completion w) (D.d k)) := by
  apply (D.frob_zero_iff w hw k).mp
  rw [hz]
  rfl

theorem frob_frame (w : Place B) (hw : w ∉ S B)
    (hz : D.χ (Interface.restrict w (Seven.frob w)) = 1) {p : ℕ} (hp : 5 < p)
    {F : Type} [Field F] [Fintype F] [CharP F p]
    (f : 𝓞 B →+* F) (hker : ∀ x, f x = 0 ↔ x ∈ w.asIdeal)
    (hsur : Function.Surjective f) (hcard : Fintype.card F = w.asIdeal.absNorm)
    {i r u v : F} (h : Sieve.Frame i r u v) (k : Fin 11) :
    IsSquare (Sieve.rad k i r u v) := by
  obtain ⟨σ,hi,hr,hu,hv⟩ := D.lift_frame hp f h
  have he : f (onO σ (D.radical k)) = Sieve.rad k i r u v := by
    rw [radical,map_rad,map_rad,hi,hr,hu,hv]
  rw [← he]
  by_cases hx : f (onO σ (D.radical k)) = 0
  · exact hx.symm ▸ (show IsSquare (0 : F) from ⟨0,(zero_mul _).symm⟩)
  apply (Seven.comp_square_iff w f hker hsur (by rw [ringChar.eq F p]; omega)
    hcard _ hx).mp
  rw [coe_onO,coe_radical]
  exact D.isSquare_conjugate (D.frob_squares w hw hz) σ k

end UnitDistance.MixedTower.Base.Data
