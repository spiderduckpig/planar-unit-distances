module

public import UnitDistance.MixedTower.Local.OcticData
public import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.LocalClassFieldTheory.Finite.Existence.FiniteUnramifiedField

@[expose] public section

/-!
# The canonical octic field supplies all required input data
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel
open LocalClassFieldTheory LocalFieldTheory LubinTate

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] {π : K} (D : Dyadic K π)

abbrev unramifiedOctic (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] :=
  ↥(localFiniteUnramifiedField K 8 (by decide))

set_option synthInstance.maxHeartbeats 100000 in
theorem exists_octicData : Nonempty (OcticData (unramifiedOctic K) D) := by
  let L := unramifiedOctic K
  have hd : Module.finrank K L = 8 := localFiniteUnramifiedField_finrank K 8 _
  have hκ : Nat.card 𝓀[K] = 2 :=
    (standardLocalField_residueField_natCard K).symm.trans D.card
  have hr : Nat.card 𝓀[L] = 256 := by
    let : Fintype 𝓀[K] := Fintype.ofFinite _
    let : Fintype 𝓀[L] := Fintype.ofFinite _
    have hf : Module.finrank 𝓀[K] 𝓀[L] = 8 :=
      localFiniteUnramifiedField_residue_finrank K 8 _
    have he : Fintype.card 𝓀[L] = Fintype.card 𝓀[K] ^ Module.finrank 𝓀[K] 𝓀[L] :=
      Module.card_eq_pow_finrank
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hf, hκ] at he
    exact he
  exact octicData_of_unramified L D hd hr

end UnitDistance.MixedTower.Local

