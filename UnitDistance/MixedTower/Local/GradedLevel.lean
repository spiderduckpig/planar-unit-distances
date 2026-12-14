module

public import UnitDistance.MixedTower.Local.Level
public import UnitDistance.MixedTower.Local.Graded
public import UnitDistance.MixedTower.Local.Letters
public import UnitDistance.MixedTower.Local.SymbolNorm

@[expose] public section

/-!
# The complete Frobenius module over the unramified octic extension
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

open scoped ValuativeRel IsMulCommutative
open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open RamificationTheory.LocalField

variable {K L : Type} [Field K] [Field L] [Algebra K L]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K]
    [ValuativeRel L] [UniformSpace L] [IsNonarchimedeanLocalField L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    {π : K} {D : Dyadic K π} (d : OcticData L D)

section
variable {E : Type} [Field E] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
    [FiniteDimensional K E] [IsGalois K E]

include d

theorem OcticData.group_card : Nat.card Gal(L/K) = 8 :=
  (IsGalois.card_aut_eq_finrank K L).trans d.degree

theorem OcticData.octic (f : Gal(E/K)) (hf : IsSymbol K E f D.uf) :
    Octic (inc K L E) (res K L E) f := by
  refine ⟨inc_inj K L E, restrict_range K L E, d.group_card,?_⟩
  intro x
  rw [(hf.restrict L).abelian]
  exact d.gen x

end

variable {T : Type} [Field T] [Algebra L T] [FiniteDimensional L T] [IsAbelianGalois L T]
    [Algebra K T] [IsScalarTower K L T] [FiniteDimensional K T] [IsGalois K T]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (l : Level K L T (Units.map (algebraMap K L) D.uf))
    (f : Gal(T/K)) (hf : IsSymbol K T f D.uf)

local notation "g" => unitArtin L T
local notation "U" => principalUnits L
local notation "p" => Units.map (algebraMap K L) D.uf

include d hf

theorem OcticData.letters :
    Letters D (inc K L T (g d.a)) (inc K L T (g d.b)) (inc K L T (g d.c)) f := by
  have aux (x : 𝒪[L]ˣ) : IsSymbol K T (inc K L T (g x))
      (normUnits K L (integerUnitsToFieldUnits L x)) :=
    IsSymbol.norm K (isSymbol_abelian.mpr rfl)
  exact ⟨d.na ▸ aux d.a, d.nb ▸ aux d.b, d.nc ▸ aux d.c, hf⟩

include l

set_option maxHeartbeats 700000 in
theorem OcticData.graded :
    Nonempty (Graded Gal(T/L) (fun i => (U i).map g)
      (action K L T f).toMonoidHom (g d.a) (g d.b) (g d.c)) := by
  have h8 : (res K L T f)^8 = 1 := by rw [← d.group_card]; exact pow_card_eq_one'
  obtain ⟨w,hw,hw8⟩ := l.split _ h8
  let q := toFourth Gal(T/L)
  have e : GradeTwo L := gradeTwo_of_valuation d.uniformizer d.two
  have h1 := GradeTwo.first_top d.residue g q l.surj (fourth_kernel _)
    (fourth_surj _)
  obtain ⟨hcard,h2,h3,h4⟩ := e.four_quot_cards d.residue g q l.ker l.surj
    (fourth_kernel _) (fourth_surj _)
  refine graded_of_generators (d.octic f hf) (g d.a) (g d.b) (g d.c)
    (d.letters f hf).generates (action K L T f).toMonoidHom
    (action_spec K L T f) w hw hw8 (fun i => (U i).map g)
    (fun _ _ hij => Subgroup.map_mono (principalUnits_antitone L hij))
    ?stable hcard h1 h2 h3 h4 ?_ ?_ ?_ ?_ ?_
  case stable =>
    intro i hi hi'
    obtain _|n := i
    · omega
    change ((U (n+1)).map g) ≤ ((U (n+1)).map g).comap _
    rw [← l.grades n (by omega)]
    exact fun _ hx => upper_stable K L T d.unram (Nat.cast_nonneg _) f hx
  · exact ⟨d.a^2,e.square d.a1 (by decide : 1 ≤ 1) (by decide),map_pow g d.a 2⟩
  · exact ⟨d.b,d.b3,rfl⟩
  · exact ⟨d.c,d.c4,rfl⟩
  · rw [← map_pow, ← MonoidHom.mem_ker,l.ker]
    exact e.square d.b3 (by decide : 2 ≤ 3) (by decide)
  · rw [← map_pow, ← MonoidHom.mem_ker,l.ker]
    exact e.square d.c4 (by decide : 1 ≤ 4) (by decide)

end UnitDistance.MixedTower.Local

