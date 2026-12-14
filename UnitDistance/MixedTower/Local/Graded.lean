module

public import UnitDistance.MixedTower.Local.Cut
public import UnitDistance.MixedTower.Local.Octic
public import UnitDistance.MixedTower.Local.FourthCard

@[expose] public section

/-!
# Passing to the fourth-power quotient and identifying the graded subgroups
-/

noncomputable section
namespace UnitDistance.MixedTower.Local

variable (A : Type) [CommGroup A]

abbrev Fourth := A ⧸ (powMonoidHom (α := A) 4).range
abbrev toFourth : A →* Fourth A := QuotientGroup.mk' _

theorem fourth_surj : Function.Surjective (toFourth A) := QuotientGroup.mk'_surjective _

theorem fourth_kernel (x : A) : toFourth A x = 1 ↔ ∃ y, y^4 = x :=
  QuotientGroup.eq_one_iff _

theorem fourth_exp (x : Fourth A) : x^4 = 1 := by
  obtain ⟨y,rfl⟩ := fourth_surj A x
  rw [← map_pow,fourth_kernel]
  exact ⟨y,rfl⟩

variable {A}

def fourth_action (φ : A →* A) : Fourth A →* Fourth A :=
  QuotientGroup.map _ _ φ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨φ x,(map_pow φ x 4).symm⟩)

theorem fourth_action_apply (φ : A →* A) (x : A) :
    fourth_action φ (toFourth A x) = toFourth A (φ x) := rfl

theorem fourth_action_eight (φ : A →* A) (h : ∀ x, φ^[8] x = x) (y : Fourth A) :
    (fourth_action φ)^[8] y = y := by
  obtain ⟨x,rfl⟩ := fourth_surj A y
  have he (n : ℕ) : (fourth_action φ)^[n] (toFourth A x) = toFourth A (φ^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fourth_action_apply]
  rw [he, h]

theorem two_fixed (H : Subgroup A) (hH : Nat.card H = 2)
    (φ : A →* A) (hφ : ∀ x, φ^[8] x = x) (hs : H ≤ H.comap φ)
    {x : A} (hx : x ∈ H) : φ x = x := by
  by_cases h : x = 1
  · rw [h,map_one]
  have hn : φ x ≠ 1 := by
    intro he
    apply h
    rw [← hφ x, Function.iterate_succ_apply, he, Function.iterate_fixed (map_one _)]
  have he : (⟨φ x,hs hx⟩ : H) = ⟨x,hx⟩ := ((Nat.card_eq_two_iff' (1:H)).mp hH).unique
    (fun e => hn (congrArg Subtype.val e)) (fun e => h (congrArg Subtype.val e))
  exact congrArg Subtype.val he

open Strings

theorem block_subset {H : Subgroup A} {φ : A →* A}
    (hs : H ≤ H.comap φ) {x : A} (hx : x ∈ H) (n : ℕ) :
    block (delta φ) x n ≤ H := by
  rw [block_le]
  intro i hi
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply', delta_apply]
    exact H.div_mem (hs (ih (by omega))) (ih (by omega))

/-- The full fourth-power module together with its graded subgroups. -/
structure Graded (A : Type) [CommGroup A] (U : ℕ → Subgroup A) (φ : A →* A) (a b c : A) where
  regular : Regular (Fourth A)
  frob : regular.φ = fourth_action φ
  first : regular.a = toFourth A a
  second : regular.b = toFourth A b
  third : regular.c = toFourth A c
  u1 : (U 1).map (toFourth A) = ⊤
  u2 : (U 2).map (toFourth A) = regular.second
  u3 : (U 3).map (toFourth A) = regular.third
  u4 : (U 4).map (toFourth A) = regular.fourth

variable {G C : Type} [Group G] [Finite G] [Group C]
    {j : A →* G} {r : G →* C} {f : G}

theorem graded_of_generators (t : Octic j r f)
    (a b c : A) (hg : GeneratesTwo (j a) (j b) (j c) f)
    (φ : A →* A) (h : ∀ x, j (φ x) = f * j x * f⁻¹)
    (w : G) (hw : r w = r f) (hw8 : w^8 = 1)
    (U : ℕ → Subgroup A) (hm : Antitone U) (hs : ∀ i, 1 ≤ i → i ≤ 4 → U i ≤ (U i).comap φ)
    (hc : Nat.card (Fourth A) = 33554432)
    (h1 : (U 1).map (toFourth A) = ⊤)
    (h2 : Nat.card ((U 2).map (toFourth A)) = 131072)
    (h3 : Nat.card ((U 3).map (toFourth A)) = 512)
    (h4 : Nat.card ((U 4).map (toFourth A)) = 2)
    (ha : a^2 ∈ U 2) (hb : b ∈ U 3) (hd : c ∈ U 4) (hb2 : b^2 = 1) (hc2 : c^2 = 1) :
    Nonempty (Graded A U φ a b c) := by
  let : Finite (Fourth A) := Nat.finite_of_card_ne_zero (hc.trans_ne (by decide))
  let q := toFourth A
  let ψ := fourth_action φ
  have hcyc (x : A) : φ^[8] x = x := by
    have hr : f^8 ∈ j.range := by
      rw [t.exact,MonoidHom.mem_ker,map_pow,← t.card]
      exact pow_card_eq_one'
    obtain ⟨y,hy⟩ := hr
    have he (n : ℕ) : j (φ^[n] x) = f^n * j x * (f^n)⁻¹ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', h, ih, pow_succ',mul_inv_rev]
        simp only [mul_assoc]
    apply t.inj
    rw [he,← hy,← map_mul,mul_comm,map_mul,mul_inv_cancel_right]
  have hψ : ∀ x, ψ^[8] x = x := fourth_action_eight φ hcyc
  have hstable (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 4) :
      (U i).map q ≤ ((U i).map q).comap ψ := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨φ x, hs i hi hi' hx,rfl⟩
  let R : Regular (Fourth A) := {
    φ := ψ
    a := q a
    b := q b
    c := q c
    card := hc
    exp := fourth_exp A
    b2 := by rw [← map_pow,hb2,map_one]
    c2 := by rw [← map_pow,hc2,map_one]
    fixed := two_fixed _ h4 ψ hψ (hstable 4 (by decide) le_rfl) ⟨c,hd,rfl⟩
    cyclic := hψ
    gen := t.generate a b c hg q (fourth_surj A) hc (fourth_exp A) φ h ψ
      (fun _ => rfl) w hw hw8 }
  refine ⟨⟨R,rfl,rfl,rfl,rfl,h1,?_,?_,?_⟩⟩
  · symm
    apply Subgroup.eq_of_le_of_card_ge _ (h2.le.trans R.second_card)
    refine sup_le (block_subset (hstable 2 (by decide) (by decide))
      ⟨a^2,ha,map_pow q a 2⟩ _) (sup_le ?_ ?_)
    · exact block_subset (hstable 2 (by decide) (by decide))
        ⟨b,hm (by decide : 2 ≤ 3) hb,rfl⟩ _
    · exact Subgroup.zpowers_le.mpr ⟨c,hm (by decide : 2 ≤ 4) hd,rfl⟩
  · symm
    apply Subgroup.eq_of_le_of_card_ge _ (h3.le.trans R.third_card)
    exact sup_le (block_subset (hstable 3 (by decide) (by decide)) ⟨b,hb,rfl⟩ _)
      (Subgroup.zpowers_le.mpr ⟨c,hm (by decide : 3 ≤ 4) hd,rfl⟩)
  · symm
    apply Subgroup.eq_of_le_of_card_ge _ (h4.le.trans R.fourth_card)
    exact Subgroup.zpowers_le.mpr ⟨c,hd,rfl⟩

end UnitDistance.MixedTower.Local

