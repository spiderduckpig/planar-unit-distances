module

public import UnitDistance.MixedTower.Base.Sieve.Strong
public import UnitDistance.MixedTower.Base.Sieve.Weak

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

/-!
# Quartic witnesses and exhaustive prime classification
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Checks
open UnitDistance.MixedTower.Sieve

abbrev K (p : ℕ) := QuadraticAlgebra (Q p 15) (45 + 12 * ⟨0,1⟩) 0

def rr (p : ℕ) : K p := ⟨⟨0,1⟩,0⟩
def uu (p : ℕ) : K p := ⟨0,1⟩

def Quartic (p : ℕ) : Prop :=
  ∃ i v : K p, Frame i (rr p) (uu p) v ∧
    ∃ j, power (rad j i (rr p) (uu p) v) (p^4/2) 23 = -1

theorem quartic_table {p : ℕ} (h : p = 13 ∨ p = 29 ∨ p = 37 ∨ p = 41) : Quartic p := by
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨5,5*(4-rr 13)*uu 13,by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨12,12*(4-rr 29)*uu 29,by constructor <;> decide +kernel,10,by decide +kernel⟩
  · exact ⟨6,6*(4-rr 37)*uu 37,by constructor <;> decide +kernel,8,by decide +kernel⟩
  · exact ⟨9,9*(4-rr 41)*uu 41,by constructor <;> decide +kernel,8,by decide +kernel⟩

theorem kmap {p : ℕ} {F : Type} [Field F] [CharP F p] {i r u v : F}
    (h : Frame i r u v) : Nonempty (K p →+* F) := by
  let f := ZMod.castHom (dvd_refl p) F
  let g : Q p 15 →+* F := qeval f r (by simp [h.r_sq,map_ofNat])
  have hg : g ⟨0,1⟩ = r := by
    change f 0 + f 1 * r = r
    simp
  exact ⟨qeval g u (by simp [h.u_sq,map_ofNat,hg])⟩

def Fits (p q : ℕ) : Prop :=
  q % 4 = 1 ∧ power (-15 : ZMod p) ((q-1)/4) 23 = 1

instance (p q : ℕ) : Decidable (Fits p q) := by unfold Fits; infer_instance

theorem split_census_gap (p : ℕ) (h0 : p < 4000) (h7 : 7 < p) (hp : p.Prime) (h : Fits p p) :
    p ∈ splitPrimes := by
  have e : (List.range 4000).all (fun n =>
      decide (7 < n → n.minFac = n → Fits n n → n ∈ splitPrimes)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e p (List.mem_range.mpr h0)) h7 hp.minFac_eq h

theorem weak_census_gap (p : ℕ) (h0 : p < 4000) (h7 : 7 < p) (hp : p.Prime) (h : Fits p (p^2))
    (hne1 : p^2 ≠ 3530641) (hne2 : p^2 ≠ 3996001) :
    p ∈ weakPrimes ∨ p ∈ splitPrimes := by
  have e : (List.range 4000).all (fun n =>
      decide (7 < n → n.minFac = n → Fits n (n^2) → n^2 ≠ 3530641 → n^2 ≠ 3996001 →
        n ∈ weakPrimes ∨ n ∈ splitPrimes)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp e p (List.mem_range.mpr h0)) h7 hp.minFac_eq h hne1 hne2

theorem strong_census_gap : ∀ p : Fin 64, 7 < p.val → p.val.Prime → Fits p (p.val^2) →
    p.val ∈ strongPrimes := by decide +kernel

theorem quartic_census_gap : ∀ p : Fin 64, 7 < p.val → p.val.Prime →
    p.val = 13 ∨ p.val = 29 ∨ p.val = 37 ∨ p.val = 41 ∨ p.val ∈ strongPrimes := by decide +kernel

theorem split_census (p : ℕ) (h0 : p < 1871) (h7 : 7 < p) (hp : p.Prime) (h : Fits p p) :
    p ∈ splitPrimes :=
  split_census_gap p (by omega) h7 hp h

theorem weak_census (p : ℕ) (h0 : p < 1871) (h7 : 7 < p) (hp : p.Prime) (h : Fits p (p^2)) :
    p ∈ weakPrimes ∨ p ∈ splitPrimes := by
  have hl : p^2 ≤ 1871^2 := Nat.pow_le_pow_left h0.le _
  exact weak_census_gap p (by omega) h7 hp h (by norm_num at hl; omega) (by norm_num at hl; omega)

theorem strong_census : ∀ p : Fin 44, 7 < p.val → p.val.Prime → Fits p (p.val^2) →
    p.val ∈ strongPrimes :=
  fun p => strong_census_gap ⟨p.val,by omega⟩

theorem quartic_census : ∀ p : Fin 44, 7 < p.val → p.val.Prime →
    p.val = 13 ∨ p.val = 29 ∨ p.val = 37 ∨ p.val = 41 ∨ p.val ∈ strongPrimes :=
  fun p => quartic_census_gap ⟨p.val,by omega⟩

end UnitDistance.MixedTower.Base.Checks
