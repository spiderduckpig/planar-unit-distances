module

public import UnitDistance.FilteredHilbertMaps
public import UnitDistance.FilteredHilbertPi
public import UnitDistance.MixedTower.Selective.Groups.Coset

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

open FilteredHilbert

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

structure Good (F : ℕ → Submodule K V) (N : ℕ) (t : ℝ) : Prop where
  anti : Antitone F
  top : F 0 = ⊤
  bot : F N = ⊥
  pos : 0 < t
  one : t ≤ 1

def mass (F : ℕ → Submodule K V) (U : Submodule K V) (N : ℕ) (t : ℝ) :=
  value K V (fun n => U ⊓ F n) N t

namespace Good
variable {F : ℕ → Submodule K V} {E : ℕ → Submodule K W} {N : ℕ} {t : ℝ}
variable (hF : Good F N t) (hE : Good E N t)

theorem base [Finite G] (hG : IsPGroup 2 G) (hN : Nat.card G ≤ N)
    (ht : 0 < t) (ht' : t ≤ 1) : Good (Fil G) N t :=
  ⟨power_antitone K G,rfl,power_eq_bot_of_card_le G 2 hG N hN,ht,ht'⟩

include hF

theorem ends {n : ℕ} (hn : N ≤ n) : F n = ⊥ :=
  bot_unique ((hF.anti hn).trans hF.bot.le)

theorem extend [FiniteDimensional K V] (U : Submodule K V) (n : ℕ) (hn : N ≤ n) :
    mass F U n t = mass F U N t :=
  value_extend_of_le K V _ N n hn (fun k hk => by rw [hF.ends hk,inf_bot_eq]) t

theorem shift (d : ℕ) : Good (fun n => F (n-d)) (N+d) t :=
  ⟨fun _ _ h => hF.anti (Nat.sub_le_sub_right h d),by simpa using hF.top,by simp [hF.bot],hF.pos,hF.one⟩

theorem lengthen (d : ℕ) : Good F (N+d) t :=
  ⟨hF.anti,hF.top,hF.ends (by omega),hF.pos,hF.one⟩

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem mono {U Z : Submodule K V} (hle : U ≤ Z) :
    mass F U N t ≤ mass F Z N t :=
  value_induced_mono K V F hF.anti U Z hle N t hF.pos.le

theorem nonneg (U : Submodule K V) : 0 ≤ mass F U N t :=
  value_nonneg K V _ (fun _ _ h => inf_le_inf_left _ (hF.anti h)) N t hF.pos.le

theorem sup (U Z : Submodule K V) :
    mass F (U ⊔ Z) N t ≤ mass F U N t + mass F Z N t :=
  value_sup_le K V F hF.anti hF.top _ _ N hF.bot t hF.pos.le hF.one

theorem sum {I : Type} [Fintype I] (U : I → Submodule K V) :
    mass F (⨆ i, U i) N t ≤ ∑ i, mass F (U i) N t :=
  value_iSup_le K V F hF.anti hF.top _ N hF.bot t hF.pos.le hF.one

include hE

theorem map (f : V →ₗ[K] W) (U : Submodule K V)
    (hf : ∀ n, (U ⊓ F n).map f ≤ E n) :
    mass E (U.map f) N t + mass F (U ⊓ f.ker) N t ≤ mass F U N t := by
  have he (n : ℕ) : U ⊓ f.ker ⊓ F n = U ⊓ F n ⊓ f.ker := by
    rw [inf_assoc,inf_comm _ (F n),←inf_assoc]
  unfold mass
  simp only [he]
  rw [←value_map_add_kernel K V W (fun n => U ⊓ F n) f N t]
  apply add_le_add_left
  apply value_le_of_stage_le K W _ _ _ _ _ _ _ t hF.pos.le hF.one
  · rw [hF.top,hE.top,inf_top_eq,inf_top_eq]
  · intro n
    exact le_inf (Submodule.map_mono inf_le_left) (hf n)
  · rw [hF.bot,inf_bot_eq,Submodule.map_bot]
  · rw [hE.bot,inf_bot_eq]

theorem map_shift (f : V →ₗ[K] W) (U : Submodule K V) (d : ℕ)
    (hf : ∀ n, (U ⊓ F n).map f ≤ E (n+d)) :
    mass E (U.map f) N t ≤ t^d * mass F U N t := by
  have h (n : ℕ) : (U ⊓ F (n-d)).map f ≤ E n :=
    (hf _).trans (hE.anti (by omega))
  have hi := (hF.shift d).map (hE.lengthen d) f U h
  rw [hE.extend _ (N+d) (by omega)] at hi
  have h' := (le_add_of_nonneg_right ((hF.shift d).nonneg _)).trans hi
  rwa [mass,mass,value_shift_add K V (fun n => U ⊓ F n) N d] at h'

end Good
end UnitDistance.MixedTower.Selective
