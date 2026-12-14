module

public import UnitDistance.MixedTower.Groups.Collect

@[expose] public section
set_option autoImplicit false

/-!
# Completeness of the dyadic relations

Besides proving a bound on the order, applying collection in the product
of the given group and a test group proves the mapping property.
-/

namespace UnitDistance.MixedTower.Groups
open Subgroup
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {q : Bool}

/-- The equations of the two types. No generation or exact order is assumed. -/
structure DRel (Q : Bool) (a b c f : G) : Prop where
  f_pow : f ^ 8 = 1
  a_pow : a ^ 4 = 1
  b_sq : b ^ 2 = 1
  c_sq : c ^ 2 = 1
  a₁_pow : ⁅f,a⁆ ^ 4 = 1
  a₂_sq : ⁅f,⁅f,a⁆⁆ ^ 2 = 1
  a₃_sq : ⁅f,⁅f,⁅f,a⁆⁆⁆ ^ 2 = 1
  b₁_sq : ⁅f,b⁆ ^ 2 = 1
  z_sq : ⁅a,⁅f,a⁆⁆ ^ 2 = 1
  a₄_eq : ⁅f,⁅f,⁅f,⁅f,a⁆⁆⁆⁆ = 1
  b₂_eq : ⁅f,⁅f,b⁆⁆ = 1
  fc : ⁅f,c⁆ = 1
  fz : ⁅f,⁅a,⁅f,a⁆⁆⁆ = 1
  a₁_sq_of_A : Q = false → ⁅f,a⁆ ^ 2 = 1
  z_eq_of_A : Q = false → ⁅a,⁅f,a⁆⁆ = 1
  commute : ∀ x ∈ ({b,c,⁅f,b⁆,⁅f,⁅f,a⁆⁆,⁅f,⁅f,⁅f,a⁆⁆⁆,⁅a,⁅f,a⁆⁆} : Set G),
    ∀ y ∈ ({a,⁅f,a⁆,b,c,⁅f,b⁆,⁅f,⁅f,a⁆⁆,⁅f,⁅f,⁅f,a⁆⁆⁆,⁅a,⁅f,a⁆⁆} : Set G), Commute x y

namespace DRel

theorem of_presentation (p : Local.Presentation q G) : DRel q p.a p.b p.c p.f :=
  ⟨p.f_pow,p.a_pow,p.b_sq,p.c_sq,p.a₁_pow,p.a₂_sq,p.a₃_sq,p.b₁_sq,p.z_sq,p.a₄_eq,
    p.b₂_eq,p.fc,p.fz,p.a₁_sq_of_A,p.z_eq_of_A,p.commute⟩

variable {a b c f : G} {a' b' c' f' : H}

theorem prod (h : DRel q a b c f) (k : DRel q a' b' c' f') :
    DRel q (a,a') (b,b') (c,c') (f,f') := by
  refine ⟨Prod.ext h.f_pow k.f_pow,Prod.ext h.a_pow k.a_pow,
    Prod.ext h.b_sq k.b_sq,Prod.ext h.c_sq k.c_sq,Prod.ext h.a₁_pow k.a₁_pow,
    Prod.ext h.a₂_sq k.a₂_sq,Prod.ext h.a₃_sq k.a₃_sq,Prod.ext h.b₁_sq k.b₁_sq,
    Prod.ext h.z_sq k.z_sq,Prod.ext h.a₄_eq k.a₄_eq,
    Prod.ext h.b₂_eq k.b₂_eq,Prod.ext h.fc k.fc,Prod.ext h.fz k.fz,
    fun e => Prod.ext (h.a₁_sq_of_A e) (k.a₁_sq_of_A e),
    fun e => Prod.ext (h.z_eq_of_A e) (k.z_eq_of_A e),?_⟩
  intro u hu v hv
  apply Prod.ext
  · exact (h.commute u.1 (by
      rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> first
        | exact Or.inl rfl
        | simp [commutatorElement_def])
      v.1 (by rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [commutatorElement_def])).eq
  · exact (k.commute u.2 (by rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [commutatorElement_def])
      v.2 (by rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [commutatorElement_def])).eq

theorem bound [Finite G] (h : DRel q a b c f) :
    Nat.card (closure ({f,a,⁅f,a⁆,b,c,⁅f,b⁆,⁅f,⁅f,a⁆⁆,⁅f,⁅f,⁅f,a⁆⁆⁆,⁅a,⁅f,a⁆⁆} : Set G)) ≤
      if q then 8192 else 2048 := by
  let x := ⁅f,a⁆
  let u := ⁅f,⁅f,a⁆⁆
  let v := ⁅f,⁅f,⁅f,a⁆⁆⁆
  let y := ⁅f,b⁆
  let z := ⁅a,⁅f,a⁆⁆
  let C : Set G := {b,c,y,u,v,z}
  have hz : z ^ (if q then 2 else 1) = 1 := by
    split
    · exact h.z_sq
    · rename_i he
      rw [pow_one]
      exact h.z_eq_of_A (by simpa using he)
  have hx : x ^ (if q then 4 else 2) = 1 := by
    split
    · exact h.a₁_pow
    · rename_i he
      exact h.a₁_sq_of_A (by simpa using he)
  have h₀ : Nat.card (closure (∅ : Set G)) ≤ 1 := by simp
  have step (w : G) {n d : ℕ} (hn : 0 < n) (hw : w^n = 1) {S : Set G}
      (hd : Nat.card (closure S) ≤ d)
      (hc : ∀ t ∈ S, ⁅w,t⁆ ∈ closure S) : Nat.card (closure (insert w S)) ≤ d*n :=
    (card_insert w hn hw hc).trans (Nat.mul_le_mul_right _ hd)
  have central (w : G) (hw : w ∈ insert a (insert x C)) {S : Set G} (hs : S ⊆ C) :
      ∀ t ∈ S, ⁅w,t⁆ ∈ closure S := by
    intro t ht
    rw [commutatorElement_eq_one_iff_commute.mpr (h.commute t (hs ht) w hw).symm]
    exact one_mem _
  have h₁ := step z (by split <;> decide) hz h₀ (by simp)
  rw [show insert z (∅ : Set G) = {z} by simp] at h₁
  have h₂ := step v (by decide) h.a₃_sq h₁
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have h₃ := step u (by decide) h.a₂_sq h₂
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have h₄ := step y (by decide) h.b₁_sq h₃
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have h₅ := step c (by decide) h.c_sq h₄
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have h₆ := step b (by decide) h.b_sq h₅
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have h₇ := step x (by split <;> decide) hx h₆
    (central _ (by simp [C]) (by simp [Set.insert_subset_iff,C]))
  have hc : ∀ t ∈ insert x C, ⁅a,t⁆ ∈ closure (insert x C) := by
    intro t ht
    rcases ht with rfl | ht
    · apply subset_closure
      change z ∈ insert x C
      simp [C]
    · rw [commutatorElement_eq_one_iff_commute.mpr (h.commute t ht a (by simp)).symm]
      exact one_mem _
  have h₈ := step a (by decide) h.a_pow h₇ hc
  have hf : ∀ t ∈ insert a (insert x C), ⁅f,t⁆ ∈ closure (insert a (insert x C)) := by
    intro t ht
    rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact subset_closure (by simp [C,x])
    · exact subset_closure (by simp [C,x,u])
    · exact subset_closure (by simp [C,y])
    · rw [h.fc]; exact one_mem _
    · rw [show ⁅f,y⁆ = 1 from h.b₂_eq]; exact one_mem _
    · exact subset_closure (by simp [C,u,v])
    · rw [show ⁅f,v⁆ = 1 from h.a₄_eq]; exact one_mem _
    · rw [show ⁅f,z⁆ = 1 from h.fz]; exact one_mem _
  have h₉ := step f (by decide) h.f_pow h₈ hf
  refine h₉.trans ?_
  split <;> decide


theorem hom [Finite H] (p : Local.Presentation q G) (h : DRel q a' b' c' f') :
    ∃ φ : G →* H, φ p.a = a' ∧ φ p.b = b' ∧ φ p.c = c' ∧ φ p.f = f' := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [p.card]; split <;> decide)
  let d := (p.a,a')
  let e := (p.b,b')
  let u := (p.c,c')
  let v := (p.f,f')
  let S : Set (G × H) :=
    {v,d,⁅v,d⁆,e,u,⁅v,e⁆,⁅v,⁅v,d⁆⁆,⁅v,⁅v,⁅v,d⁆⁆⁆,⁅d,⁅v,d⁆⁆}
  let B := closure S
  have hd : d ∈ B := subset_closure (by simp [S])
  have he : e ∈ B := subset_closure (by simp [S])
  have hu : u ∈ B := subset_closure (by simp [S])
  have hv : v ∈ B := subset_closure (by simp [S])
  let π := (MonoidHom.fst G H).comp B.subtype
  have surj : Function.Surjective π := by
    have htop : Subgroup.closure (Set.range ![p.a,p.b,p.c,p.f]) ≤ π.range := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨i,rfl⟩
      fin_cases i
      · exact ⟨⟨d,hd⟩,rfl⟩
      · exact ⟨⟨e,he⟩,rfl⟩
      · exact ⟨⟨u,hu⟩,rfl⟩
      · exact ⟨⟨v,hv⟩,rfl⟩
    rw [p.gen] at htop
    exact fun g => htop (mem_top g)
  have card : Nat.card B ≤ Nat.card G := by
    rw [p.card]
    exact ((DRel.of_presentation p).prod h).bound
  let ψ := MulEquiv.ofBijective π (surj.bijective_of_nat_card_le card)
  let φ := ((MonoidHom.snd G H).comp B.subtype).comp ψ.symm.toMonoidHom
  have lift (x : G × H) (hx : x ∈ B) : φ x.1 = x.2 := by
    change (ψ.symm (ψ ⟨x,hx⟩)).val.2 = x.2
    rw [ψ.symm_apply_apply]
  exact ⟨φ,lift d hd,lift e he,lift u hu,lift v hv⟩

end DRel
end UnitDistance.MixedTower.Groups
