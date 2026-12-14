module

public import UnitDistance.MixedTower.Groups.Prepare

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-!
# Solving for the degree-three term of a quartic probe

Of the two-sided shifts of the retained quadratics, all left shifts
and all but 48 right shifts can be prescribed independently, together
with ten new cubic equations. The remaining shifts follow from the
overlap identities and the exact native dependence on the brackets.
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Reading
open Octic.Short

variable {L : Lifts} {A : Dyadics} (p : Reading) (Y : Family M)

def reduced (z : Z →ₗ[K] K) (j : Jet × ℕ) : List (W × K) :=
  ((kept 0).map fun i => (t12 (e i) j.1.b,-z (t13 (e i) j.1.c))) ++
  ((kept j.2).map fun i => (t21 j.1.b (e i),-z (t31 j.1.c (e i))))

def equations (z : Z →ₗ[K] K) (Y : Family M) : List (W × K) :=
  (qRows Y).flatMap (reduced z) ++ (cRows Y).map (fun j => (j.c,-z j.d))

structure Reduced : Prop where
  left : ∀ j ∈ qRows Y, p.left j.1 = 0
  right : ∀ j ∈ qRows Y, ∀ i ∈ kept j.2, p.right j.1 (e i) = 0
  c : ∀ j ∈ cRows Y, p.test j = 0

theorem third_eq (h : Realizes L) (z : Z →ₗ[K] K) :
    (equations z (X L)).map Prod.fst = thirdSystem := by
  simp only [equations,thirdSystem,← q_cols h,← c_cols h,List.map_append,List.map_map,
    map_flat,reduced,shifts,List.flatMap_map,Function.comp_def]

theorem reduce (r : RankData) (h : Realizes L) (z : Z →ₗ[K] K) :
    ∃ v, (Reading.mk 0 v z).Reduced (X L) := by
  have hi : Full ((equations z (X L)).map Prod.fst) := by rw [third_eq h]; exact r.third
  obtain ⟨v,hv⟩ := interpolate hi Prod.snd
  rw [equations,all_append,all_flat,all_map] at hv
  have he := hv.1
  simp only [reduced,all_append,all_map] at he
  refine ⟨v,?_,?_,?_⟩
  · intro j hj
    apply complete_zero.zero _ _ (by simp)
    intro i hi
    rw [left_eq]
    exact eq_neg_iff_add_eq_zero.mp ((he j hj).1 i hi)
  · intro j hj i hi
    rw [right_eq]
    exact eq_neg_iff_add_eq_zero.mp ((he j hj).2 i hi)
  · intro j hj
    simp only [test,LinearMap.zero_apply,zero_add]
    exact eq_neg_iff_add_eq_zero.mp (hv.2 j hj)

variable {p}

theorem omitted_left (r : RankData) (h : Realizes L) (hn : Native A L)
    (hz : QuarticTop p.z) (hp : p.Reduced (X L)) :
    p.LeftOK (Jet.br (τ (X L) 1) (φ (X L) 1)) := by
  constructor
  · apply LinearMap.ext; intro x
    rw [left_eq]
    apply omitted_shift (u := p.v.comp (t12_right x)) r h hn (hz.toLeft x)
    obtain ⟨D,T,_⟩ := (quad_all _ _ _ _).mp hp.left
    exact ⟨fun i => LinearMap.congr_fun (D i).2.2.1 x,
      fun i => LinearMap.congr_fun (D i).2.2.2.2.2 x,
      fun i hi => LinearMap.congr_fun ((T i).2.2 hi) x⟩
  · rw [Jet.br_b]
    have e := hz.omitted
    unfold omittedTensor at e
    rw [← first_cols h] at e
    exact e

theorem omitted_right (r : RankData) (h : Realizes L) (hn : Native A L)
    (hz : QuarticTop p.z)
    (hb : ∀ x, Brackets (fun j => p.right j x) (X L)) :
    p.right (Jet.br (τ (X L) 1) (φ (X L) 1)) = 0 := by
  apply LinearMap.ext; intro x
  rw [right_eq]
  exact omitted_shift (u := p.v.comp (t21_left x)) r h hn (hz.toRight x) (hb x)

theorem solve (r : RankData) (h : Realizes L) (hn : Native A L)
    (hz : QuarticTop p.z) (hp : p.Reduced (X L)) : p.Prepared (X L) := by
  have hk (e : Jet × ℕ) (he : e ∈ qRows (X L)) :
      p.LeftOK e.1 ∧ ∀ i ∈ kept e.2, p.right e.1 (Groups.e i) = 0 :=
    ⟨⟨hp.left _ he,hz.second _ (q_mem h he)⟩,hp.right _ he⟩
  obtain ⟨D,T,C⟩ := (quad_all _ _ _ _).mp hk
  have empty (j : Jet) (hj : ∀ i ∈ kept 0, p.right j (Groups.e i) = 0) : p.right j = 0 :=
    complete_zero.zero _ hj (by simp)
  have dyadic (i) :
      p.right (Jet.sq (b (X L) i)) = 0 ∧ p.right (Jet.sq (c (X L) i)) = 0 ∧
      p.right (Jet.br (a (X L) i) (b (X L) i)) = 0 ∧
      p.right (Jet.br (a (X L) i) (c (X L) i)) = 0 ∧
      p.right (Jet.br (b (X L) i) (c (X L) i)) = 0 ∧
      p.right (Jet.br (f (X L) i) (c (X L) i)) = 0 := by
    obtain ⟨bs,cs,ab,ac,bc,fc⟩ := D i
    have ac0 := empty _ ac.2
    have bc0 := empty _ bc.2
    have fc0 := empty _ fc.2
    have hab := r.ab i
    have hb := r.b i
    have hc := r.c i
    rw [← first_cols h] at hab hb hc
    have ab0 : p.right (Jet.br (a (X L) i) (b (X L) i)) = 0 := by
      apply hab.zero _ ab.2
      rw [all_cons]
      exact ⟨(jacobi _ _ _ ab.1 ac.1 bc.1).trans (by rw [ac0,bc0]; simp),by simp⟩
    refine ⟨hb.zero _ bs.2 ?_,hc.zero _ cs.2 ?_,ab0,ac0,bc0,fc0⟩
    · simp only [all_cons,all_end,and_true]
      exact ⟨(mix_flip _ _ bs.1 ab.1).trans (LinearMap.congr_fun ab0 _),self_shift _ bs.1,
        (mix_shift _ _ bs.1 bc.1).trans (LinearMap.congr_fun bc0 _)⟩
    · simp only [all_cons,all_end,and_true]
      exact ⟨(mix_flip _ _ cs.1 ac.1).trans (LinearMap.congr_fun ac0 _),
        (mix_flip _ _ cs.1 bc.1).trans (LinearMap.congr_fun bc0 _),self_shift _ cs.1,
        (mix_flip _ _ cs.1 fc.1).trans (LinearMap.congr_fun fc0 _)⟩
  have tm (i) : p.LeftOK (Jet.br (τ (X L) i) (φ (X L) i)) ∧
      p.right (Jet.br (τ (X L) i) (φ (X L) i)) = 0 := by
    by_cases hi : i = 1
    · subst i
      refine ⟨omitted_left r h hn hz hp,omitted_right r h hn hz ?_⟩
      intro x
      exact ⟨fun i => LinearMap.congr_fun (dyadic i).2.2.1 x,
        fun i => LinearMap.congr_fun (dyadic i).2.2.2.2.2 x,
        fun i hi => LinearMap.congr_fun (empty _ ((T i).2.2 hi).2) x⟩
    exact ⟨((T i).2.2 hi).1,empty _ ((T i).2.2 hi).2⟩
  refine ⟨hp.left,(quad_all _ _ _ _).mpr ⟨dyadic,?_,?_⟩,hp.c⟩
  · intro i
    have ht := r.tame i
    rw [← first_cols h] at ht
    obtain ⟨ts,fs,_⟩ := T i
    refine ⟨ht.zero _ ts.2 ?_,ht.zero _ fs.2 ?_,fun _ => (tm i).2⟩
    · simp only [all_cons,all_end,and_true]
      exact ⟨self_shift _ ts.1,(mix_shift _ _ ts.1 (tm i).1).trans
        (LinearMap.congr_fun (tm i).2 _)⟩
    · simp only [all_cons,all_end,and_true]
      exact ⟨(mix_flip _ _ fs.1 (tm i).1).trans
        (LinearMap.congr_fun (tm i).2 _),self_shift _ fs.1⟩
  · intro i
    have hc := r.cap i
    rw [← first_cols h] at hc
    apply hc.zero _ (C i).2
    rw [all_cons]
    exact ⟨self_shift _ (C i).1,by simp⟩

theorem quartic_valid (r : RankData) (h : Realizes L) (hn : Native A L)
    {z : Z →ₗ[K] K} (hz : QuarticTop z) : ∃ v u, (Reading.mk u v z).Valid (X L) := by
  obtain ⟨v,hv⟩ := reduce r h z
  exact ⟨v,correct r h hz (solve r h hn hz hv)⟩

end UnitDistance.MixedTower.Groups.Reading
