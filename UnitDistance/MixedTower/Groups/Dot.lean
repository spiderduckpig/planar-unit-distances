module

public import UnitDistance.MixedTower.Groups.Stride
public import UnitDistance.MixedTower.Groups.PackedRows

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Binary dual tensors and their semantic contraction laws
-/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Binary
open Octic.Short

def dot1 (z : ℕ) : V →ₗ[K] K where
  toFun x := ∑ i : Letters, 
    bit z (i.val) * x i
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
    mul_left_comm]

def pair1 (z x : ℕ) : K := bit (fold 1 (z &&& x)) 0

theorem dot1_read (z x : ℕ) : dot1 z (vec x) = pair1 z x := by
  simp only [dot1,LinearMap.coe_mk,AddHom.coe_mk,vec,pair1,bit_fold,
    bit_and,zero_add,one_mul]

def dot2 (z : ℕ) : U →ₗ[K] K where
  toFun x := ∑ i : Letters, ∑ j : Letters, 
    bit z (i.val+11*j.val) * x i j
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
    mul_left_comm]

def pair2 (z x : ℕ) : K := bit (fold2 1 (z &&& x)) 0

theorem dot2_read (z x : ℕ) : dot2 z (mat x) = pair2 z x := by
  simp only [dot2,LinearMap.coe_mk,AddHom.coe_mk,mat,pair2,bit_fold2,
    bit_and,zero_add,one_mul]

def dot3 (z : ℕ) : W →ₗ[K] K where
  toFun x := ∑ i : Letters, ∑ j : Letters, ∑ k : Letters, 
    bit z (i.val+11*j.val+121*k.val) * x i j k
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
    mul_left_comm]

def pair3 (z x : ℕ) : K := bit (fold3 1 (z &&& x)) 0

theorem dot3_read (z x : ℕ) : dot3 z (cube x) = pair3 z x := by
  simp only [dot3,LinearMap.coe_mk,AddHom.coe_mk,cube,pair3,bit_fold3,
    bit_and,zero_add,one_mul]

def dot4 (z : ℕ) : Z →ₗ[K] K where
  toFun x := ∑ i : Letters, ∑ j : Letters, ∑ k : Letters, ∑ l : Letters, 
    bit z (i.val+11*j.val+121*k.val+1331*l.val) * x i j k l
  map_add' _ _ := by simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,
    mul_left_comm]

def pair4 (z x : ℕ) : K := bit (fold4 1 (z &&& x)) 0

theorem dot4_read (z x : ℕ) : dot4 z (quart x) = pair4 z x := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,quart,pair4,bit_fold4,
    bit_and,zero_add,one_mul]

private theorem tail2 (F : Letters → Letters → Letters → K)
    (h : ∀ k, (∑ i, ∑ j, F i j k) = 0) : (∑ i, ∑ j, ∑ k, F i j k) = 0 := by
  have e (i) : (∑ j, ∑ k, F i j k) = ∑ k, ∑ j, F i j k := Finset.sum_comm
  simp_rw [e]
  rw [Finset.sum_comm]
  simp [h]

private theorem tail3 (F : Letters → Letters → Letters → Letters → K)
    (h : ∀ l, (∑ i, ∑ j, ∑ k, F i j k l) = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = 0 := by
  have e (i j) : (∑ k, ∑ l, F i j k l) = ∑ l, ∑ k, F i j k l := Finset.sum_comm
  simp_rw [e]
  exact tail2 (fun i j l => ∑ k, F i j k l) h

private theorem tail22 (F : Letters → Letters → Letters → Letters → K)
    (h : ∀ k l, (∑ i, ∑ j, F i j k l) = 0) :
    (∑ i, ∑ j, ∑ k, ∑ l, F i j k l) = 0 :=
  tail3 F (fun l => tail2 (fun i j k => F i j k l) (fun k => h k l))

theorem left3 {z q : ℕ} (h : zero2 11 1 z q)
    (x : V) : dot3 z (t12 x (mat q)) = 0 := by
  simp only [dot3,LinearMap.coe_mk,AddHom.coe_mk,t12,mat]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz := zero2_spec h i.val 0 (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x i) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf

theorem right3 {z q : ℕ} (h : zero2 1 11 z q)
    (x : V) : dot3 z (t21 (mat q) x) = 0 := by
  simp only [dot3,LinearMap.coe_mk,AddHom.coe_mk,t21,mat]
  refine tail2 _ fun k => ?_
  have hz := zero2_spec h 0 k.val (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x k) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf

theorem left4 {z q : ℕ} (h : zero3 11 1 z q)
    (x : V) : dot4 z (t13 x (cube q)) = 0 := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,t13,cube]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hz := zero3_spec h i.val 0 (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x i) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring_nf

theorem right4 {z q : ℕ} (h : zero3 1 11 z q)
    (x : V) : dot4 z (t31 (cube q) x) = 0 := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,t31,cube]
  refine tail3 _ fun l => ?_
  have hz := zero3_spec h 0 l.val (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x l) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf

theorem ll {z q : ℕ} (h : zero2 121 1 z q)
    (x : U) : dot4 z (t22 x (mat q)) = 0 := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,t22,mat]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  have hz := zero2_spec h (i.val+11*j.val) 0 (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x i j) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring_nf

theorem rr {z q : ℕ} (h : zero2 1 121 z q)
    (x : U) : dot4 z (t22 (mat q) x) = 0 := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,t22,mat]
  refine tail22 _ fun k l => ?_
  have hz := zero2_spec h 0 (k.val+11*l.val) (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x k l) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  ring_nf

theorem lr {z q : ℕ} (h : zero2 11 11 z q)
    (x y : V) : dot4 z (t31 (t12 x (mat q)) y) = 0 := by
  simp only [dot4,LinearMap.coe_mk,AddHom.coe_mk,t31,t12,mat]
  refine Finset.sum_eq_zero fun i _ => ?_
  refine tail2 _ fun l => ?_
  have hz := zero2_spec h i.val l.val (by omega) (by omega)
  refine Eq.trans ?_ (show 0 * (x i * y l) = (0:K) from zero_mul _)
  rw [← hz]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring_nf

end UnitDistance.MixedTower.Groups.Binary
