module

public import UnitDistance.MixedTower.Groups.Packing

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-!
# Parallel contraction along a consecutive block of tensor indices

One packed computation checks a linear functional on every translate
of one initial tensor. The operation `fold` sums along an index with
the given stride, retaining all other coordinates simultaneously.
-/

namespace UnitDistance.MixedTower.Groups.Binary
open Octic.Short

def stride (d x : ℕ) : List Letters → ℕ
  | [] => 0
  | i::s => (x >>> (d*i.val)) ^^^ stride d x s

def fold (d x : ℕ) := stride d x (List.finRange 11)

theorem bit_stride (d x k : ℕ) (s : List Letters) (hs : s.Nodup) :
    bit (stride d x s) k = ∑ i ∈ s.toFinset, bit x (k + d*i.val) := by
  induction s with
  | nil => simp [stride]
  | cons i s ih =>
    obtain ⟨hi,hs⟩ := List.nodup_cons.mp hs
    rw [stride,bit_xor,bit_shift,ih hs,List.toFinset_cons,Finset.sum_insert (by simpa),
      Nat.add_comm (d*i.val)]

theorem bit_fold (d x k : ℕ) :
    bit (fold d x) k = ∑ i : Letters, bit x (k + d*i.val) := by
  rw [fold,bit_stride _ _ _ _ (List.nodup_finRange _)]
  have h : (List.finRange 11).toFinset = Finset.univ := by ext; simp
  rw [h]

def fold2 (d x : ℕ) := fold d (fold (d*11) x)
def fold3 (d x : ℕ) := fold d (fold (d*11) (fold (d*121) x))
def fold4 (d x : ℕ) := fold d (fold (d*11) (fold (d*121) (fold (d*1331) x)))

theorem bit_fold2 (d x k : ℕ) :
    bit (fold2 d x) k =
      ∑ i : Letters, ∑ j : Letters, bit x (k + d * (i.val + 11*j.val)) := by
  simp only [fold2,bit_fold,mul_add,← mul_assoc,add_assoc]

theorem bit_fold3 (d x k : ℕ) :
    bit (fold3 d x) k =
      ∑ i : Letters, ∑ j : Letters, ∑ l : Letters,
        bit x (k + d * (i.val + 11*j.val + 121*l.val)) := by
  simp only [fold3,bit_fold,mul_add,← mul_assoc,add_assoc]

theorem bit_fold4 (d x k : ℕ) :
    bit (fold4 d x) k =
      ∑ i : Letters, ∑ j : Letters, ∑ l : Letters, ∑ r : Letters,
        bit x (k + d * (i.val + 11*j.val + 121*l.val + 1331*r.val)) := by
  simp only [fold4,bit_fold,mul_add,← mul_assoc,add_assoc]

def ones (n : ℕ) : ℕ := 2^n-1

theorem bit_ones {i n : ℕ} (h : i < n) : bit (ones n) i = 1 := by
  simp [bit,ones,Nat.testBit_two_pow_sub_one,h]

def broadcast (m d n x : ℕ) := ten (m*d) n (ten m d (ones m) x) (ones n)
def lowMask (m d n : ℕ) := ten (m*d) n (ones m) (ones n)

theorem bit_broadcast (m d n x i j k : ℕ) (hi : i < m) (hj : j < d) (hk : k < n) :
    bit (broadcast m d n x) (i+m*d*k + m*j) = bit x j := by
  have h : i + m*j < m*d := by
    have := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at this
    omega
  rw [broadcast,add_right_comm,bit_ten _ _ _ _ _ _ h hk,bit_ten _ _ _ _ _ _ hi hj,
    bit_ones hi,bit_ones hk,one_mul,mul_one]

theorem bit_lowMask (m d n i k : ℕ) (hi : i < m) (hd : 0 < d) (hk : k < n) :
    bit (lowMask m d n) (i + m*d*k) = 1 := by
  have h : i < m*d := hi.trans_le (Nat.le_mul_of_pos_right m hd)
  rw [lowMask,bit_ten _ _ _ _ _ _ h hk,bit_ones hi,bit_ones hk,one_mul]

def zero2 (m n z q : ℕ) : Bool :=
  (fold2 m (z &&& broadcast m 121 n q) &&& lowMask m 121 n) == 0

def zero3 (m n z q : ℕ) : Bool :=
  (fold3 m (z &&& broadcast m 1331 n q) &&& lowMask m 1331 n) == 0

theorem zero2_spec {m n z q : ℕ} (h : zero2 m n z q) (i k : ℕ) (hi : i < m) (hk : k < n) :
    (∑ u : Letters, ∑ v : Letters,
      bit z (i+m*121*k + m*(u.val+11*v.val)) * bit q (u.val+11*v.val)) = 0 := by
  have e := congrArg (fun x => bit x (i+m*121*k)) (beq_iff_eq.mp h)
  rw [bit_and,bit_lowMask _ _ _ _ _ hi (by decide) hk,mul_one,bit_zero,bit_fold2] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [bit_and,bit_broadcast _ _ _ _ _ _ _ hi (by omega) hk]

theorem zero3_spec {m n z q : ℕ} (h : zero3 m n z q) (i k : ℕ) (hi : i < m) (hk : k < n) :
    (∑ u : Letters, ∑ v : Letters, ∑ w : Letters,
      bit z (i+m*1331*k + m*(u.val+11*v.val+121*w.val)) *
        bit q (u.val+11*v.val+121*w.val)) = 0 := by
  have e := congrArg (fun x => bit x (i+m*1331*k)) (beq_iff_eq.mp h)
  rw [bit_and,bit_lowMask _ _ _ _ _ hi (by decide) hk,mul_one,bit_zero,bit_fold3] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun w _ => ?_
  rw [bit_and,bit_broadcast _ _ _ _ _ _ _ hi (by omega) hk]

end UnitDistance.MixedTower.Groups.Binary
