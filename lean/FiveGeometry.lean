import FiveGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FP.Five
open Centers Finset

set_option maxHeartbeats 6000000

def deleted := [0,2,4,6,8,10,12,27,36,41,43,50]
def full := 2^40-1
def reverse (x : ℕ) := x ^^^ full
def blockMask (b : L) := (blocksWord >>> (40*b.val)) % 2^40
def block (b : L) := set (blockMask b)
def target (b : L) : ℤ := ((targetsWord >>> (14*b.val)) % 2^14 : ℕ)
def partner (x : ℕ) := x ^^^ 1
def zeroPair (z : Fin 26) : Set V := {v | label v / 2 = z.val}

def norm (x y : ℕ) :=
  let a := x%5 + 5 - y%5
  let b := x/5 + 5 - y/5
  (a*a + 3*b*b) % 5

def positiveSign (z j : ℕ) :=
  z == 25 || j == 25 || norm z j == 1 || norm z j == 4

def incident (b : L) (v : V) :=
  let z := b.val/2
  let j := label v/2
  (z != j) && (positiveSign z j == (label v % 2 == b.val % 2))

theorem numbering : (∀ v, label v < 52 ∧ label v ∉ deleted ∧
    (single v = true ↔ partner (label v) ∈ deleted)) ∧
    (∀ v w, v.val < w.val → label v < label w) ∧
    (∀ x : L, x.val ∉ deleted → ∃ v, label v = x.val) := by decide +kernel

theorem block_test : ∀ b v, (blockMask b).testBit v.val = incident b v := by decide +kernel

theorem actual_block (b : L) (v : V) : v ∈ block b ↔ incident b v := by
  change (blockMask b).testBit v.val = true ↔ _
  rw [block_test]

def rawWeight (x : ℕ) : ℤ := ∑ v : V, if x.testBit v.val then weightAt v else 0

theorem raw_eq (x : ℕ) : wt (set x) = rawWeight x := by
  unfold wt weight rawWeight
  apply sum_congr rfl
  intro v _
  split <;> rename_i t
  · exact (if_pos t).symm
  · exact (if_neg t).symm

theorem total_raw : rawWeight full = 56212 := by decide +kernel

theorem full_test : ∀ v : V, full.testBit v.val = true := by decide +kernel

theorem set_full : set full = Set.univ := by
  ext v
  exact iff_of_true (full_test v) (Set.mem_univ v)

theorem total : wt Set.univ = 56212 := by rw [← set_full,raw_eq,total_raw]

theorem reverse_set (x : ℕ) : set (reverse x) = (set x)ᶜ := by
  ext v
  change (x ^^^ full).testBit v.val = true ↔ ¬x.testBit v.val = true
  rw [Nat.testBit_xor,full_test]
  cases x.testBit v.val <;> decide

theorem light_blocks : ∀ b, target b ≤ 14053 ∧
    14053 < rawWeight (blockMask b) ∧ 14053 < rawWeight (reverse (blockMask b)) := by
  decide +kernel

theorem block_count : ∀ v : V, (∑ b : L, if incident b v then (1:ℕ) else 0) = 25 := by
  decide +kernel

theorem pair_prices : ∀ z : Fin 26,
    (∑ v : V, if label v / 2 = z.val then weightAt v else 0) = 2162 := by decide +kernel

theorem pair_weight (z : Fin 26) : wt (zeroPair z) = 2162 := by
  unfold wt weight
  refine Eq.trans ?_ (pair_prices z)
  apply sum_congr rfl
  intro v _
  split <;> rename_i t
  · exact (if_pos t).symm
  · exact (if_neg t).symm

def crossCheck (b c : L) :=
  (blockMask b &&& blockMask c) != 0 &&
  (blockMask b &&& reverse (blockMask c)) != 0 &&
  (reverse (blockMask b) &&& blockMask c) != 0 &&
  (reverse (blockMask b) &&& reverse (blockMask c)) != 0

theorem crossing : ∀ b c : L, b.val/2 ≠ c.val/2 → crossCheck b c := by decide +kernel

theorem counts : (∑ b : L, target b) = 730660 ∧
    (∑ v : V, weightAt v * if single v then 13 else 25) = 1093972 ∧
    (∑ z : Fin 26, if 2*z.val ∉ deleted ∧ 2*z.val+1 ∉ deleted then (1:ℤ) else 0) = 14 := by
  decide +kernel

end FP.Five
