import TableCountCalc
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
The bit-count certificate from ThreePop with 32,000 positions. In each of twenty residue classes the
selected bits are spaced 20 positions apart. Reduction modulo 2²⁰−1
counts them without overflow, since there are only 1,600 positions.
-/
namespace FP.Table.Count

def stride (n : ℕ) := (1048576^n - 1) / 1048575

private theorem stride_id (n : ℕ) : 1048576^n = 1 + 1048575 * stride n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have v : stride (n+1) = 1 + 1048576 * stride n := by
      apply Nat.div_eq_of_eq_mul_right (by decide)
      rw [pow_succ, ih]
      omega
    rw [v, pow_succ, ih]
    omega

private theorem stride_step (n : ℕ) : stride (n+1) = 1 + 2^20 * stride n := by
  apply Nat.div_eq_of_eq_mul_right (by decide)
  rw [pow_succ, stride_id n]
  omega

theorem lane_step (x n : ℕ) :
    x &&& stride (n+1) = x%2 + 1048576 * ((x >>> 20) &&& stride n) := by
  have lo : stride (n+1) % 2^20 = 1 := by
    rw [stride_step, Nat.add_mul_mod_self_left]; decide
  have high : stride (n+1) >>> 20 = stride n := by
    rw [stride_step, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide)]
    omega
  have e := Nat.mod_add_div (x &&& stride (n+1)) (2^20)
  rw [Nat.and_mod_two_pow, lo, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, high,
    show 1 = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)] at e
  exact e.symm

def lane (x n : ℕ) := (x &&& stride n) % 1048575
def bit (x i : ℕ) : ℕ := if x.testBit i then 1 else 0

theorem count_lane (x n : ℕ) (hn : n ≤ 1600) :
    lane x n = ∑ i ∈ Finset.range n, bit x (20*i) := by
  induction n generalizing x with
  | zero =>
    have s : stride 0 = 0 := by decide
    simp [lane, s]
  | succ n ih =>
    have eq : ∑ i ∈ Finset.range (n+1), bit x (20*i) =
        (∑ i ∈ Finset.range n, bit (x >>> 20) (20*i)) + x%2 := by
      rw [Finset.sum_range_succ']
      have step (i : ℕ) : bit x (20*(i+1)) = bit (x >>> 20) (20*i) := by
        rw [bit, bit, Nat.testBit_shiftRight, show 20*(i+1) = 20+20*i by omega]
      have last : bit x (20*0) = x%2 := by
        rw [bit, Nat.mul_zero, Nat.testBit_zero]
        split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega
      simp only [step,last]
    rw [eq, ← ih _ (by omega)]
    have bd : lane (x >>> 20) n ≤ n := by
      rw [ih _ (by omega)]
      exact (Finset.sum_le_sum (g := fun _ => 1) (fun i _ => by unfold bit; split <;> decide)).trans
        (by simp)
    unfold lane at *
    rw [lane_step]
    omega

def popWord (x : ℕ) := ((List.range 20).map fun j => lane (x >>> j) 1600).sum

theorem popWord_eq (x : ℕ) :
    popWord x = ∑ i ∈ Finset.range 32000, bit x i := by
  have split (n : ℕ) : ∑ i ∈ Finset.range (20*n), bit x i =
      ∑ j ∈ Finset.range 20, ∑ k ∈ Finset.range n, bit (x >>> j) (20*k) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih]
      simp only [Finset.sum_range_succ, Finset.sum_add_distrib, bit, Nat.testBit_shiftRight]
      simp only [Nat.add_comm (20*n)]
  rw [popWord, ← List.sum_toFinset _ List.nodup_range, show (List.range 20).toFinset = Finset.range 20 from by ext; simp,
    show 32000 = 20 * 1600 by decide, split]
  exact Finset.sum_congr rfl (fun _ _ => count_lane _ _ le_rfl)

def maskFor (n k : ℕ) : List ℕ → ℕ
| [] => if k = 0 then 2^n - 1 else 0
| a :: u =>
  (if k%2 = 1 then a else (2^n - 1) ^^^ a) &&& maskFor n (k/2) u

theorem maskFor_eq (n k : ℕ) (u : List ℕ) (i : ℕ) (hi : i < n) :
    (maskFor n k u).testBit i = decide (readBits i u = k) := by
  induction u generalizing k with
  | nil =>
    rw [maskFor,readBits]
    split
    · subst k; rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi];rfl
    · rename_i h; simp [Ne.symm h]
  | cons a u ih =>
    rw [maskFor,Nat.testBit_and,ih,readBits]
    split
    · apply Bool.eq_iff_iff.mpr
      cases h : a.testBit i <;> simp <;> omega
    · rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true hi]
      apply Bool.eq_iff_iff.mpr
      cases h : a.testBit i <;> simp <;> omega

theorem maskFor_high (n k : ℕ) (u : List ℕ) (i : ℕ) (hi : n ≤ i) :
    (maskFor n k u).testBit i = false := by
  induction u generalizing k with
  | nil =>
    rw [maskFor]
    split
    · rw [Nat.testBit_two_pow_sub_one,decide_eq_false (by omega)]
    · simp
  | cons a u ih => rw [maskFor,Nat.testBit_and,ih,Bool.and_false]

theorem pop (n k : ℕ) (u : List ℕ) (hn : n ≤ 32000) :
    popWord (maskFor n k u) =
      ∑ i ∈ Finset.range n, if readBits i u = k then 1 else 0 := by
  rw [popWord_eq]
  refine Eq.trans (Finset.sum_subset (Finset.range_mono hn) ?_).symm ?_
  · intro i _ hi
    simp only [Finset.mem_range,not_lt] at hi
    simp [bit,maskFor_high _ _ _ _ hi]
  · apply Finset.sum_congr rfl
    intro i hi
    simp only [bit,maskFor_eq _ _ _ _ (Finset.mem_range.mp hi),decide_eq_true_eq]

namespace Data
variable (d : Data)
def certifiedSum := (d.sizes.map fun k =>
  ((d.num*2)/k) * popWord (maskFor d.rows k d.tally)).sum
def contribution (i : ℕ) := (d.num*2) / readBits i d.tally

theorem sum_contributions (hn : d.rows ≤ 32000) (hs : d.sizes.Nodup)
    (hc : d.certifiedSum = 2^d.n) :
    2^d.n ≤ ∑ i : Fin d.rows, d.contribution i.val := by
  rw [←hc,certifiedSum,←List.sum_toFinset _ hs,Fin.sum_univ_eq_sum_range d.contribution]
  simp only [pop _ _ _ hn,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,contribution]
  split
  · exact le_rfl
  · exact Nat.zero_le _
end Data
end FP.Table.Count
