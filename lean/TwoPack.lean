import TwoBase
import Mathlib.Tactic.NormNum
namespace FP.Two
open Centers Seven.Packed Finset
open scoped Classical

def one (n : ℕ) := unit n
def allBits (n : ℕ) (x : Row) := ∑ v, (x v &&& unit n)

theorem unit_digit {j n} (hj : j < n) : digit (unit n) j = 1 := by
  simpa [fill] using digit_fill hj (show 1 < 1024 by decide)

theorem digit_bit (v : ℕ) {j n} (hj : j < n) :
    digit (v &&& unit n) j = if read v j then 1 else 0 := by
  rw [digit_and,unit_digit hj, Nat.and_two_pow_sub_one_eq_mod _ 1]
  change digit v j % 2 = _
  split <;> rename_i h <;> rw [bit_iff] at h <;> omega

theorem partial_bits (n : ℕ) (x : Row) (s : Finset V) {j} (hj : j < n) :
    (digit (∑ v ∈ s, (x v &&& unit n)) j : ℤ) =
      ∑ v ∈ s, if v ∈ col x j then 1 else 0 := by
  induction s using Finset.induction_on generalizing j with
  | empty => simp [digit]
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,digit_add (n:=n) _ hj, Nat.cast_add,ih hj,digit_bit _ hj]
    · by_cases he : read (x a) j <;> simp [col,he]
    intro k hk
    have lt : (∑ v ∈ s, (if v ∈ col x k then 1 else 0 : ℤ)) ≤ 33 := by
      have t : s.card ≤ 33 := (card_le_univ s).trans_eq (Fintype.card_fin 33)
      calc
        _ ≤ ∑ _v ∈ s, (1:ℤ) := sum_le_sum (by intro i _; split <;> decide)
        _ ≤ 33 := by simp; omega
    rw [← ih hk] at lt
    rw [digit_bit _ hk]
    split <;> omega

theorem bits (n : ℕ) (x : Row) {j} (hj : j < n) :
    (digit (allBits n x) j : ℤ) = weight (fun _ => 1) (col x j) :=
  partial_bits n x univ hj

theorem wt_le (X : Set V) : weight (fun _ => 1) X ≤ 33 := by
  unfold weight
  calc
    _ ≤ ∑ _i : V, (1 : ℤ) := sum_le_sum (by intro i _;split <;> norm_num)
    _ = _ := by simp [V]

theorem bits_le (n : ℕ) (x : Row) {j} (hj : j < n) :
    digit (allBits n x) j ≤ 33 := by
  have := (bits n x hj).trans_le (wt_le _)
  omega

def xorRow (x y : Row) : Row := fun v => x v ^^^ y v
def meet (x y : Row) : Row := fun v => x v &&& y v
def minus (x y : Row) : Row := fun v => x v ^^^ (x v &&& y v)
def neg (n : ℕ) (x : Row) : Row := fun v => x v ^^^ unit n
def repeatCol (n : ℕ) (x : Row) (a : ℕ) : Row :=
  fun v => if read (x v) a then unit n else 0

theorem xor_eq (x y : Row) (i : ℕ) : col (xorRow x y) i = diff (col x i) (col y i) := by
  ext v
  simp [col,xorRow,read,diff]
  cases (x v).testBit (10*i) <;> cases (y v).testBit (10*i) <;> decide

theorem meet_eq (x y : Row) (i : ℕ) : col (meet x y) i = col x i ∩ col y i := by
  ext v
  simp [col,meet,read]

theorem minus_eq (x y : Row) (i : ℕ) : col (minus x y) i = col x i \ col y i := by
  ext v
  simp [col,minus,read]

theorem neg_eq {n i} (x : Row) (hi : i < n) : col (neg n x) i = (col x i)ᶜ := by
  ext v
  have h := (unit_read _ _).mpr hi
  simp only [col,Set.mem_ofPred_eq,Set.mem_compl_iff,neg,read,Nat.testBit_xor] at *
  rw [h]
  cases (x v).testBit (10*i) <;> decide

theorem repeat_eq {n i} (x : Row) (a : ℕ) (hi : i < n) :
    col (repeatCol n x a) i = col x a := by
  ext v
  have h := (unit_read _ _).mpr hi
  simp only [col,Set.mem_ofPred_eq,repeatCol]
  split
  · simp_all
  · simp_all [read]
end FP.Two
