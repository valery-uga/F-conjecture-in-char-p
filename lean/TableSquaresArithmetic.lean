import TableSquaresCircuit
import TableCountOrder

/-! Correctness of the dense bitplane circuits for elementary squares. -/
namespace FP.Table.Sq
open FP.Table.Count

theorem repeat_bit (k n i : ℕ) : (repeatMask k n).testBit i =
    (decide (i < 2^(k+1+n)) && i.testBit k) := by
  induction n generalizing i with
  | zero =>
    rw [repeatMask,Nat.testBit_shiftLeft,Nat.shiftLeft_eq,one_mul,
      Nat.testBit_two_pow_sub_one,Nat.add_zero,pow_succ]
    by_cases h : i < 2^k
    · simp [Nat.testBit_lt_two_pow h,show ¬2^k ≤ i from by omega]
    by_cases ht : i < 2^k*2
    · have hd : i / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      simp [Nat.testBit_eq_decide_div_mod_eq,hd,ht,show i-2^k < 2^k from by omega,
        show 2^k ≤ i from by omega]
    simp [ht,show ¬i - 2^k < 2^k from by omega]
  | succ n ih =>
    rw [repeatMask,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,
      show k+1+(n+1) = (k+1+n)+1 by omega,pow_succ]
    by_cases h : i < 2^(k+1+n)
    · simp [h,show i < 2^(k+1+n)*2 by omega,show ¬2^(k+1+n) ≤ i by omega]
    have hl : 2^(k+1+n) ≤ i := by omega
    by_cases ht : i < 2^(k+1+n)*2
    · have hd : i / 2^(k+1+n) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hm := Nat.mod_add_div i (2^(k+1+n))
      rw [hd,mul_one] at hm
      have he : (i-2^(k+1+n)).testBit k = i.testBit k := by
        rw [show i - 2^(k+1+n) = i % 2^(k+1+n) by omega,Nat.testBit_mod_two_pow]
        simp [show k < k+1+n from by omega]
      simp [h,ht,hl,he,show i - 2^(k+1+n) < 2^(k+1+n) by omega]
    simp [h,ht,show ¬i - 2^(k+1+n) < 2^(k+1+n) by omega]

theorem lane_bit {w k i : ℕ} (hk : k < w) (hi : i < 2^w) :
    (lane w k).testBit i = i.testBit k := by
  rw [lane,repeat_bit,show k+1+(w-(k+1)) = w from by omega,decide_eq_true hi,Bool.true_and]

theorem full_bit {w i : ℕ} (hi : i < 2^w) : (full w).testBit i = true := by
  rw [full,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true hi]

theorem read_map (xs : List ℕ) (i j : ℕ) (f : ℕ → ℕ)
    (h : ∀ x, (f x).testBit i = x.testBit j) :
    readBits i (xs.map f) = readBits j xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,readBits,readBits,h,ih]

theorem read_shift (xs : List ℕ) (i j : ℕ) (hj : j ≤ i) :
    readBits i (shifted xs j) = readBits (i-j) xs := by
  apply read_map
  intro x
  simp [Nat.testBit_shiftLeft,hj]

theorem len_add (x y : List ℕ) (c : ℕ) (hl : x.length = y.length) :
    (add x y c).length = x.length + 1 := by
  induction x generalizing y c with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp hl.symm; rfl
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y => simp [add,ih _ _ (show x.length = y.length from by simpa using hl)]

theorem read_add (x y : List ℕ) (i c : ℕ) (hl : x.length = y.length) :
    readBits i (add x y c) = readBits i x + readBits i y + if c.testBit i then 1 else 0 := by
  induction x generalizing y c with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp hl.symm; simp [add,readBits]
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      have hh : x.length = y.length := by simpa using hl
      rw [add,readBits,readBits,readBits,ih _ _ hh]
      simp only [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem read_compare (x y : List ℕ) (i c : ℕ) (hl : x.length = y.length) :
    (compare x y c).testBit i = true ↔
      2*readBits i y < 2*readBits i x + if c.testBit i then 1 else 0 := by
  induction x generalizing y c with
  | nil => obtain rfl : y = [] := List.length_eq_zero_iff.mp hl.symm; cases h : c.testBit i <;>
             simp [compare,readBits,h]
  | cons a x ih =>
    cases y with
    | nil => simp at hl
    | cons b y =>
      have hh : x.length = y.length := by simpa using hl
      rw [compare,ih _ _ hh]; simp only [readBits]
      simp only [Count.gtBit,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem check_sound (xs : List ℕ) (w i j : ℕ) (hs : check xs w i j = 0)
    (hi : i < w) (hj : j < w) (x : ℕ) (hx : x < 2^w) (hxi : x.testBit i)
    (hxj : x.testBit j) (hl : 2^i+2^j ≤ x) :
    readBits x xs + readBits (x-(2^i+2^j)) xs ≤ readBits (x-2^i) xs + readBits (x-2^j) xs := by
  have hn := congrArg (fun a => Nat.testBit a x) hs
  change (check xs w i j).testBit x = (0 : ℕ).testBit x at hn
  have eq (k : ℕ) : (shifted xs k).length = xs.length := List.length_map _
  simp only [check,Nat.testBit_and,lane_bit hi hx,lane_bit hj hx,hxi,hxj,Bool.and_true,
    Nat.zero_testBit] at hn
  have len : (add xs (shifted xs (2^i+2^j)) 0).length =
      (add (shifted xs (2^i)) (shifted xs (2^j)) 0).length := by
    rw [len_add _ _ _ (eq _).symm,len_add _ _ _ ((eq _).trans (eq _).symm),eq]
  have h := mt (read_compare _ _ x 0 len).mpr (show ¬_ from by rw [hn];decide)
  rw [read_add _ _ _ _ (eq _).symm,read_add _ _ _ _ ((eq _).trans (eq _).symm),
    read_shift _ _ _ hl,read_shift _ x (2^i) ((Nat.le_add_right _ _).trans hl),
    read_shift _ x (2^j) ((Nat.le_add_left _ _).trans hl)] at h
  simp only [Nat.zero_testBit,Bool.false_eq_true,↓reduceIte] at h
  omega
end FP.Table.Sq
