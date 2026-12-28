import FiveTable
import Mathlib.Data.Nat.Bitwise

/-! A packed kernel check of all 480069 adjacent radius comparisons.
The ordering is used to stop the ordered triple scan after rᵢ + 2rⱼ ≥ 52c.
The record reader also checks order, but this proof uses the literal data. -/
namespace FP.Five.Order

def digit (x j : ℕ) := (x >>> (56*j)) % 2^56
def stripe (n v : ℕ) := v * (((1 <<< (56*n))-1)/(2^56-1))

theorem stripe_succ (n v : ℕ) : stripe (n+1) v = v + 2^56 * stripe n v := by
  unfold stripe
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,Nat.pow_mul,Nat.pow_mul,pow_succ']
  have h : 0 < (2^56:ℕ)^n := Nat.pow_pos (by decide)
  have e : (((2^56:ℕ)*(2^56)^n - 1) / (2^56-1)) =
      1 + 2^56 * (((2^56:ℕ)^n - 1) / (2^56-1)) := by
    have z : ((2^56 : ℕ)^n - 1) % (2^56 - 1) = 0 := by
      induction n with
      | zero => decide
      | succ n ih =>
        rw [pow_succ']
        have t : 0 < (2^56:ℕ)^n := Nat.pow_pos (by decide)
        omega
    omega
  rw [e,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

theorem digit_div (x j : ℕ) : digit x j = (x/(2^56)^j) % 2^56 := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem at_stripe {n j v : ℕ} (hj : j < n) (small : v < 2^56) : digit (stripe n v) j = v := by
  induction j generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_div,stripe_succ,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_div,stripe_succ,pow_succ' (2^56:ℕ) j,← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide : 0 < 2^56),Nat.div_eq_of_lt small,zero_add]
      exact (digit_div _ _).symm.trans (ih (by omega : j<n))

theorem add {x y n : ℕ} (h : ∀ j < n, digit x j + digit y j < 2^56)
    {i : ℕ} (hi : i < n) : digit (x+y) i = digit x i + digit y i := by
  have no_carry (j : ℕ) (hj : j < n) :
      (x+y)/(2^56)^j = x/(2^56)^j + y/(2^56)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hb := h j (by omega)
      simp only [digit_div] at hb
      rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),Nat.add_div (by decide : 0 < 2^56),
          if_neg (not_le_of_gt hb),add_zero,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]
  rw [digit_div,no_carry _ hi,Nat.add_mod,←digit_div,←digit_div]
  exact Nat.mod_eq_of_lt (h i hi)

theorem band (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  simp only [digit,Nat.shiftRight_eq_div_pow]

theorem bxor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
  simp only [digit,Nat.shiftRight_eq_div_pow]

theorem ones {x : ℕ} (h : x < 2^16) : x ^^^ 65535 = 65535 - x := by
  have e : 65535 - x = 2^16 - (x+1) := by omega
  rw [e,show (65535:ℕ) = 2^16 - 1 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow_sub_succ h]
  by_cases a : i<16
  · simp [a]
  · have p := h.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (not_lt.mp a))
    simp [a,Nat.testBit_lt_two_pow p]

def field (x n : ℕ) := (x >>> 40) &&& stripe n 65535
def offset (x i : ℕ) := digit x i >>> 40

theorem offset_lt (x i : ℕ) : offset x i < 2^16 := by
  unfold offset digit
  rw [Nat.shiftRight_eq_div_pow]
  omega

theorem at_field (x : ℕ) {i n : ℕ} (hi : i < n) : digit (field x n) i = offset x i := by
  rw [field,band,at_stripe hi (by decide),show (65535:ℕ) = 2^16-1 by decide,
    Nat.and_two_pow_sub_one_eq_mod]
  unfold offset digit
  rw [← Nat.shiftRight_add,Nat.add_comm 40,Nat.shiftRight_add,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  omega

def ordered (x n : ℕ) :=
  let r := field x n
  (((r >>> 56) + (r ^^^ stripe n 65535) + stripe n 1) &&& (stripe (n-1) 65536))
    = stripe (n-1) 65536

instance (x n : ℕ) : Decidable (ordered x n) := by unfold ordered; infer_instance

theorem sound {x n : ℕ} (h : ordered x n) {i : ℕ} (hi : i+1<n) :
    offset x i ≤ offset x (i+1) := by
  let r := field x n
  have next (j : ℕ) (hj : j<n-1) : digit (r >>> 56) j = offset x (j+1) := by
    rw [← at_field x (n:=n) (by omega : j+1<n)]
    simp only [digit,← Nat.shiftRight_add,Nat.mul_add,Nat.mul_one,Nat.add_comm,r]
  have prev (j : ℕ) (hj : j<n-1) : digit (r ^^^ stripe n 65535) j = 65535 - offset x j := by
    rw [bxor,at_stripe (by omega) (by decide), show digit r j = offset x j from at_field x (by omega),
      ones (offset_lt _ _)]
  have a (j : ℕ) (hj : j<n-1) :
      digit ((r >>> 56) + (r ^^^ stripe n 65535)) j = offset x (j+1) + (65535-offset x j) := by
    rw [add (n:=n-1) _ hj,next j hj,prev j hj]
    intro k hk
    rw [next k hk,prev k hk]
    have := offset_lt x (k+1)
    omega
  have b : i<n-1 := by omega
  have t := congrArg (fun z => digit z i) h
  change digit (((r >>> 56) + (r ^^^ stripe n 65535) + stripe n 1) &&&
    stripe (n-1) 65536) i = digit (stripe (n-1) 65536) i at t
  rw [band,at_stripe b (by decide),add (n:=n-1) _ b,a i b,at_stripe (by omega) (by decide)] at t
  · have lo := offset_lt x i
    by_contra! u
    have small : offset x (i+1) + (65535-offset x i) + 1 < 2^16 := by omega
    have := Nat.and_lt_two_pow (65536:ℕ) small
    rw [Nat.and_comm,t] at this
    omega
  intro j hj
  rw [a j hj,at_stripe (by omega) (by decide)]
  have := offset_lt x (j+1)
  omega

end FP.Five.Order
