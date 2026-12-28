import FiveTestFirst

/-! A routing network for center witnesses. Each lane is an independently
certified upper bound. A selector can only copy an entire lane, so arbitrary
switch settings preserve the upper bounds without a permutation hypothesis. -/
namespace FP.Five.Verify
open FP.Five.Order Test

def Valid (x : ℕ) := ∀ i, h (set (digit x i)) ≤ (offset x i : ℤ)

theorem zero : h (set 0) = 0 := by
  rw [show set 0 = ∅ by ext v; simp [set],empty_price]

theorem dright (x j i : ℕ) : digit (x >>> (56*j)) i = digit x (i+j) := by
  simp only [digit,← Nat.shiftRight_add,Nat.mul_add,Nat.add_comm (56*j)]

theorem dleft (x j i : ℕ) :
    digit (x <<< (56*j)) i = if j ≤ i then digit x (i-j) else 0 := by
  rw [digit_div,Nat.shiftLeft_eq, Nat.pow_mul (2:ℕ) 56]
  split
  next h =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by exact Nat.pow_pos (by decide)),
      Nat.add_sub_cancel_left,digit_div]
  next h =>
    have q : j = (j-(i+1)) + 1 + i := by omega
    rw [q,pow_add,← Nat.mul_assoc,Nat.mul_div_cancel _ (by exact Nat.pow_pos (by decide)),pow_succ,
      ← Nat.mul_assoc,Nat.mul_mod_left]

theorem shift_r {x : ℕ} (p : Valid x) (j : ℕ) : Valid (x >>> (56*j)) := by
  intro i
  simp only [offset,dright]
  exact p _

theorem shift_l {x : ℕ} (p : Valid x) (j : ℕ) : Valid (x <<< (56*j)) := by
  intro i
  simp only [offset,dleft]
  split
  · exact p _
  · simp [zero]

theorem scale {x n m : ℕ} (hx : ∀ i < n, digit x i ≤ 1) (hm : m < 2^56)
    {i : ℕ} (hi : i < n) : digit (x*m) i = digit x i * m := by
  induction m generalizing i with
  | zero => simp [digit]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Order.add (n:=n) _ hi,ih (by omega) hi]
    intro j hj
    rw [ih (by omega) hj]
    have := hx j hj
    have := Nat.mul_le_mul_right m this
    omega

theorem stripe_high {n i : ℕ} (e : n ≤ i) : digit (stripe n 1) i = 0 := by
  rw [digit_div,stripe,Nat.shiftLeft_eq,Nat.one_mul,Nat.one_mul,Nat.pow_mul]
  have h := Nat.pow_le_pow_right (show 0 < (2^56:ℕ) by decide) e
  have k : 0 < ((2:ℕ)^56)^n := by exact Nat.pow_pos (by decide)
  have t : (((2:ℕ)^56)^n-1)/(2^56-1) < (2^56)^i := by omega
  rw [Nat.div_eq_of_lt t,Nat.zero_mod]

def pick (n s x y : ℕ) :=
  y ^^^ ((y ^^^ x) &&& ((s &&& stripe n 1) * (2^56-1)))

theorem digit_lt (x i : ℕ) : digit x i < 2^56 := Nat.mod_lt _ (by decide)

theorem choice (n s x y i : ℕ) :
    digit (pick n s x y) i = digit x i ∨ digit (pick n s x y) i = digit y i := by
  have h (j : ℕ) : digit (s &&& stripe n 1) j ≤ 1 := by
    rw [Order.band]
    by_cases t : j < n
    · rw [at_stripe t (by decide)]
      exact Nat.and_le_right
    · rw [stripe_high (by omega)]
      simp
  simp only [pick,bxor,Order.band _ ((s &&& stripe n 1) * (2^56-1)),
    scale (n:=i+1) (fun j _ => h j) (show 2^56-1 < (2:ℕ)^56 by decide) (Nat.lt_succ_self i)]
  have l := h i
  have t := Nat.xor_lt_two_pow (digit_lt y i) (digit_lt x i)
  rcases (show digit (s &&& stripe n 1) i = 0 ∨ digit (s &&& stripe n 1) i = 1 by omega) with e|e
  · right; simp [e]
  · left; rw [e,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt t,
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem copy {x y : ℕ} (hx : Valid x) (hy : Valid y) (n s : ℕ) : Valid (pick n s x y) := by
  intro i
  unfold offset
  rcases choice n s x y i with e|e
  · rw [e]; exact hx i
  · rw [e]; exact hy i

end FP.Five.Verify
