import Seven

/-!
Packed natural number arithmetic for a kernel check of the characteristic
seven table. Each lane has ten bits. The proofs below justify separation of
the lanes, including the absence of carries, in each use of these operations.
-/
namespace FP.Seven.Packed
open Finset

def digit (x i : ℕ) := (x >>> (10*i)) % 1024
def unit (n : ℕ) := (1 <<< (10*n)) / 1023
def fill (n c : ℕ) := c * unit n

theorem unit_pow (n : ℕ) : 1 + 1023 * unit n = 1024^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have he : unit (n+1) = 1 + 1024 * unit n := by
      change (1 <<< (10 * (n+1))) / 1023 = _
      rw [Nat.shiftLeft_eq, one_mul, Nat.pow_mul, show 2^10 = 1024 by decide, pow_succ, ← ih]
      omega
    rw [pow_succ, ← ih, he]
    omega

theorem unit_succ (n : ℕ) : unit (n+1) = 1 + 1024*unit n := by
  have h := unit_pow (n+1)
  rw [pow_succ,←unit_pow n] at h
  omega

theorem digit_eq (x i : ℕ) : digit x i = (x/1024^i)%1024 := by
  rw [digit,Nat.shiftRight_eq_div_pow,Nat.pow_mul]

theorem digit_fill {n i c} (hi : i < n) (hc : c < 1024) : digit (fill n c) i = c := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_eq,fill,unit_succ,pow_zero,Nat.div_one,mul_add,mul_one,
        mul_left_comm c 1024 (unit n), Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [digit_eq,fill,unit_succ,mul_add,mul_one,mul_left_comm c 1024 (unit n),
        pow_succ',← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide : 0 < 1024),
        Nat.div_eq_of_lt hc, zero_add]
      exact (digit_eq _ _).symm.trans (ih (by omega : i < n))

theorem shift_and (x y k : ℕ) : (x &&& y) >>> k = (x >>> k) &&& (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_and]

theorem shift_or (x y k : ℕ) : (x ||| y) >>> k = (x >>> k) ||| (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_or]

theorem shift_xor (x y k : ℕ) : (x ^^^ y) >>> k = (x >>> k) ^^^ (y >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

theorem digit_and (x y i : ℕ) : digit (x &&& y) i = digit x i &&& digit y i := by
  simp only [digit,shift_and,show (1024:ℕ) = 2^10 by decide,Nat.and_mod_two_pow]

theorem digit_or (x y i : ℕ) : digit (x ||| y) i = digit x i ||| digit y i := by
  simp only [digit,shift_or,show (1024:ℕ) = 2^10 by decide,Nat.or_mod_two_pow]

theorem digit_xor (x y i : ℕ) : digit (x ^^^ y) i = digit x i ^^^ digit y i := by
  simp only [digit,shift_xor,show (1024:ℕ) = 2^10 by decide,Nat.xor_mod_two_pow]

theorem digit_add {x y n : ℕ} (h : ∀ j, j < n → digit x j + digit y j < 1024)
    {i : ℕ} (hi : i < n) : digit (x+y) i = digit x i + digit y i := by
  have no_carry (j : ℕ) (hj : j < n) :
      (x + y) / 1024^j = x / 1024^j + y / 1024^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hb := h j (by omega)
      simp only [digit_eq] at hb
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega), Nat.add_div (by decide : 0 < 1024),
          if_neg (not_le_of_gt hb), add_zero, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [digit_eq, no_carry _ hi, Nat.add_mod]
  rw [← digit_eq, ← digit_eq]
  exact Nat.mod_eq_of_lt (h i hi)

theorem digit_smul {x r n : ℕ} (h : ∀ j, j < n → r * digit x j < 1024)
    {i : ℕ} (hi : i < n) : digit (r*x) i = r * digit x i := by
  induction r generalizing i with
  | zero => simp [digit]
  | succ r ih =>
    have hr : ∀ j, j < n → r * digit x j < 1024 := by
      intro j hj
      have := h j hj
      rw [Nat.succ_mul] at this
      omega
    have hd (k : ℕ) (hk : k < n) : digit (r*x) k = r * digit x k := by
      exact ih hr hk
    rw [Nat.succ_mul,Nat.succ_mul,digit_add (n:=n) _ hi,hd i hi]
    intro j hj
    rw [hd j hj, ← Nat.succ_mul]
    exact h j hj

def ge (n x y : ℕ) :=
  ((x + (y ^^^ fill n 511) + fill n 1) >>> 9) &&& fill n 1
def mx (n x y : ℕ) :=
  let s := 511 * ge n x y
  (x &&& s) ||| (y &&& (s ^^^ fill n 511))

theorem xor_511 (x : ℕ) (hx : x ≤ 511) : x ^^^ 511 = 511 - x := by
  have t : ∀ a : Fin 512, a.val ^^^ 511 = 511 - a.val := by decide +kernel
  exact t ⟨x,by omega⟩

theorem and_511 (x : ℕ) (hx : x ≤ 511) : x &&& 511 = x :=
  (Nat.and_two_pow_sub_one_eq_mod x 9).trans (Nat.mod_eq_of_lt (by change x < 512; omega))

theorem high_bit (x i : ℕ) : digit (x >>> 9) i &&& 1 = digit x i / 512 := by
  rw [digit,digit,←Nat.shiftRight_add,Nat.add_comm 9, Nat.shiftRight_add]
  generalize x >>> (10*i) = y
  rw [Nat.and_two_pow_sub_one_eq_mod _ 1,Nat.shiftRight_eq_div_pow]
  change y / 512 % 1024 % 2 = y % 1024 / 512
  omega

theorem digit_ge {n x y : ℕ} (hx : ∀ j < n, digit x j ≤ 511) (hy : ∀ j < n, digit y j ≤ 511)
    {i : ℕ} (hi : i < n) : digit (ge n x y) i = if digit y i ≤ digit x i then 1 else 0 := by
  have comp (j : ℕ) (hj : j < n) :
      digit (y ^^^ fill n 511) j = 511 - digit y j := by
    rw [digit_xor,digit_fill hj (by decide),xor_511 _ (hy j hj)]
  have tot (j : ℕ) (hj : j < n) :
      digit (x + (y ^^^ fill n 511)) j = digit x j + (511 - digit y j) := by
    rw [digit_add (n:=n) _ hj,comp j hj]
    intro k hk
    rw [comp k hk]
    have := hx k hk
    omega
  unfold ge
  rw [digit_and,digit_fill hi (by decide), high_bit,digit_add (n:=n) _ hi, tot i hi,
      digit_fill hi (by decide)]
  · have := hy i hi
    have := hx i hi
    split <;> omega
  · intro k hk
    rw [tot k hk,digit_fill hk (by decide)]
    have := hx k hk
    omega

theorem digit_mx {n x y : ℕ} (hx : ∀ j < n, digit x j ≤ 511) (hy : ∀ j < n, digit y j ≤ 511)
    {i : ℕ} (hi : i < n) : digit (mx n x y) i = max (digit x i) (digit y i) := by
  have hs : ∀ j < n, 511 * digit (ge n x y) j < 1024 := by
    intro j hj
    rw [digit_ge hx hy hj]
    split <;> decide
  simp only [mx,digit_or,digit_and,digit_xor,digit_smul hs hi,
      digit_fill hi (by decide : 511 < 1024),digit_ge hx hy hi]
  split
  · rename_i h
    rw [max_eq_left h]
    simp [and_511 _ (hx i hi)]
  · rename_i h
    rw [max_eq_right (le_of_not_ge h)]
    simp [and_511 _ (hy i hi)]

def Has (n x : ℕ) (f : ℕ → ℕ) := ∀ i < n, digit x i = f i

theorem Has.congr {n x : ℕ} {f g : ℕ → ℕ} (h : Has n x f)
    (he : ∀ i < n, f i = g i) : Has n x g :=
  fun i hi => (h i hi).trans (he i hi)

theorem filled (n : ℕ) {c : ℕ} (hc : c < 1024) : Has n (fill n c) (fun _ => c) :=
  fun _ hi => digit_fill hi hc

theorem Has.add {n x y : ℕ} {f g : ℕ → ℕ} (hx : Has n x f) (hy : Has n y g)
    (h : ∀ i < n, f i + g i < 1024) : Has n (x+y) (fun i => f i + g i) := by
  intro i hi
  rw [digit_add (n:=n) _ hi, hx i hi, hy i hi]
  intro k hk
  rw [hx k hk,hy k hk]
  exact h k hk

theorem Has.mul {n x : ℕ} {f : ℕ → ℕ} (hx : Has n x f) (r : ℕ)
    (h : ∀ i < n, r * f i < 1024) : Has n (r*x) (fun i => r * f i) := by
  intro i hi
  rw [digit_smul (n:=n) _ hi,hx i hi]
  intro k hk
  rw [hx k hk]
  exact h k hk

theorem Has.max {n x y : ℕ} {f g : ℕ → ℕ} (hx : Has n x f) (hy : Has n y g)
    (hf : ∀ i < n, f i ≤ 511) (hg : ∀ i < n, g i ≤ 511) :
    Has n (mx n x y) (fun i => max (f i) (g i)) := by
  intro i hi
  rw [digit_mx _ _ hi,hx i hi,hy i hi]
  · intro k hk; rw [hx k hk]; exact hf k hk
  · intro k hk; rw [hy k hk]; exact hg k hk

end FP.Seven.Packed
