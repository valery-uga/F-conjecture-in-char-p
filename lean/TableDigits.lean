import OddRead
import SevenPacked
/-! Read both correction tables and both C++ strings. The kernel compares
their packed ASCII bytes and proves all digit constraints at once. -/
namespace FP.Table.Digits
open Seven.Packed
set_option maxHeartbeats 12000000

def txt11 : ℕ × ℕ := oddDigits "q11.txt"
def txt13 : ℕ × ℕ := oddDigits "q13.txt"
def cpp11 : ℕ × ℕ := oddDigits "q11.cpp"
def cpp13 : ℕ × ℕ := oddDigits "q13.cpp"

theorem copies : txt11 = cpp11 ∧ txt11.1 = 3412 ∧ txt13 = cpp13 ∧ txt13.1 = 31882 :=
  by decide +kernel

def accepted (n w k : ℕ) : Bool :=
  ((w &&& fill n 511) == w) &&
  (((ge n w (fill n 48) &&& ge n (fill n (48 + min 9 k)) w) |||
    (ge n w (fill n 97) &&& ge n (fill n (87+k)) w)) == unit n)

def decode (x : ℕ) := if x ≤ 57 then x-48 else x-87
def coeff (t : ℕ × ℕ) (i : ℕ) : ℤ :=
  if i < t.1 then decode (digit t.2 i) else 0

theorem valid {n w k} (hk : k ≤ 15) (h : accepted n w k = true)
    {i : ℕ} (hi : i < n) :
    (48 ≤ digit w i ∧ digit w i ≤ 57 ∨ 97 ≤ digit w i ∧ digit w i ≤ 102) ∧
    decode (digit w i) ≤ k := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq] at h
  have hw (j) (hj : j < n) : digit w j ≤ 511 := by
    have he := congrArg (fun x => digit x j) h.1

    rw [digit_and,digit_fill hj (by decide)] at he
    exact he.symm.trans_le Nat.and_le_right
  have c {t : ℕ} (ht : t ≤ 511) (j) (hj : j < n) :
      digit (fill n t) j ≤ 511 := by rw [digit_fill hj (by omega)]; exact ht
  have e := congrArg (fun x => digit x i) h.2

  have he : digit (unit n) i = 1 := by
    simpa [fill] using digit_fill hi (show 1 < 1024 by decide)
  rw [he,digit_or,digit_and,digit_and,
    digit_ge hw (c (by omega)) hi,digit_ge (c (by omega)) hw hi,
    digit_ge hw (c (by omega)) hi,digit_ge (c (by omega)) hw hi,
    digit_fill hi (by omega),digit_fill hi (by omega),
    digit_fill hi (by omega),digit_fill hi (by omega)] at e
  have hl : (48 ≤ digit w i ∧ digit w i ≤ 48 + min 9 k) ∨
      (97 ≤ digit w i ∧ digit w i ≤ 87+k) := by
    split_ifs at e <;> omega
  unfold decode
  split <;> omega

theorem cap11 : accepted txt11.1 txt11.2 12 = true := by decide +kernel
theorem cap13 : accepted txt13.1 txt13.2 6 = true := by decide +kernel
def coeff11 := coeff txt11
def coeff13 := coeff txt13
theorem lo11 (i) : 0 ≤ coeff11 i := by unfold coeff11 coeff; split <;> omega
theorem lo13 (i) : 0 ≤ coeff13 i := by unfold coeff13 coeff; split <;> omega
theorem hi11 (i) : 3 * coeff11 i ≤ 36 := by
  unfold coeff11 coeff
  split
  · rename_i h
    have := (valid (by decide) cap11 h).2
    omega
  · decide

theorem first11 : ∀ i : Fin 4, coeff11 i.val = 0 := by decide +kernel
theorem block11 : coeff11 3365 = 1 := by decide +kernel

theorem hi13 (i) : 3 * coeff13 i ≤ 18 := by
  unfold coeff13 coeff
  split
  · rename_i h
    have := (valid (by decide) cap13 h).2
    omega
  · decide

theorem first13 : ∀ i : Fin 4, coeff13 i.val = 0 := by decide +kernel
theorem block13 : coeff13 31726 = 1 := by decide +kernel

end FP.Table.Digits
