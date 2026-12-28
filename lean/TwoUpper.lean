import TwoPack
namespace FP.Two
open Centers Seven.Packed
abbrev Patch := ℕ × I × ℕ × Bool

def costWord (n : ℕ) (x y : Row) (r : ℕ) := fill n r + allBits n (xorRow x y)
def select (n s u v : ℕ) := mux (511 * (s &&& unit n)) u v

theorem select_digit (n s u v : ℕ) {j} (hj : j < n) (a : digit u j ≤ 511)
    (b : digit v j ≤ 511) :
    digit (select n s u v) j = if read s j then digit u j else digit v j := by
  have h (k : ℕ) (hk : k < n) : 511 * digit (s &&& unit n) k < 1024 := by
    rw [digit_bit _ hk]
    split <;> decide
  unfold select mux
  rw [digit_xor, digit_and, digit_xor, digit_smul h hj, digit_bit _ hj]
  split
  · have hlt : digit u j ^^^ digit v j ≤ 511 := Nat.le_of_lt_succ (Nat.xor_lt_two_pow
      (show digit u j < 2^9 by change digit u j < 512; omega)
      (show digit v j < 2^9 by change digit v j < 512; omega))
    rw [mul_one,Nat.and_comm,and_511 _ hlt]
    rw [Nat.xor_comm (digit u j),← Nat.xor_assoc, Nat.xor_self,Nat.zero_xor]
  · simp

def ub (T : Table) (n : ℕ) (x : Row) : List Patch → ℕ
| [] => allBits n x
| (s,i,a,b) :: tail =>
    let y := repeatCol n (T i).x a
    let z := if b then neg n y else y
    if a < (T i).n then select n s (costWord n x z (T i).r) (ub T n x tail)
    else ub T n x tail

theorem cost_digit (n : ℕ) (x y : Row) {r j} (hr : r ≤ 33) (hj : j < n) :
    (digit (costWord n x y r) j : ℤ) =
      r + d (fun _ => 1) (col x j) (col y j) := by
  rw [costWord,digit_add (n:=n) _ hj,digit_fill hj (by omega), Nat.cast_add,
    bits _ _ hj, xor_eq]
  · rfl
  intro k hk
  rw [digit_fill hk (by omega)]
  have := bits_le n (xorRow x y) hk
  omega

theorem upper {T : Table} (hT : ∀ i, (T i).r ≤ 33) (n : ℕ) (x : Row) (L : List Patch)
    {j} (hj : j < n) :
    h T (col x j) ≤ digit (ub T n x L) j ∧ digit (ub T n x L) j ≤ 66 := by
  induction L with
  | nil =>
    rw [ub]
    exact ⟨((cost T).cap _).trans_eq (bits _ _ hj).symm,(bits_le n x hj).trans (by decide)⟩
  | cons head tail ih =>
    rcases head with ⟨s,i,a,b⟩
    rw [ub]
    by_cases ha : a < (T i).n
    · rw [if_pos ha]
      let y := repeatCol n (T i).x a
      let z := if b then neg n y else y
      have he : col z j = orient b (col (T i).x a) := by
        cases b <;> simp [z,y,neg_eq _ hj, repeat_eq _ _ hj,orient]
      have hc := cost_digit n x z (hT i) hj
      have hi := (cost T).bound (col x j) (some ⟨i,⟨a,ha⟩⟩,b)
      change h T (col x j) ≤ (T i).r + d (fun _ => 1) (col x j) (orient b (col (T i).x a)) at hi
      rw [← he,← hc] at hi
      have low := wt_le (diff (col x j) (col z j))
      change d (fun _ => 1) (col x j) (col z j) ≤ 33 at low
      have hr := hT i
      have hu : digit (costWord n x z (T i).r) j ≤ 66 := by omega
      rw [select_digit _ _ _ _ hj (hu.trans (by decide)) (ih.2.trans (by decide))]
      split
      · exact ⟨hi,hu⟩
      · exact ih
    · simpa only [if_neg ha] using ih

theorem sum_digit {n x y a b : ℕ} (hx : ∀ j < n, digit x j ≤ a) (hy : ∀ j < n, digit y j ≤ b)
    (small : a+b < 1024) {j} (hj : j < n) :
    digit (x+y) j = digit x j + digit y j :=
  digit_add (fun k hk => Nat.lt_of_le_of_lt (Nat.add_le_add (hx k hk) (hy k hk)) small) hj

theorem ge_sound {n x y : ℕ} (hx : ∀ j < n, digit x j ≤ 511) (hy : ∀ j < n, digit y j ≤ 511)
    (test : ge n x y = unit n) {j} (hj : j < n) : digit y j ≤ digit x j := by
  have e := digit_ge hx hy hj
  rw [test,unit_digit hj] at e
  split at e <;> omega

end FP.Two

