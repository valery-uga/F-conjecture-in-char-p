import SevenPacked
import Centers
namespace FP.Two
open Seven.Packed
abbrev V := Fin 33
abbrev Row := V → ℕ
def read (v i : ℕ) := v.testBit (10*i)
def col (x : Row) (j : ℕ) : Set V := {i | read (x i) j = true}

def mux (s a b : ℕ) := b ^^^ (s &&& (a ^^^ b))

theorem mux_read (s a b j : ℕ) :
    read (mux s a b) j = if read s j then read a j else read b j := by
  simp only [mux, read, Nat.testBit_xor, Nat.testBit_and]
  have lem : ∀ x y z : Bool, (z ^^ (x && (y ^^ z))) = if x then y else z := by decide
  exact lem _ _ _

def exchange (k m v : ℕ) :=
  mux m (v >>> (10*k)) (mux (m <<< (10*k)) (v <<< (10*k)) v)

theorem exchange_read (k m i : ℕ) : ∃ j : ℕ, ∀ v, read (exchange k m v) i = read v j := by
  by_cases h : read m i
  · refine ⟨k+i, fun v => ?_⟩
    rw [exchange, mux_read, if_pos h]
    simp [read, Nat.testBit_shiftRight, Nat.mul_add]
  by_cases g : read (m <<< (10*k)) i
  · have hi : k ≤ i := by
      simp only [read, Nat.testBit_shiftLeft] at g
      simp at g
      omega
    refine ⟨i-k,fun v => ?_⟩
    rw [exchange, mux_read, if_neg h, mux_read, if_pos g]
    simp [read, Nat.testBit_shiftLeft, hi, Nat.mul_sub]
  · exact ⟨i, fun v => by simp only [exchange, mux_read, if_neg g, if_neg h]⟩

abbrev Net := List (ℕ × ℕ)
def run : Net → ℕ → ℕ
| [], v => v
| (k,m) :: t, v => run t (exchange k m v)
theorem run_read (s : Net) (i : ℕ) : ∃ j, ∀ v, read (run s v) i = read v j := by
  induction s with
  | nil => exact ⟨i,fun v => rfl⟩
  | cons head t ih =>
    rcases head with ⟨k,m⟩
    obtain ⟨j,hj⟩ := ih
    obtain ⟨r,hr⟩ := exchange_read k m j
    exact ⟨r,fun v => (hj _).trans (hr v)⟩


theorem bit_iff (v i : ℕ) : read v i = true ↔ digit v i % 2 = 1 := by
  have h : read v i = (v >>> (10*i)).testBit 0 := by simp only [read,Nat.testBit_shiftRight,Nat.add_zero]
  rw [h,Nat.testBit_zero,decide_eq_true_eq,digit]
  omega

theorem unit_read (n j : ℕ) : read (unit n) j = true ↔ j < n := by
  rw [bit_iff]
  by_cases hj : j < n
  · have h := digit_fill hj (show 1 < 1024 by decide)
    simp [fill] at h
    simp [h,hj]
  · have h : unit n < 1024^j := by
      have p := unit_pow n
      have hq := Nat.pow_le_pow_right (by decide : 0 < 1024) (le_of_not_gt hj)
      omega
    rw [digit_eq,Nat.div_eq_of_lt h]
    simp [hj]

def pull (p : Equiv.Perm V) (a : Set V) := {v | p v ∈ a}
def closedTest (n : ℕ) (x : Row) (p : Equiv.Perm V) (s : Net) : Prop :=
  run s (unit n) = unit n ∧ ∀ i, run s (x i) = x (p i)
instance (n x p s) : Decidable (closedTest n x p s) := by unfold closedTest; infer_instance

theorem closed {n x p s} (h : closedTest n x p s) {i} (hi : i < n) :
    ∃ j < n, (∀ v, read (run s v) i = read v j) ∧ pull p (col x i) = col x j := by
  obtain ⟨j,hj⟩ := run_read s i
  refine ⟨j, (unit_read _ _).mp ?_,hj,?_⟩
  · rw [← hj,h.1]
    exact (unit_read n i).mpr hi
  · ext k
    change read (x (p k)) i = true ↔ read (x k) j = true
    rw [← h.2, hj]


def growth (a b : Net) : ℕ → ℕ
| 0 => 1
| k+1 => let v := growth a b k; v ||| run a v ||| run b v

structure Family where
  n : ℕ
  r : ℕ
  x : Row
  a : Net
  b : Net

def Family.ok (d : Family) (p q : Equiv.Perm V) :=
  0 < d.n ∧ closedTest d.n d.x p d.a ∧ closedTest d.n d.x q d.b ∧
    growth d.a d.b 16 = unit d.n

instance (d p q) : Decidable (Family.ok d p q) := by unfold Family.ok; infer_instance

theorem Family.reduce {d : Family} {p q : Equiv.Perm V} (valid : d.ok p q)
    (P : Set V → Prop) (base : P (col d.x 0))
    (a : ∀ X, P (pull p X) → P X) (b : ∀ X, P (pull q X) → P X)
    (i : ℕ) (hi : i < d.n) : P (col d.x i) := by
  suffices ∀ k i, i < d.n → read (growth d.a d.b k) i = true → P (col d.x i) by
    apply this 16 i hi
    rw [valid.2.2.2]
    exact (unit_read d.n i).mpr hi
  intro k
  induction k with
  | zero =>
    intro j _ hj
    have e : j = 0 := Nat.lt_one_iff.mp ((unit_read 1 j).mp (show read 1 j = true from hj))
    exact e.symm ▸ base
  | succ k ih =>
    intro j hj h
    rw [growth,read, Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with (h|h)|h
    · exact ih _ hj h
    · obtain ⟨l,hl,eq,he⟩ := closed valid.2.1 hj
      apply a
      rw [he]
      exact ih _ hl ((eq _).symm.trans h)
    · obtain ⟨l,hl,eq,he⟩ := closed valid.2.2.1 hj
      apply b
      rw [he]
      exact ih _ hl ((eq _).symm.trans h)

end FP.Two
