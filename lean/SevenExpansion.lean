import SevenTable
namespace FP.Seven.Packed

/-- The four values represent membership in A, B, C, or in none of them. -/
abbrev Coloring := ℕ → Fin 4
abbrev Select := ℕ → Bool

def idx (f : Coloring) : ℕ → ℕ
  | 0 => 0
  | k+1 => 4^k * (f k).val + idx f k

def codeOf (f : Coloring) (s : Select) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^k * (s (f k).val).toNat + codeOf f s k

theorem idx_bound (f : Coloring) (k : ℕ) : idx f k < 4^k := by
  induction k with
  | zero => simp [idx]
  | succ k ih =>
    rw [idx,pow_succ]
    have h := Nat.mul_le_mul_left (4^k) (show (f k).val ≤ 3 by omega)
    omega

theorem idx_agree {f g : Coloring} {k} (h : ∀ i < k, f i = g i) : idx f k = idx g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [idx,idx,h _ (by omega),ih (fun i hi => h i (by omega))]

theorem idx_onto (k i : ℕ) (hi : i < 4^k) : ∃ f, idx f k = i := by
  induction k generalizing i with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    simp only [pow_zero] at hi
    simp [idx,show i = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hi
    have hp : 0 < 4^k := Nat.pow_pos (by decide)
    obtain ⟨f,hf⟩ := ih (i % 4^k) (Nat.mod_lt _ hp)
    let a : Fin 4 := ⟨i / 4^k, (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm])⟩
    let g : Coloring := fun j => if j=k then a else f j
    have hg : idx g k = idx f k := idx_agree (by intro j hj; simp [g,ne_of_lt hj])
    refine ⟨g,?_⟩
    rw [idx,hg,hf,show g k = a by simp [g]]
    exact Nat.div_add_mod i (4^k)

theorem code_bound (f : Coloring) (s : Select) (k : ℕ) : codeOf f s k < 2^k := by
  induction k with
  | zero => simp [codeOf]
  | succ k ih =>
    rw [codeOf,pow_succ]
    cases s (f k).val <;> simp <;> omega

theorem quad_access (x : ℕ → ℕ) {m i} (hi : i < m) (j : Fin 4) :
    digit (glue (2*m) (glue m (x 0) (x 1)) (glue m (x 2) (x 3))) (m*j.val+i) = digit (x j.val) i := by
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  rcases hj with e|e|e|e
  · rw [e,mul_zero,zero_add,digit_glue _ _ _ (by omega : i < 2*m),digit_glue _ _ _ hi]
  · rw [e,mul_one,digit_glue _ _ _ (by omega : m+i < 2*m),digit_glue_hi]
  · rw [e,mul_comm m 2,digit_glue_hi,digit_glue _ _ _ hi]
  · rw [e,show m*3+i = 2*m+(m+i) by omega,digit_glue_hi,digit_glue_hi]

theorem digit_shift (x i k : ℕ) : digit (x >>> (10*k)) i = digit x (k+i) := by
  rw [digit,digit,Nat.mul_add,Nat.shiftRight_add]

/-- The dilation in expand maps a base-four lane to the binary mask
of the selected cells. -/
theorem expand_correct (s : Select) (f : Coloring) (k x : ℕ) :
    digit (expand s k x) (idx f k) = digit x (codeOf f s k) := by
  induction k generalizing x with
  | zero => exact digit_cut _ _ (by decide : 0 < 1)
  | succ k ih =>
    rw [expand,idx,codeOf]
    have h := quad_access (fun i => if s i then expand s k (x >>> (10*2^k))
                                  else expand s k x) (idx_bound f k) (f k)
    exact h.trans (by
      cases s (f k).val
      · simp [ih]
      · simp [ih,digit_shift])

theorem fetch_correct (s : Select) (f : Coloring) {a : ℕ} (ha : a < 128) :
    digit (fetch 9 a s) (idx f 9) = lookup (2^9 * a + codeOf f s 9) := by
  have hc := code_bound f s 9
  have h : 2^9 * a + codeOf f s 9 < width := by unfold width; omega
  rw [← table_correct _ h]
  cases a with
  | zero => rw [fetch,expand_correct,digit_cut _ _ hc,mul_zero,zero_add]
  | succ a =>
    rw [fetch,expand_correct,digit_cut _ _ hc, mul_assoc 10, digit_shift]

theorem fetch_bound (s : Select) {a : ℕ} (ha : a < 128) {i} (hi : i < 4^9) :
    digit (fetch 9 a s) i ≤ 100 := by
  obtain ⟨f,rfl⟩ := idx_onto _ _ hi
  rw [fetch_correct s f ha]
  exact lookup_bound _

end FP.Seven.Packed
