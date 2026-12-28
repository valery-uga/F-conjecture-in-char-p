import FiveVerifyRoute

/-! Permute the 40 mask bits in each lane and select an independently
chosen group element and orientation for each witness. -/
namespace FP.Five.Verify
open FP.Five.Order Test

def slide (n x : ℕ) (g : G) : ℕ → ℕ
  | 0 => 0
  | k+1 => slide n x g k ||| bitPlane x n (act g (Fin.ofNat 40 k)) * 2^k

theorem slide_bits (n x : ℕ) (g : G) {i : ℕ} (hi : i<n) (k : ℕ) (hk : k≤40) :
    digit (slide n x g k) i = pack (fun v =>
      (digit x i).testBit (act g (Fin.ofNat 40 v)).val) k := by
  induction k with
  | zero => simp [digit,slide,pack]
  | succ k ih =>
    have a : 2^k < (2:ℕ)^56 := Nat.pow_lt_pow_right (by decide) (by omega)
    have b (j) (hj : j<n) : digit (bitPlane x n (act g (Fin.ofNat 40 k))) j ≤ 1 := by
      rw [plane _ _ _ hj]; split <;> decide
    rw [slide,dor,ih (by omega),scale b a hi,plane _ _ _ hi,pack]
    split <;> simp

theorem slide_set (n x : ℕ) (g : G) {i : ℕ} (hi : i<n) :
    set (digit (slide n x g 40) i) = pull g (set (digit x i)) := by
  rw [slide_bits n x g hi 40 (by decide)]
  ext v
  change (pack _ 40).testBit v.val = true ↔ _
  rw [pack_bit,decide_eq_true v.isLt,Bool.true_and,
      show Fin.ofNat 40 v.val = v by apply Fin.ext; exact Nat.mod_eq_of_lt v.isLt]
  rfl

def images (n x code : ℕ) : ℕ → ℕ → ℕ
  | 0,g => slide n x (Fin.ofNat 24 g) 40
  | k+1,g => pick n (code >>> k) (images n x code k (g+2^k)) (images n x code k g)

theorem image_price {x n i} (p : Valid x) (hi : i<n) (code d g : ℕ) :
    h (set (digit (images n x code d g) i)) ≤ (offset x i : ℤ) := by
  induction d generalizing g with
  | zero =>
    rw [images,slide_set n x _ hi,invariant]
    exact p i
  | succ d ih =>
    rw [images]
    rcases choice n (code >>> d) (images n x code d (g+2^d)) (images n x code d g) i with e|e
    · rw [e]; exact ih _
    · rw [e]; exact ih _

def oriented (n x code : ℕ) :=
  let y := images n x code 5 0
  pick n (code >>> 5) (y ^^^ stripe n full) y

theorem orient_price {x n i} (p : Valid x) (hi : i<n) (code : ℕ) :
    h (set (digit (oriented n x code) i)) ≤ (offset x i : ℤ) := by
  let y := images n x code 5 0
  have t := image_price p hi code 5 0
  change h (set (digit (pick n (code >>> 5) (y ^^^ stripe n full) y) i)) ≤ _
  rcases choice n (code >>> 5) (y ^^^ stripe n full) y i with e|e
  · rw [e,bxor,at_stripe hi (by decide : full < 2^56)]
    change h (set (reverse (digit y i))) ≤ _
    rw [reverse_set,Test.symm]
    exact t
  · rw [e]; exact t

end FP.Five.Verify
