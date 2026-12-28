import SevenExpansion

namespace FP.Seven.Packed

def A : Select := (· == 0)
def B : Select := (· == 1)
def C : Select := (· == 2)
def U : Select := (· != 3)
def AB : Select := (· < 2)
def AC : Select := fun i => i==0 || i==2
def BC : Select := fun i => i==1 || i==2

def Cap (i x r m : ℕ) : Prop :=
  digit x i = r ∧ ∀ j < 4^9, digit x j ≤ m

theorem Cap.add {i x y r s m n} (hx : Cap i x r m) (hy : Cap i y s n)
    (hi : i < 4^9) (h : m+n < 1024) : Cap i (x+y) (r+s) (m+n) := by
  have hd (k : ℕ) (hk : k < 4^9) :
      digit (x+y) k = digit x k + digit y k :=
    digit_add (fun j hj => lt_of_le_of_lt (Nat.add_le_add (hx.2 j hj) (hy.2 j hj)) h) hk
  constructor
  · rw [hd i hi,hx.1,hy.1]
  · intro j hj
    rw [hd j hj]
    exact Nat.add_le_add (hx.2 j hj) (hy.2 j hj)

theorem Cap.le {i x y r s m n} (hx : Cap i x r m) (hy : Cap i y s n)
    (hi : i < 4^9) (hm : m ≤ 511) (hn : n ≤ 511)
    (h : ge (4^9) y x = fill (4^9) 1) : r ≤ s := by
  have e := digit_ge (fun j hj => (hy.2 j hj).trans hn) (fun j hj => (hx.2 j hj).trans hm) hi
  rw [h,digit_fill hi (by decide),hx.1,hy.1] at e
  split at e
  · assumption
  · contradiction

def extractVal (f : Coloring) (t : ℕ) (s : Select) := lookup (2^9 * t + codeOf f s 9)
def pos (f : Coloring) (a b c : ℕ) := extractVal f (a+b+c) U + extractVal f a A +
  extractVal f b B + extractVal f c C
def neg (f : Coloring) (a b c : ℕ) := extractVal f (a+b) AB + extractVal f (a+c) AC +
  extractVal f (b+c) BC

theorem test_sound (f : Coloring) {a b c} (h : a+b+c < 128) (ht : test 9 a b c = true) :
    neg f a b c + 43 ≤ pos f a b c ∧ pos f a b c ≤ neg f a b c + 61 := by
  have ft (d : ℕ) (s : Select) (hd : d < 128) :
      Cap (idx f 9) (fetch 9 d s) (extractVal f d s) 100 :=
    ⟨fetch_correct s f hd,fun _ hj => fetch_bound s hd hj⟩
  have hi := idx_bound f 9
  have fill0 (t : ℕ) (h : t < 1024) :
      Cap (idx f 9) (fill (4^9) t) t t :=
    ⟨digit_fill hi h,fun _ hj => (digit_fill hj h).le⟩
  have hp := (((ft (a+b+c) U h).add (ft a A (by omega)) hi (by decide)).add
    (ft b B (by omega)) hi (by decide)).add (ft c C (by omega)) hi (by decide)
  have hn := ((ft (a+b) AB (by omega)).add (ft (a+c) AC (by omega))
    hi (by decide)).add (ft (b+c) BC (by omega)) hi (by decide)
  simp only [test,Bool.and_eq_true,beq_iff_eq] at ht
  exact ⟨(hn.add (fill0 43 (by decide)) hi (by decide)).le hp hi (by decide) (by decide) ht.1,
    hp.le (hn.add (fill0 61 (by decide)) hi (by decide)) hi (by decide) (by decide) ht.2⟩

end FP.Seven.Packed
