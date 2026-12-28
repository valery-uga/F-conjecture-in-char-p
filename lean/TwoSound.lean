import TwoTest
namespace FP.Two
open Centers Seven.Packed
open scoped Classical

theorem last_eq {n a} (x y : Row) (ha : a < n) :
    col (last n x y) a = (col x a ∪ col y a)ᶜ := by
  rw [last,neg_eq _ ha]
  congr 1
  ext v
  simp [col,read]

theorem overall (x y : Set V) :
    d (fun _ => 1) x y + d (fun _ => 1) x yᶜ = 33 := by
  unfold d weight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : V, (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ x <;> by_cases l : i ∈ y <;> simp [diff,h,l]
    _ = _ := by simp [V]

theorem filled {n t : ℕ} (ht : t ≤ 511) (j : ℕ) (hj : j < n) :
    digit (fill n t) j ≤ 511 := by rw [digit_fill hj (by omega)]; exact ht

theorem checked_distance {n t : ℕ} {x z : Row} (ht : t ≤ 511)
    (test : checkDist n t x z = true) (l : ℕ) (hl : l < n) (b : Bool) :
    (t : ℤ) ≤ d (fun _ => 1) (col x l) (orient b (col z l)) := by
  simp only [checkDist,Bool.and_eq_true,beq_iff_eq] at test
  have h (j) (hj : j < n) := (bits_le n (xorRow x z) hj).trans (show 33 ≤ 511 by decide)
  have lo := ge_sound h (filled ht) test.1 hl
  have hi := ge_sound (filled (show 33-t ≤ 511 by omega)) h test.2 hl
  rw [digit_fill hl (by omega)] at hi lo
  have hd := bits n (xorRow x z) hl
  rw [xor_eq] at hd
  change (_ : ℤ) = d (fun _ => 1) (col x l) (col z l) at hd
  have hc := overall (col x l) (col z l)
  cases b <;> simp only [orient,Bool.false_eq_true,if_true,if_false] <;> omega

theorem trial_sound {n w r : ℕ} {x : Row} {k : Family}
    (test : trial n w r x k = true) (a : ℕ) (ha : a < n)
    {u : ℤ} (small : u ≤ 33) (bd : u ≤ digit w a) (hw : digit w a ≤ 511)
    (l : ℕ) (hl : l < k.n) (b : Bool) :
    u ≤ (r : ℤ) + k.r + d (fun _ => 1) (col x a) (orient b (col k.x l)) := by
  have pos : 0 ≤ d (fun _ => 1) (col x a) (orient b (col k.x l)) := by
    unfold d weight
    exact Finset.sum_nonneg (by intro i _;split <;> norm_num)
  by_cases hr : 33 ≤ r+k.r
  · omega
  simp only [trial,if_neg hr,List.all_eq_true,List.mem_range] at test
  specialize test a ha
  by_cases h : digit w a ≤ r+k.r
  · omega
  rw [if_neg h] at test
  have hd := checked_distance (by omega) test l hl b
  rw [repeat_eq _ _ hl] at hd
  omega

def Upper (T : Table) (n : ℕ) (x y : Row) (w : ℕ) :=
    ∀ a < n, h T (col x a) + h T (col y a) ≤ digit w a ∧ digit w a ≤ 132

theorem upper_pair {T : Table} (hT : ∀ i, (T i).r ≤ 33) (n : ℕ) (x y : Row)
    (L M : List Patch) : Upper T n x y (ub T n x L + ub T n y M) := by
  intro a ha
  have hx {i} (hi : i < n) := upper hT n x L hi
  have hy {i} (hi : i < n) := upper hT n y M hi
  rw [sum_digit (fun _ hj => (hx hj).2) (fun _ hj => (hy hj).2) (by decide) ha]
  have := hx ha
  have := hy ha
  omega

theorem eq_sound {T : Table} {i j : I} {x y : Row} {n A B r a : ℕ}
    (ha : a < n) (hr : r = (T i).r+(T j).r) (sm : r ≤ 511)
    (hu : Upper T n (meet x y) (last n x y) A)
    (hv : Upper T n (minus x y) (minus y x) B)
    (he : equations T n r x y j A B = true) :
    RowTests T i j (col x a) (col y a) := by
  simp only [equations,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at he
  have u := (hu a ha).1
  have v := (hv a ha).1
  have hs (S : Set V) : h T Sᶜ = h T S := (cost T).symm S
  rw [meet_eq,last_eq _ _ ha,hs] at u
  rw [minus_eq,minus_eq] at v
  have hab := (hu a ha).2
  have hbb := (hv a ha).2
  constructor
  · have l := ge_sound (filled sm) (fun k hk => (hu k hk).2.trans (by decide)) he.1.1 ha
    have m := ge_sound (filled sm) (fun k hk => (hv k hk).2.trans (by decide)) he.1.2 ha
    rw [digit_fill ha (by omega)] at l m
    unfold Both
    omega
  · intro k hj l hl b
    have hsz : flags (h T) (col x a) (col y a) ≤ 33 :=
      ((cost T).flags_bound _ _).trans (wt_le _)
    have hsum := sum_digit (fun t ht => (hu t ht).2) (fun t ht => (hv t ht).2) (by decide) ha
    have hbd : flags (h T) (col x a) (col y a) ≤ digit (A+B) a := by unfold flags; omega
    have res := trial_sound (he.2 k hj) a ha hsz hbd (by omega) l hl b
    rw [hr,Nat.cast_add,xor_eq] at res
    exact res

theorem check_sound {T : Table} {i j : I} {c : Cert} (ht : ∀ i, (T i).r ≤ 33)
    (he : check T i j c = true) (a : ℕ) (ha : a < (T i).n) :
    RowTests T i j (col (T i).x a) (col (T j).x 0) := by
  rw [← repeat_eq (T j).x 0 ha]
  exact eq_sound ha rfl (by have := ht i; have := ht j; omega)
    (upper_pair ht _ _ _ _ _) (upper_pair ht _ _ _ _ _) he

end FP.Two
