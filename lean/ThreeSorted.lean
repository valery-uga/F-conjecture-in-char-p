import ThreePlaneCheck

namespace FP.Three

private def atWord (x i : ℕ) := mask (x >>> (60*i))
private def atRows (xs : List ℕ) (i : ℕ) := atWord (xs[i/100]?.getD 0) (i%100)

private theorem offset (x i : ℕ) : atWord x (i+1) = atWord (x >>> 60) i := by
  rw [atWord, atWord, ← Nat.shiftRight_add, show 60*(i+1) = 60+60*i by omega]

private theorem word_order {n x lo : ℕ} (a : ascending lo n x) (i : ℕ) (hi : i < n) :
    lo ≤ atWord x i ∧ ∀ j < i, atWord x j < atWord x i := by
  induction n generalizing x lo i with
  | zero => omega
  | succ n ih =>
    rw [ascending, Bool.and_eq_true, decide_eq_true_eq] at a
    cases i with
    | zero => exact ⟨a.1, by simp⟩
    | succ i =>
      obtain ⟨l, h⟩ := ih a.2 i (by omega)
      rw [offset]
      refine ⟨by omega, ?_⟩
      intro j hj
      cases j with
      | zero => exact l
      | succ j => rw [offset]; exact h j (by omega)

private theorem first (x i : ℕ) (xs : List ℕ) (hi : i < 100) :
    atRows (x :: xs) i = atWord x i := by
  rw [atRows, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  rfl

private theorem later (x i : ℕ) (xs : List ℕ) (hi : 100 ≤ i) :
    atRows (x :: xs) i = atRows xs (i-100) := by
  rw [atRows, atRows, show i/100 = (i-100)/100+1 by omega, List.getElem?_cons_succ,
    show i%100 = (i-100)%100 by omega]

private theorem row_order {xs : List ℕ} {lo : ℕ} (a : orderedRows lo xs)
    (i : ℕ) (hi : i < 100*xs.length) :
    lo ≤ atRows xs i ∧ ∀ j < i, atRows xs j < atRows xs i := by
  induction xs generalizing lo i with
  | nil => simp at hi
  | cons x xs ih =>
    rw [orderedRows, Bool.and_eq_true] at a
    rw [List.length_cons] at hi
    by_cases stop : i < 100
    · obtain ⟨l,h⟩ := word_order a.1 i stop
      rw [first _ _ _ stop]
      refine ⟨l, fun j hj => ?_⟩
      rw [first _ _ _ (by omega)]
      exact h j hj
    have e : 100 ≤ i := by omega
    rw [later _ _ _ e]
    obtain ⟨l,h⟩ := ih a.2 (i-100) (by omega)
    change atWord x 99 + 1 ≤ _ at l
    obtain ⟨b,c⟩ := word_order a.1 99 (by decide)
    refine ⟨by omega, ?_⟩
    intro j hj
    by_cases t : j < 100
    · rw [first _ _ _ t]
      by_cases last : j = 99
      · subst j; omega
      · exact lt_trans (c j (by omega)) l
    rw [later _ _ _ (by omega)]
    exact h _ (by omega)

theorem masks_injective : Function.Injective repMask := by
  have inc {i j : I} (ij : i.val < j.val) : repMask i < repMask j :=
    (row_order ordered_data j.val (by rw [chunk_count]; omega)).2 i.val ij
  intro i j eq
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with a | a | a
  · exact (ne_of_lt (inc a) eq).elim
  · exact a
  · exact (ne_of_lt (inc a) eq.symm).elim

end FP.Three
