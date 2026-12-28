import ThreePlaneCheck

/-! Recover membership of each of the original 64,200 masks from the
packed plane calculation. -/
namespace FP.Three
open Descent

private theorem stretch_bit {z : ℕ} (small : z < 2^59) (n i : ℕ) (h : i < n)
    (k : ℕ) (hk : k < 59) :
    (z * stretch n).testBit (59*i + k) = z.testBit k := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have e : z * stretch (n+1) = z + 2^59 * (z * stretch n) := by rw [stretch]; ring
    rw [e]
    cases i with
    | zero =>
      have b := Nat.testBit_mod_two_pow (z + 2^59 * (z * stretch n)) 59 k
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, decide_eq_true hk] at b
      simp only [Nat.mul_zero, zero_add]
      exact b.symm
    | succ i =>
      have e' : (z + 2^59 * (z * stretch n)) >>> 59 = z * stretch n := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt small, zero_add]
      rw [show 59 * (i+1) + k = 59 + (59*i+k) by omega,
        ← Nat.testBit_shiftRight, e', ih i (by omega)]

theorem part_bit {x base : ℕ} (h : testPart x base) (j : ℕ) (hj : j < 27)
    (i : ℕ) (hi : i < 50) :
    x.testBit (60*i+j) = (plane j).testBit (base+i) := by
  have a := beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_range.mpr hj))
  have sel : selector.testBit (60*i) = true :=
    (by decide +kernel : ∀ n : Fin 50, selector.testBit (60*n.val)) ⟨i,hi⟩
  have e := congrArg (fun t : ℕ => t.testBit (60*i)) a
  dsimp at e
  rw [Nat.testBit_and, Nat.testBit_and, sel, Bool.and_true, Bool.and_true,
    Nat.testBit_shiftRight, Nat.add_comm j] at e
  have small : (plane j >>> base) % 2^50 < 2^59 :=
    (Nat.mod_lt _ (show 0 < 2^50 by decide)).trans (by decide)
  have b := stretch_bit small 50 i hi i (by omega)
  rw [show 59*i+i = 60*i by omega, Nat.testBit_mod_two_pow, decide_eq_true hi,
    Bool.true_and, Nat.testBit_shiftRight] at b
  exact e.trans b

theorem chunk_bit {x base : ℕ} (h : testPart x base)
    (h' : testPart (x >>> 3000) (base+50)) (j : ℕ) (hj : j < 27) (i : ℕ) (hi : i < 100) :
    x.testBit (60*i+j) = (plane j).testBit (base+i) := by
  by_cases e : i < 50
  · exact part_bit h j hj i e
  have q := part_bit h' j hj (i-50) (by omega)
  rwa [Nat.testBit_shiftRight, show 3000+(60*(i-50)+j) = 60*i+j by omega,
    show base+50+(i-50) = base+i by omega] at q

theorem full_bit {xs : List ℕ} {base : ℕ} (h : planeCheck base xs) (j : ℕ) (hj : j < 27)
    (n : ℕ) (hn : n < xs.length) (i : ℕ) (hi : i < 100) :
    (xs[n]?.getD 0).testBit (60*i+j) = (plane j).testBit (base+100*n+i) := by
  induction xs generalizing base n with
  | nil => simp at hn
  | cons x xs ih =>
    rw [planeCheck, Bool.and_eq_true, Bool.and_eq_true] at h
    cases n with
    | zero => simpa using chunk_bit h.1.1 h.1.2 j hj i hi
    | succ n =>
      rw [List.getElem?_cons_succ, show base+100*(n+1)+i = base+100+100*n+i by omega]
      exact ih h.2 n (by simpa using hn)

theorem plane_eq (i : I) (j : ℕ) (hj : j < 27) :
    (plane j).testBit i.val = (repMask i).testBit j := by
  have len : i.val / 100 < chunks.length := by rw [chunk_count]; omega
  have q := full_bit plane_data j hj _ len (i.val % 100) (by omega)
  rw [zero_add, Nat.div_add_mod] at q
  rw [repMask, mask, show 134217728 = 2^27 by decide, Nat.testBit_mod_two_pow,
    decide_eq_true hj, Bool.true_and, entry, Nat.testBit_shiftRight, q]

end FP.Three
