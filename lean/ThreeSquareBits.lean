import ThreeSquareNet

/-! Semantics of the packed addition, comparison and penalty lookup. -/
namespace FP.Three.Net
open Descent

theorem bit0 (x i : ℕ) : (x >>> i) % 2 = if x.testBit i then 1 else 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> omega

theorem read_bit (u : Wires) (i k : ℕ) :
    (bitsAt i u).testBit k = (get u k).testBit i := by
  induction u generalizing k with
  | nil => simp [bitsAt, get]
  | cons a u ih =>
    cases k with
    | zero =>
      rw [bitsAt, Nat.testBit_zero, bit0]
      simp only [get,List.getElem?_cons_zero,Option.getD_some]
      cases a.testBit i <;> simp
    | succ k =>
      have shift : bitsAt i (a::u) >>> 1 = bitsAt i u := by
        rw [bitsAt, Nat.shiftRight_eq_div_pow, pow_one]
        omega
      rw [show k+1 = 1+k by omega, ← Nat.testBit_shiftRight, shift, ih]
      simp [get, Nat.add_comm 1]

theorem add_eq (u v : Wires) (c i : ℕ) :
    bitsAt i (add u v c) = bitsAt i u + bitsAt i v + (if c.testBit i then 1 else 0) := by
  induction u generalizing v c with
  | nil => simp [add,count_bits,bitsAt]
  | cons a u ih =>
    cases v with
    | nil => simp [add,count_bits,bitsAt]
    | cons b v =>
      rw [add, bitsAt, bitsAt, bitsAt, ih, bit0, bit0, bit0]
      simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and]
      cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> simp <;> omega

theorem cmp_eq (u v : Wires) (p i : ℕ) :
    (cmp u v p).testBit i ↔ bitsAt i v < bitsAt i u ∨
    bitsAt i v = bitsAt i u ∧ p.testBit i := by
  fun_induction cmp u v p with
  | case1 => simp [bitsAt]
  | case2 b v p ih =>
    rw [ih]
    simp only [gtBit, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit,
      bitsAt, bit0]
    cases b.testBit i <;> cases p.testBit i <;> simp
  | case3 a u p ih =>
    rw [ih]
    simp only [gtBit, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit,
      bitsAt, bit0]
    cases a.testBit i <;> cases p.testBit i <;> simp <;> omega
  | case4 a u b v p ih =>
    rw [ih]
    simp only [gtBit, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_and, bitsAt, bit0]
    cases a.testBit i <;> cases b.testBit i <;> cases p.testBit i <;> simp <;> omega

theorem inverted (u : Wires) (i : I) :
    bitsAt i.val (u.map (fun a => valid ^^^ a)) + bitsAt i.val u + 1 = 2^u.length := by
  induction u with
  | nil => simp [bitsAt]
  | cons a u ih =>
    rw [List.map_cons, bitsAt, bitsAt, bit0, bit0, Nat.testBit_xor,
      show valid.testBit i.val = true by rw [valid,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt],
      List.length_cons, pow_succ]
    cases a.testBit i <;> simp <;> omega

theorem cardinality (i : I) : bitsAt i.val counts27 = (rep i).card := by
  have count (n : ℕ) : bitsAt i.val (((List.range n).map plane).foldr addOne []) =
      ∑ k ∈ Finset.range n, if (plane k).testBit i.val then 1 else 0 := by
    have raw (l : List ℕ) : bitsAt i.val (l.foldr addOne []) =
        (l.map fun x => if x.testBit i.val then 1 else 0).sum := by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.foldr_cons, count_bits, ih, List.map_cons, List.sum_cons, add_comm]
    rw [raw, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    rfl
  rw [counts27, count, rep, unpack, Finset.card_filter]
  let f (k : ℕ) := if k < 27 ∧ (repMask i).testBit k then (1 : ℕ) else 0
  change _ = ∑ k : Fin 28, f k.val
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_succ f 27,
     show f 27 = 0 by simp [f], add_zero]
  exact Finset.sum_congr rfl (fun k hk => by
    simp [f, Finset.mem_range.mp hk, plane_eq i k (Finset.mem_range.mp hk)])

theorem penalty_bit (shift j n : ℕ) (i : I) :
    (sigmaWord shift j n).testBit i.val = (decide ((rep i).card < n) &&
      (sigma ((rep i).card-shift)).toNat.testBit j) := by
  induction n with
  | zero => simp [sigmaWord]
  | succ n ih =>
    rw [sigmaWord, Nat.testBit_or, ih]
    by_cases h : (rep i).card = n
    · subst n
      split <;> simp_all [maskFor_eq _ _ _ i.isLt, cardinality]
    · have e : (rep i).card < n+1 ↔ (rep i).card < n := by omega
      split <;> simp [e, maskFor_eq _ _ _ i.isLt, cardinality, h]

theorem margins_eq (shift : ℕ) (i : I) :
    bitsAt i.val (margins shift) = (sigma ((rep i).card-shift)).toNat := by
  have card : (rep i).card < 28 := by
    have b := Finset.card_le_univ (insert 27 (rep i))
    rw [Finset.card_insert_of_notMem (exterior_free i), Fintype.card_fin] at b
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  rw [read_bit, margins, get]
  by_cases hj : j < 6
  · simp [hj, penalty_bit, card]
  · have small : (sigma ((rep i).card-shift)).toNat < 2^6 :=
      (by decide +kernel : ∀ k : Fin 28, (sigma k).toNat < 2^6) ⟨_,by omega⟩
    have z := Nat.testBit_mod_two_pow (sigma ((rep i).card-shift)).toNat 6 j
    rw [Nat.mod_eq_of_lt small, decide_eq_false hj, Bool.false_and] at z
    simp [List.getElem?_eq_none (by simp; omega : ((List.range 6).map
        (fun k => sigmaWord shift k 28)).length ≤ j), z]

end FP.Three.Net
