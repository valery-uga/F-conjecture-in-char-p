import ThreeTable
import Descent

/-!
The actual 64,200 rows of p3/weights.txt are checked against a table of
lower and upper costs indexed by cardinality. The count uses three groups
of nine low bits, as does the C++ orbit lookup.
-/
namespace FP.Three
open Descent

abbrev I := Fin 64200
def entry (i : I) := (chunks[i.val/100]?.getD 0) >>> (60 * (i.val%100))
def repMask (i : I) := mask (entry i)
def price (i : I) : ℤ := cost (entry i)

def unpack (x : ℕ) : S :=
  Finset.univ.filter (fun i => i.val < 27 ∧ x.testBit i.val)
def rep (i : I) := unpack (repMask i)

theorem exterior_free (i : I) : (27 : V) ∉ rep i := by
  simp [rep, unpack]

private theorem valid_at {n x : ℕ} (v : valid n x) (j : ℕ) (hj : j < n) :
    rowOK (x >>> (60*j)) := by
  induction n generalizing j x with
  | zero => omega
  | succ n ih =>
    rw [valid, Bool.and_eq_true] at v
    cases j with
    | zero => simpa using v.1
    | succ j =>
      rw [Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
      exact ih v.2 j (by omega)

theorem entry_checked (i : I) : rowOK (entry i) := by
  have le : i.val / 100 < chunks.length := by rw [chunk_count]; omega
  have v := List.all_eq_true.mp all_rows _ (List.getElem_mem le)
  unfold entry
  rw [List.getElem?_eq_getElem le]
  exact valid_at v _ (Nat.mod_lt _ (by decide))

private def bitSum (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => bitSum x n + if x.testBit n then 1 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_check : ∀ i : Fin 512, nibble i = bitSum i 9 := by decide +kernel

theorem nibble_eq (x : ℕ) :
    nibble x = ∑ i ∈ Finset.range 9, if x.testBit i then 1 else 0 := by
  have count (m n : ℕ) :
      bitSum m n = ∑ i ∈ Finset.range n, if m.testBit i then 1 else 0 := by
    induction n with
    | zero => simp [bitSum]
    | succ n ih => rw [bitSum, ih, Finset.sum_range_succ]
  have h : nibble (x % 512) = bitSum (x % 512) 9 :=
    small_check ⟨_,Nat.mod_lt _ (by decide)⟩
  rw [count] at h
  have eq : nibble (x % 512) = nibble x := by simp [nibble]
  rw [← eq, h]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [show 512 = 2^9 by decide, Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp hi)]
  rfl

theorem pop_card (x : ℕ) : pop x = (unpack x).card := by
  rw [unpack, Finset.card_filter]
  let f (i : ℕ) := if i < 27 ∧ x.testBit i then (1 : ℕ) else 0
  change pop x = ∑ i : Fin 28, f i.val
  rw [Fin.sum_univ_eq_sum_range f, Finset.sum_range_succ]
  have last : f 27 = 0 := by simp [f]
  rw [last, add_zero]
  have eq : ∑ i ∈ Finset.range 27, f i =
      ∑ i ∈ Finset.range 27, if x.testBit i then 1 else 0 := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp [f, Finset.mem_range.mp hi]
  rw [eq, show 27 = 9 + 9 + 9 by decide, Finset.sum_range_add, Finset.sum_range_add,
    pop, nibble_eq, nibble_eq, nibble_eq]
  simp only [Nat.testBit_shiftRight]

def lo (k : ℕ) : ℤ := bottom k
def hi (k : ℕ) : ℤ := top k

theorem envelope (i : I) : lo (rep i).card ≤ price i ∧ price i ≤ hi (rep i).card := by
  have check := entry_checked i
  simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq, pop_card] at check
  exact ⟨Int.ofNat_le.mpr check.1, Int.ofNat_le.mpr check.2⟩

private theorem mass_bounds : ∀ n : Fin 28,
    bottom n ≤ top n ∧ top n ≤ n.val * 373573210 ∧
    top n + n.val * 373573210 ≤ 27 * 373573210 + 86476670 := by decide +kernel

theorem price_bounds (i : I) :
    0 ≤ price i ∧ price i ≤ (rep i).card * 373573210 ∧
      price i + (rep i).card * 373573210 ≤ W := by
  have card := Finset.card_le_univ (insert (27 : V) (rep i))
  rw [Finset.card_insert_of_notMem (exterior_free i), Fintype.card_fin] at card
  have m : top (rep i).card ≤ (rep i).card * 373573210 ∧
      top (rep i).card + (rep i).card * 373573210 ≤ 27 * 373573210 + 86476670 :=
    (mass_bounds ⟨(rep i).card, by omega⟩).2
  have e := (envelope i).2
  unfold hi price at *
  unfold W
  omega

theorem empty_entry : repMask 0 = 0 ∧ price 0 = 0 := by decide +kernel
theorem singleton_entry : repMask 1 = 1 ∧ price 1 = 373573210 := by decide +kernel
theorem star_entry : repMask 64199 = 134217727 ∧ price 64199 = 86476670 := by decide +kernel
theorem block_entry : repMask 59911 = 3974005 ∧ price 59911 = 2633951730 := by decide +kernel

end FP.Three
