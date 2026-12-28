import ThreePairReduceCovered

/-!
A second restriction on the coverage problem. The center prices have
different lower bounds for each cardinality. A sentinel in the table of
lower bounds certifies that no active row has that cardinality.
-/
namespace FP.Three.PairCheck
open Net Descent

def floorAt (d : ℕ) := ([
  8589934591,8589934591,8589934591,8589934591,8589934591,8589934591,
  2235154196,2498388165,2954613115,3167368757,3252311213,3264473839,
  3945199542,2633951730,4018396893,3337992419,3387874784,3400037406,
  8589934591,2769515304,8589934591,8589934591,8589934591,8589934591,
  8589934591,8589934591,8589934591,8589934591] : List ℕ)[d]?.getD 0

def constant (k : ℕ) : Wires :=
  (List.range 33).map fun j => if k.testBit j then Net.valid else 0

theorem constant_eq {k : ℕ} (small : k < 2^33) (i : I) :
    bitsAt i.val (constant k) = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [read_bit,constant,Net.get]
  by_cases hj : j < 33
  · rw [List.getElem?_eq_getElem (by simp [hj]),Option.getD_some,List.getElem_map,
      List.getElem_range]
    have v : Net.valid.testBit i.val := by
      rw [Net.valid,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
    cases e : k.testBit j <;> simp [v]
  · have z := Nat.testBit_mod_two_pow k 33 j
    rw [Nat.mod_eq_of_lt small,decide_eq_false hj,Bool.false_and] at z
    rw [List.getElem?_eq_none (by rw [List.length_map,List.length_range]; omega),z]
    simp

def below (k : ℕ) := activeWord &&& cmp (constant k) cols 0

theorem below_iff {k : ℕ} (small : k < 2^33) (i : I) :
    (below k).testBit i.val ↔ Active table i ∧ price i < k := by
  rw [below,Nat.testBit_and,Bool.and_eq_true,← active_iff,cmp_eq,constant_eq small,
    Nat.zero_testBit,← price_eq]
  apply and_congr_right
  intro _
  rw [or_iff_left (fun h => Bool.false_ne_true h.2), Int.ofNat_lt]

theorem floors_checked : (List.range 28).all (fun d =>
    decide (2235154196 ≤ floorAt d ∧ floorAt d < 2^33) &&
    ((below (floorAt d) &&& maskFor d counts27) == 0)) := by decide +kernel

theorem dim_lt (i : I) : dim i < 28 := by
  have h := Finset.card_lt_univ_of_notMem (exterior_free i)
  rw [Fintype.card_fin] at h
  exact h

theorem floor_bound {i : I} (a : Active table i) :
    2235154196 ≤ (floorAt (dim i) : ℤ) ∧ (floorAt (dim i) : ℤ) ≤ price i := by
  have h := List.all_eq_true.mp floors_checked _ (List.mem_range.mpr (dim_lt i))
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨by omega,le_of_not_gt ?_⟩
  intro low
  have hit := (below_iff h.1.2 i).mpr ⟨a,low⟩
  have e := congrArg (fun x : ℕ => x.testBit i.val) h.2
  rw [Nat.testBit_and,hit,maskFor_eq _ _ _ i.isLt,cardinality,dim,decide_eq_true rfl,
    Nat.zero_testBit] at e
  contradiction

def selected (k : ℕ) := Finset.univ.filter (fun i : I => (below k).testBit i.val)

theorem selected_card (k : ℕ) : (selected k).card = popWord (below k) := by
  rw [selected,Finset.card_filter,popWord_eq,← Fin.sum_univ_eq_sum_range (bit (below k))]
  rfl

def first := selected 3390984447
def second := selected 3968899572

theorem first_card : first.card = 1187 := by
  rw [first,selected_card]
  decide +kernel

theorem second_card : second.card = 5830 := by
  rw [second,selected_card]
  decide +kernel

theorem mem_first (i : I) : i ∈ first ↔ Active table i ∧ 3 * price i < W := by
  rw [first,selected,Finset.mem_filter, and_iff_right (Finset.mem_univ _),
    below_iff (by decide), Descent.W]
  apply and_congr_right
  intro _
  omega

theorem mem_second {i j : I} (a : Active table i) (b : Active table j)
    (h : price i + 2 * price j < W) : j ∈ second := by
  rw [second,selected,Finset.mem_filter,and_iff_right (Finset.mem_univ _),
    below_iff (by decide)]
  have f := floor_bound a
  unfold Descent.W at h
  exact ⟨b,by omega⟩

end FP.Three.PairCheck

