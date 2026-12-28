import ThreePairReduceRows

/-! The second center must cost at least as much as the first.
The following gaps in the prices of active rows improve its lower bound. -/
namespace FP.Three.PairCheck
open Descent Net

def gap (x y : ℕ) : ℕ :=
  match x,y with
  | 8,19 => 8589934591
  | 10,9 => 3256781151
  | 11,10 => 3292865827
  | 15,9 => 3338253566
  | 15,10 => 3366240423
  | 15,11 => 3422820856
  | 16,10 => 3397105773
  | 16,11 => 3422820856
  | 16,15 => 3825667266
  | _,13 => if 2633951730 < floorAt x then 3968514528 else 0
  | _,_ => 0

def nextAt (x y : ℕ) := max (gap x y) (max (floorAt x) (floorAt y))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem gaps_checked : (List.range 28).all (fun x => (List.range 28).all (fun y =>
    if gap x y = 0 then true else
    decide (gap x y < 2^33 ∧ floorAt x < 2^33) &&
    ((below (gap x y) &&& maskFor y counts27 &&& (Net.valid ^^^ below (floorAt x))) == 0))) := by
  decide +kernel

theorem gap_bound {i j : I} (a : Active table i) (b : Active table j)
    (o : ordered i j) : (nextAt (dim i) (dim j) : ℤ) ≤ price j := by
  have ai := floor_bound a
  have bj := floor_bound b
  have ord : price i ≤ price j := by unfold ordered at o; omega
  have check := List.all_eq_true.mp (List.all_eq_true.mp gaps_checked _
    (List.mem_range.mpr (dim_lt i))) _ (List.mem_range.mpr (dim_lt j))
  unfold nextAt
  rw [Nat.cast_max,Nat.cast_max]
  refine max_le ?_ (max_le (ai.2.trans ord) bj.2)
  by_cases g : gap (dim i) (dim j) = 0
  · omega
  rw [if_neg g,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at check
  by_contra! h
  have hit := (below_iff check.1.1 j).mpr ⟨b,h⟩
  have miss : (below (floorAt (dim i))).testBit j.val = false := by
    apply Bool.eq_false_iff.mpr
    intro high
    exact (not_lt_of_ge (ai.2.trans ord)) ((below_iff check.1.2 j).mp high).2
  have v : Net.valid.testBit j.val := by
    rw [Net.valid,Nat.testBit_two_pow_sub_one,decide_eq_true j.isLt]
  have e := congrArg (fun x : ℕ => x.testBit j.val) check.2
  rw [Nat.testBit_and,Nat.testBit_and,hit,maskFor_eq _ _ _ j.isLt,cardinality,
    show (rep j).card = dim j from rfl,decide_eq_true rfl,Nat.testBit_xor,v,miss,
    Nat.zero_testBit] at e
  contradiction

end FP.Three.PairCheck

