import ThreeSquareSound

/-!
All neighbors of a set of finite labels occur as deletions, insertions
and the exterior toggle. To avoid a second family of 27 networks, read
insertions as deletions on the complementary finite mask, putting the
complement back before comparing prices.
-/
namespace FP.Three.Net
open Descent

def repeated (k : ℕ) : Wires :=
  (List.range 30).map fun j => if k.testBit j then valid else 0

theorem repeated_eq {k : ℕ} (small : k < 2^30) (i : I) : bitsAt i.val (repeated k) = k := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [read_bit,repeated,get]
  by_cases hj : j < 30
  · rw [List.getElem?_eq_getElem (by simp [hj]), Option.getD_some, List.getElem_map,
      List.getElem_range]
    have v : valid.testBit i.val := by
      rw [valid,Nat.testBit_two_pow_sub_one,decide_eq_true i.isLt]
    cases e : k.testBit j <;> simp [v]
  · have z := Nat.testBit_mod_two_pow k 30 j
    rw [Nat.mod_eq_of_lt small, decide_eq_false hj, Bool.false_and] at z
    rw [List.getElem?_eq_none (by rw [List.length_map,List.length_range]; omega),z]
    simp

def marginGate (v w : Wires) (k : ℕ) := cmp (add w (repeated k) 0) v 0

theorem marginGate_eq (v w : Wires) (k : ℕ) (small : k < 2^30) (r : I) :
    (marginGate v w k).testBit r.val ↔
      (bitsAt r.val v : ℤ) < bitsAt r.val w + (k : ℤ) := by
  rw [marginGate,cmp_eq,add_eq,repeated_eq small,Nat.zero_testBit]
  simp
  omega

def costs (b : Bool) : Wires := if b then opposite else cols
noncomputable def oriented (b : Bool) (X : S) :=
  if b then table.h (other X) else table.h X

theorem read_costs (b : Bool) (r : I) :
    (bitsAt r.val (costs b) : ℤ) = oriented b (rep r) := by
  cases b
  · exact (price_eq r).trans (table.price_rep r).symm
  · exact cost_reverse r

theorem oriented_inv (b : Bool) (g : G) (X : S) : oriented b (act g X) = oriented b X := by
  unfold oriented
  rw [← act_other,table.invariant,table.invariant]

theorem single_route (n : ℕ) (hn : n < 27) : routeOK n (hints n) := by
  have h : mixedCheck n (hints n) := by
    interval_cases n
    · exact lane0
    · exact lane1
    · exact lane2
    · exact lane3
    · exact lane4
    · exact lane5
    · exact lane6
    · exact lane7
    · exact lane8
    · exact lane9
    · exact lane10
    · exact lane11
    · exact lane12
    · exact lane13
    · exact lane14
    · exact lane15
    · exact lane16
    · exact lane17
    · exact lane18
    · exact lane19
    · exact lane20
    · exact lane21
    · exact lane22
    · exact lane23
    · exact lane24
    · exact lane25
    · exact lane26
  rw [mixedCheck,Bool.and_eq_true] at h
  exact h.1

def shiftCost (b : Bool) (j : ℕ) := (costs b).map (route (steps (hints j)))

theorem shift_price (b : Bool) (r : I) (x : V) (hx : x.val < 27) :
    (bitsAt r.val (shiftCost b x.val) : ℤ) = oriented b ((rep r).erase x) := by
  obtain ⟨j,e,g,h⟩ := orbit_output (single_route _ hx) r
  rw [clear_one r x hx] at h
  rw [shiftCost,e,read_costs,← h,oriented_inv]

def gateValue (b : Bool) (j : ℕ) : ℕ :=
  marginGate (costs b) (shiftCost b j) 373572660

theorem gateValue_eq (b : Bool) (r : I) (x : V) (hx : x.val < 27) :
    (gateValue b x.val).testBit r.val ↔
      oriented b (rep r) < oriented b ((rep r).erase x) + 373572660 := by
  rw [gateValue,marginGate_eq _ _ _ (by decide),read_costs,shift_price _ _ _ hx]
  rfl

open Lean Elab Term in
elab "candidateGate" i:num : term => do
  let a := mkRawNatLit (gateValue false i.getNat)
  let b := mkRawNatLit (gateValue true i.getNat)
  return mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat) a b

end FP.Three.Net
