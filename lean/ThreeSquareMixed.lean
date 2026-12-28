import Mathlib.Tactic.IntervalCases
import ThreeSquareRoute
import ThreeSquarePrices
import ThreeSquareFirst
import ThreeSquareGroup1
import ThreeSquareGroup7
import ThreeSquareGroup13
import ThreeSquareGroup19
import ThreeSquareGroup25

/-!
The routed quantity in each lane is
  h(other X) - h(X) + 2^33 - 1.
Thus the mixed square is exactly a comparison with the corresponding
quantity in the lane for X with one label removed, plus its margin.
-/
namespace FP.Three.Net
open Descent Rank.Cubic

theorem clear_other (r : I) : picture (clear 27) r.val = other (rep r) := by
  ext x
  rcases cases_label x with rfl|⟨a,rfl⟩
  · simp [other]
  · rw [pic_encode, clear, get, List.getElem?_eq_getElem (by simp [encsmall]),
      Option.getD_some,List.getElem_map,List.getElem_range]
    simp [show valid.testBit r.val = true by rw [valid,Nat.testBit_two_pow_sub_one,decide_eq_true r.isLt],
      Nat.testBit_xor,other, encode_ne,membership,
      plane_eq r _ (encsmall _)]

theorem clear_one (r : I) (x : V) (hx : x.val < 27) :
    picture (clear x.val) r.val = (rep r).erase x := by
  ext y
  rcases cases_label y with rfl|⟨a,rfl⟩
  · simp [exterior_free]
  · rw [pic_encode, clear, get, List.getElem?_eq_getElem (by simp [encsmall]),
      Option.getD_some,List.getElem_map,List.getElem_range, if_neg (ne_of_lt hx),
      Finset.mem_erase,membership]
    by_cases e : (encode a).val = x.val
    · simp [Fin.ext e]
    · rw [if_neg e,plane_eq _ _ (encsmall _)]
      simp [show encode a ≠ x from fun h => e (congrArg Fin.val h)]

theorem cost_reverse (r : I) : (bitsAt r.val opposite : ℤ) = table.h (other (rep r)) := by
  obtain ⟨j,e,g,hg⟩ := orbit_output complement_checked r
  rw [opposite,e,price_eq,← clear_other,← hg,table.invariant,table.price_rep]

theorem imbalance_eq (r : I) :
    (bitsAt r.val imbalance : ℤ) = table.h (other (rep r)) - price r + 2^33 - 1 := by
  have v := inverted cols r
  rw [show cols.length = 33 by decide +kernel] at v
  have a := cost_reverse r
  have b := price_eq r
  rw [imbalance, add_eq, Nat.zero_testBit, if_neg Bool.false_ne_true]
  omega

theorem act_other (g : G) (X : S) : act g (other X) = other (act g X) := by
  rw [other,other,act_compl]
  simp only [act, Finset.map_insert,Equiv.toEmbedding_apply,perm_star]

theorem mixed_of_check {u : Wires} (r : I) (x : V) (mem : x ∈ rep r)
    (ok : mixedCheck x.val u) :
    table.h ((rep r).erase x) + table.h (other (rep r)) - price r -
      table.h (other ((rep r).erase x)) ≤ sigma ((rep r).card-1) := by
  obtain ⟨hx,hb⟩ := (Finset.mem_filter.mp mem).2
  rw [mixedCheck,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨j,eq,g,hg⟩ := orbit_output ok.1 r
  rw [clear_one r x hx] at hg
  have fail := congrArg (fun v : ℕ => v.testBit r.val) ok.2
  rw [Nat.testBit_and,plane_eq r x.val hx,hb,Bool.and_true,Nat.zero_testBit] at fail
  have le : bitsAt r.val imbalance ≤
      bitsAt r.val (add (imbalance.map (route (steps u))) (margins 1) 0) := by
    by_contra! h
    exact Bool.false_ne_true (fail.symm.trans ((cmp_eq _ _ _ _).mpr (.inl h)))
  rw [add_eq, eq, margins_eq, Nat.zero_testBit, if_neg Bool.false_ne_true] at le
  rw [← hg,← act_other,table.invariant,table.invariant,table.price_rep]
  have a := imbalance_eq r
  have b := imbalance_eq j
  have nn := sigma_nonneg ((rep r).card-1)
  omega

theorem checked_mixed (x : V) (hx : x.val < 27) : ∃ u, mixedCheck x.val u := by
  have h (j : ℕ) (le : j < 27) : ∃ u, mixedCheck j u := by
    interval_cases j
    · exact ⟨_,lane0⟩
    · exact ⟨_,lane1⟩
    · exact ⟨_,lane2⟩
    · exact ⟨_,lane3⟩
    · exact ⟨_,lane4⟩
    · exact ⟨_,lane5⟩
    · exact ⟨_,lane6⟩
    · exact ⟨_,lane7⟩
    · exact ⟨_,lane8⟩
    · exact ⟨_,lane9⟩
    · exact ⟨_,lane10⟩
    · exact ⟨_,lane11⟩
    · exact ⟨_,lane12⟩
    · exact ⟨_,lane13⟩
    · exact ⟨_,lane14⟩
    · exact ⟨_,lane15⟩
    · exact ⟨_,lane16⟩
    · exact ⟨_,lane17⟩
    · exact ⟨_,lane18⟩
    · exact ⟨_,lane19⟩
    · exact ⟨_,lane20⟩
    · exact ⟨_,lane21⟩
    · exact ⟨_,lane22⟩
    · exact ⟨_,lane23⟩
    · exact ⟨_,lane24⟩
    · exact ⟨_,lane25⟩
    · exact ⟨_,lane26⟩
  exact h _ hx

end FP.Three.Net

namespace FP.Three
open Descent
theorem mixed_verified (r : I) (x : V) (mem : x ∈ rep r) :
    table.h ((rep r).erase x) + table.h (other (rep r)) - price r -
      table.h (other ((rep r).erase x)) ≤ sigma ((rep r).card-1) := by
  obtain ⟨u,ok⟩ := Net.checked_mixed x (Finset.mem_filter.mp mem).2.1
  exact Net.mixed_of_check r x mem ok

theorem square_tests_of_finite (h : ∀ r i j, i ∈ rep r → j ∈ rep r → i < j →
    face table.h (rep r) i j ≤ sigma ((rep r).card-2)) : SquareTests table :=
  ⟨h,mixed_verified⟩

end FP.Three
