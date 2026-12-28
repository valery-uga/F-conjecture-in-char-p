import ThreeSquareDouble
import ThreeSquareRoute
import ThreeSquarePrices

/-!
A certificate for lookups of an arbitrary vector of target masks.
The columns in target are the 27 bit planes of the finite masks, with
the least significant bit (finite label zero) in the first column.
-/
namespace FP.Three.Net
open Descent Rank.Cubic

def routeOKGeneric (target u : Wires) : Bool :=
  let v := steps u
  (route v valid &&& valid == valid) &&
  (((List.range 27).map (fun k => route v (plane k))) ==
    relabelAll (generators.zip (u.drop 78)) target)

set_option exponentiation.threshold 65000 in
private theorem lookup_bound (k : ℕ) (h : valid.testBit k) : k < 64200 := by
  exact of_decide_eq_true ((Nat.testBit_two_pow_sub_one 64200 k).symm.trans h)

theorem generic_output {target u : Wires} (ok : routeOKGeneric target u) (i : I) :
    ∃ j : I, (∀ a : Wires, bitsAt i.val (a.map (route (steps u))) = bitsAt j.val a) ∧
    ∃ g : G, act g (rep j) = picture target i.val := by
  rw [routeOKGeneric, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at ok
  have v : valid.testBit i.val := by
    rw [valid, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
  have e := congrArg (fun a : ℕ => a.testBit i.val) ok.1
  rw [Nat.testBit_and,v,Bool.and_true] at e
  obtain ⟨k,hk,src⟩ := route_row (steps u) valid i.val e
  let j : I := ⟨k,lookup_bound k hk⟩
  refine ⟨j,bitsAt_route src,?_⟩
  obtain ⟨g,hg⟩ := act_chain (generators.zip (u.drop 78)) target i.val
    (fun t ht => (List.of_mem_zip ht).1)
  rw [← ok.2] at hg
  have mask : picture ((List.range 27).map (fun t => route (steps u) (plane t))) i.val =
      rep j := by
    ext x
    rcases cases_label x with rfl|⟨a,rfl⟩
    · simp [exterior_free]
    · rw [pic_encode, get, List.getElem?_eq_getElem (by simp [encsmall]),
        Option.getD_some,List.getElem_map,List.getElem_range,src,membership]
      exact Bool.eq_iff_iff.mp (plane_eq j _ (encsmall _))
  rw [mask] at hg
  exact ⟨g,hg⟩

theorem lookup_cost (target u : Wires) (i : ℕ) (hi : i < 64200)
    (ok : routeOKGeneric target u) :
    (bitsAt i (edgeValues u) : ℤ) = table.h (picture target i) := by
  obtain ⟨j,eq,g,hg⟩ := generic_output ok ⟨i,hi⟩
  change act g (rep j) = picture target i at hg
  have h := eq cols
  change bitsAt i (edgeValues u) = bitsAt j.val cols at h
  rw [h,price_eq,← hg,table.invariant,table.price_rep]

end FP.Three.Net
