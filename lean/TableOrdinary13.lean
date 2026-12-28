import TableCrit13
import TablePairProof
import TablePairSweep
import TableSquaresVerify13
import TableFast13

namespace FP.Table.Residual.Crit13
open Uniform Ties Blocks FP.Table.Count FP.Table.Count.P13
open FP.Table.Prime Moves Final Digits FP.Table.Squares13
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩
local notation "V" => Label (ZMod 13)
private theorem enough : 7 ≤ Fintype.card (ZMod 13) := by rw [order13];decide
local notation "E" => Odd.metric odd13 enough
local notation "T" => table13 (bits 13)

set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

theorem fast_eq (X : Mask V) : fast ((bits 13).code X) = height X := by
  rw [fast_read,dense]

theorem cover (U : Mask V) (ord : (E).Ordinary U) (live : Live U)
    (cr : Critical height (T).M U) (sz : countLabels U ≤ 10) : Classified 13 U keep := by
  have cv := reach verify (by decide) (by decide +kernel) mass allRows sz
    (show coeff13 (Lookup.rank (bits 13) Gen U) ≠ 0 from nonzero ord live cr)
  refine classify (e:=E) (t:=T) verify (f:=smallHeight) (limit:=2097152) ?_ Squares13.invariant filtered ord cr cv
  intro X hx
  rw [small_eq _ hx]
  exact (dense X).symm

theorem zero (tests : PairUnion.All d fast keep)
    (U : Mask V) (ord : (E).Ordinary U) (R : Mask V) (hr : sub R U)
    (B : Mask V) (hb : sub B R) :
    Loop.Global.Residual height (opposite U) (minus U R) B (minus R B) := by
  refine sorted_zero (e:=E) (t:=T) squares ?_ ?_ U ord R hr B hb
  · exact height_empty _ initial _ _ _ _ _ _ _ first13
  · exact fun _ _ _ => PairUnion.sufficient (e:=E) (t:=T) verify fast_eq
      Squares13.invariant cover (by decide) (by decide +kernel) tests

#print axioms zero
end FP.Table.Residual.Crit13
