import TableCrit11
import TablePairProof
import TablePairSweep
import TableSquaresVerify11
import TableFast11

namespace FP.Table.Residual.Crit11
open Uniform Ties Blocks FP.Table.Count FP.Table.Count.P11
open FP.Table.Prime Moves Final Digits FP.Table.Squares11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "V" => Label (ZMod 11)
private theorem enough : 7 ≤ Fintype.card (ZMod 11) := by rw [order11];decide
local notation "E" => Odd.metric odd11 enough
local notation "T" => table11 (bits 11)

set_option maxHeartbeats 18000000
set_option maxRecDepth 18000

theorem cover (U : Mask V) (ord : (E).Ordinary U) (live : Live U)
    (cr : Critical height (T).M U) (sz : countLabels U ≤ 9) : Classified 11 U keep := by
  have cv := reach verify (by decide) (by decide +kernel) mass allRows sz
    (show coeff11 (Lookup.rank (bits 11) Gen U) ≠ 0 from nonzero ord live cr)
  refine classify (e:=E) (t:=T) verify (f:=fast) (limit:=2097152) ?_ Squares11.invariant filtered ord cr cv
  intro X _
  exact fast_eq X

theorem zero (tests : PairUnion.All d fast keep)
    (U : Mask V) (ord : (E).Ordinary U) (R : Mask V) (hr : sub R U)
    (B : Mask V) (hb : sub B R) :
    Loop.Global.Residual height (opposite U) (minus U R) B (minus R B) := by
  refine sorted_zero (e:=E) (t:=T) squares ?_ ?_ U ord R hr B hb
  · exact height_empty _ initial _ _ _ _ _ _ _ first11
  · exact fun _ _ _ => PairUnion.sufficient (e:=E) (t:=T) verify fast_eq
      Squares11.invariant cover (by decide) (by decide +kernel) tests

#print axioms zero
end FP.Table.Residual.Crit11
