import TableCrit13
import TableFast13
import TablePairSweep

namespace FP.Table.Residual.Crit13
open FP.Table.Count.P13 FP.Table.Squares13 PairUnion

theorem allPairs13 : All d fast keep :=
  sweep_sound (by native_decide)

#print axioms allPairs13
end FP.Table.Residual.Crit13
