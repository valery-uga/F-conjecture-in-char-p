import TableCrit11
import TableFast11
import TablePairSweep

namespace FP.Table.Residual.Crit11
open FP.Table.Count.P11 FP.Table.Squares11 PairUnion

theorem allPairs : All d fast keep :=
  sweep_sound (by native_decide)

#print axioms allPairs
end FP.Table.Residual.Crit11
