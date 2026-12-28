import compiled.FivePairData

namespace FP.Five.Compiled
set_option maxHeartbeats 0

def book : String := candidateIndices

theorem passed : run data book 395589 = true := by native_decide

end FP.Five.Compiled
