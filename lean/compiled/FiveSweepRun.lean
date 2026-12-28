import compiled.FiveSweep
import compiled.FiveSweepCore

/-! The single compiler-assisted arithmetic check of the remaining triples. -/
namespace FP.Five.Sweep

def inputs : Core.Input :=
  ⟨cells,p0,p1,p2,p3,p4,w0,w1,w2,keys,known⟩

set_option maxHeartbeats 0 in
theorem passed : Core.test inputs 590 = true := by native_decide


end FP.Five.Sweep
