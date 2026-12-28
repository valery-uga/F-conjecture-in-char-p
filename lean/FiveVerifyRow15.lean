import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d15 : Data := fiveSparse "five_row_368718334603.bin"
theorem stamped15 : stamp d15.1 = d15.2 := by decide +kernel
theorem row15 : Bound 368718334603 15086 :=
  bound (r:=15086) d15 (by decide) (by decide) stamped15 (by decide +kernel)

end FP.Five.Verify.All
