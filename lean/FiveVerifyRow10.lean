import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d10 : Data := fiveSparse "five_row_730793292660.bin"
theorem stamped10 : stamp d10.1 = d10.2 := by decide +kernel
theorem row10 : Bound 730793292660 15086 :=
  bound (r:=15086) d10 (by decide) (by decide) stamped10 (by decide +kernel)

end FP.Five.Verify.All
