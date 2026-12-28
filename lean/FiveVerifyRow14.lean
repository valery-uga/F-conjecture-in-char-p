import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d14 : Data := fiveSparse "five_row_730793293172.bin"
theorem stamped14 : stamp d14.1 = d14.2 := by decide +kernel
theorem row14 : Bound 730793293172 15086 :=
  bound (r:=15086) d14 (by decide) (by decide) stamped14 (by decide +kernel)

end FP.Five.Verify.All
