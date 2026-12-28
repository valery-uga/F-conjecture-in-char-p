import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d9 : Data := fiveSparse "five_row_877404048116.bin"
theorem stamped9 : stamp d9.1 = d9.2 := by decide +kernel
theorem row9 : Bound 877404048116 15086 :=
  bound (r:=15086) d9 (by decide) (by decide) stamped9 (by decide +kernel)

end FP.Five.Verify.All
