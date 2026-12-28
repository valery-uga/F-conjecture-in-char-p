import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d12 : Data := fiveSparse "five_row_187747841291.bin"
theorem stamped12 : stamp d12.1 = d12.2 := by decide +kernel
theorem row12 : Bound 187747841291 15086 :=
  bound (r:=15086) d12 (by decide) (by decide) stamped12 (by decide +kernel)

end FP.Five.Verify.All
