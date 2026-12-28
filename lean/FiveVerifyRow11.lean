import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d11 : Data := fiveSparse "five_row_368718335115.bin"
theorem stamped11 : stamp d11.1 = d11.2 := by decide +kernel
theorem row11 : Bound 368718335115 15086 :=
  bound (r:=15086) d11 (by decide) (by decide) stamped11 (by decide +kernel)

end FP.Five.Verify.All
