import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d5 : Data := fiveSparse "five_row_368718335627.bin"
theorem stamped5 : stamp d5.1 = d5.2 := by decide +kernel
theorem row5 : Row 368718335627 :=
  sound d5 (by decide) stamped5 (by decide +kernel)

end FP.Five.Verify.All
