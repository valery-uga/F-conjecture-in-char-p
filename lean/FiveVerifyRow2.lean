import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d2 : Data := fiveSparse "five_row_843044309748.bin"
theorem stamped2 : stamp d2.1 = d2.2 := by decide +kernel
theorem row2 : Row 843044309748 :=
  sound d2 (by decide) stamped2 (by decide +kernel)

end FP.Five.Verify.All
