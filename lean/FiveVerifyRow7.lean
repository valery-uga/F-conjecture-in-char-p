import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d7 : Data := fiveSparse "five_row_730793293684.bin"
theorem stamped7 : stamp d7.1 = d7.2 := by decide +kernel
theorem row7 : Row 730793293684 :=
  sound d7 (by decide) stamped7 (by decide +kernel)

end FP.Five.Verify.All
