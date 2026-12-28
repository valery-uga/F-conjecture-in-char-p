import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d6 : Data := fiveSparse "five_row_368718334091.bin"
theorem stamped6 : stamp d6.1 = d6.2 := by decide +kernel
theorem row6 : Row 368718334091 :=
  sound d6 (by decide) stamped6 (by decide +kernel)

end FP.Five.Verify.All
