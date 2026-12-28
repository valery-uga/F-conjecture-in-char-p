import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d4 : Data := fiveSparse "five_row_730793292148.bin"
theorem stamped4 : stamp d4.1 = d4.2 := by decide +kernel
theorem row4 : Row 730793292148 :=
  sound d4 (by decide) stamped4 (by decide +kernel)

end FP.Five.Verify.All
