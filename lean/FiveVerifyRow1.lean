import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d1 : Data := fiveSparse "five_row_946123524852.bin"
theorem stamped1 : stamp d1.1 = d1.2 := by decide +kernel
theorem row1 : Row 946123524852 :=
  sound d1 (by decide) stamped1 (by decide +kernel)

end FP.Five.Verify.All
