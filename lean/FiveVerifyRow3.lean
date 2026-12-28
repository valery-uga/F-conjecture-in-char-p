import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d3 : Data := fiveSparse "five_row_256467318027.bin"
theorem stamped3 : stamp d3.1 = d3.2 := by decide +kernel
theorem row3 : Row 256467318027 :=
  sound d3 (by decide) stamped3 (by decide +kernel)

end FP.Five.Verify.All
