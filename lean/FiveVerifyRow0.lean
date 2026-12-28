import FiveVerifyLong

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d0 : Data := fiveSparse "five_row_153388102923.bin"
theorem stamped0 : stamp d0.1 = d0.2 := by decide +kernel
theorem row0 : Row 153388102923 :=
  sound d0 (by decide) stamped0 (by decide +kernel)

end FP.Five.Verify.All
