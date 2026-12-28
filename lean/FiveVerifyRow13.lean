import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d13 : Data := fiveSparse "five_row_911763786484.bin"
theorem stamped13 : stamp d13.1 = d13.2 := by decide +kernel
theorem row13 : Bound 911763786484 15086 :=
  bound (r:=15086) d13 (by decide) (by decide) stamped13 (by decide +kernel)

end FP.Five.Verify.All
