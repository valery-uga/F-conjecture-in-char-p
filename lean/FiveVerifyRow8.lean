import FiveVerifyFamilies

namespace FP.Five.Verify.All
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def d8 : Data := fiveSparse "five_row_222107579659.bin"
theorem stamped8 : stamp d8.1 = d8.2 := by decide +kernel
theorem row8 : Bound 222107579659 15086 :=
  bound (r:=15086) d8 (by decide) (by decide) stamped8 (by decide +kernel)

end FP.Five.Verify.All
