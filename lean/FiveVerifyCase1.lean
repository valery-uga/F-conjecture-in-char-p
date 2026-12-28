import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p1 : Packet := fivePacket "five_verify_0_36_36_36.bin"
theorem batch1 : Rectangle 0 36 36 36 :=
  check (p := p1) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
