import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p9 : Packet := fivePacket "five_verify_0_180_36_36.bin"
theorem batch9 : Rectangle 0 180 36 36 :=
  check (p := p9) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
