import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p7 : Packet := fivePacket "five_verify_0_144_36_36.bin"
theorem batch7 : Rectangle 0 144 36 36 :=
  check (p := p7) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
