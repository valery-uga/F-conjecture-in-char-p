import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p8 : Packet := fivePacket "five_verify_36_144_36_36.bin"
theorem batch8 : Rectangle 36 144 36 36 :=
  check (p := p8) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
