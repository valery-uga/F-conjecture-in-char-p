import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p10 : Packet := fivePacket "five_verify_36_180_36_36.bin"
theorem batch10 : Rectangle 36 180 36 36 :=
  check (p := p10) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
