import FiveVerifyFast

namespace FP.Five.Verify.Batch
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def p4 : Packet := fivePacket "five_verify_36_72_36_36.bin"
theorem batch4 : Rectangle 36 72 36 36 :=
  check (p := p4) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end FP.Five.Verify.Batch
