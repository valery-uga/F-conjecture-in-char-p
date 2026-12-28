import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
theorem chunk0 : run 4 7 0 0 = true := by decide +kernel
end FP.Seven.Packed
