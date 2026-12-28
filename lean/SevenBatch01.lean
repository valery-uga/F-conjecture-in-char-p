import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
theorem chunk1 : run 4 6 1 0 = true := by decide +kernel
end FP.Seven.Packed
