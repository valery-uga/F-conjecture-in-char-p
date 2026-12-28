import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
set_option Elab.async false
private theorem sub13_0 : run 3 9 2 0 = true := by decide +kernel
private theorem sub13_1 : run 3 8 3 0 = true := by decide +kernel
private theorem sub13_2 : run 3 8 2 1 = true := by decide +kernel
private theorem sub13_3 : run 3 8 2 0 = true := by decide +kernel
theorem chunk13 : run 4 4 1 0 = true := by
  rw [run]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sub13_0,sub13_1⟩,sub13_2⟩,sub13_3⟩
end FP.Seven.Packed
