import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
set_option Elab.async false
private theorem sub4_0 : run 3 11 4 0 = true := by decide +kernel
private theorem sub4_1 : run 3 10 5 0 = true := by decide +kernel
private theorem sub4_2 : run 3 10 4 1 = true := by decide +kernel
private theorem sub4_3 : run 3 10 4 0 = true := by decide +kernel
theorem chunk4 : run 4 5 2 0 = true := by
  rw [run]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sub4_0,sub4_1⟩,sub4_2⟩,sub4_3⟩
end FP.Seven.Packed
