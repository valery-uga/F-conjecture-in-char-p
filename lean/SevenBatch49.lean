import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
set_option Elab.async false
private theorem sub49_0 : run 3 5 2 0 = true := by decide +kernel
private theorem sub49_1 : run 3 4 3 0 = true := by decide +kernel
private theorem sub49_2 : run 3 4 2 1 = true := by decide +kernel
private theorem sub49_3 : run 3 4 2 0 = true := by decide +kernel
theorem chunk49 : run 4 2 1 0 = true := by
  rw [run]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sub49_0,sub49_1⟩,sub49_2⟩,sub49_3⟩
end FP.Seven.Packed
