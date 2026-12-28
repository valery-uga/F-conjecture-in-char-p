import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
set_option Elab.async false
private theorem sub7_0 : run 3 9 4 0 = true := by decide +kernel
private theorem sub7_1 : run 3 8 5 0 = true := by decide +kernel
private theorem sub7_2 : run 3 8 4 1 = true := by decide +kernel
private theorem sub7_3 : run 3 8 4 0 = true := by decide +kernel
theorem chunk7 : run 4 4 2 0 = true := by
  rw [run]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sub7_0,sub7_1⟩,sub7_2⟩,sub7_3⟩
end FP.Seven.Packed
