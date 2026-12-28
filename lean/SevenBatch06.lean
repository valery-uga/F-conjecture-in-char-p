import SevenDriver
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
set_option Elab.async false
private theorem sub6_0 : run 3 9 4 2 = true := by decide +kernel
private theorem sub6_1 : run 3 8 5 2 = true := by decide +kernel
private theorem sub6_2 : run 3 8 4 3 = true := by decide +kernel
private theorem sub6_3 : run 3 8 4 2 = true := by decide +kernel
theorem chunk6 : run 4 4 2 1 = true := by
  rw [run]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨sub6_0,sub6_1⟩,sub6_2⟩,sub6_3⟩
end FP.Seven.Packed
