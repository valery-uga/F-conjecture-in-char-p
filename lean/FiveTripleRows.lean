import FiveTriplePacked
namespace FP.Five.Test.Triple.Packed
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000
private theorem checked0 : Row 0 := by decide +kernel
private theorem checked1 : Row 1 := by decide +kernel
private theorem checked2 : Row 2 := by decide +kernel
private theorem checked3 : Row 3 := by decide +kernel
private theorem checked4 : Row 4 := by decide +kernel
private theorem checked5 : Row 5 := by decide +kernel
private theorem checked6 : Row 6 := by decide +kernel
private theorem checked7 : Row 7 := by decide +kernel
private theorem checked8 : Row 8 := by decide +kernel
private theorem checked9 : Row 9 := by decide +kernel
private theorem checked10 : Row 10 := by decide +kernel
private theorem checked11 : Row 11 := by decide +kernel
private theorem checked12 : Row 12 := by decide +kernel
private theorem checked13 : Row 13 := by decide +kernel
private theorem checked14 : Row 14 := by decide +kernel
private theorem checked15 : Row 15 := by decide +kernel
private theorem checked16 : Row 16 := by decide +kernel
private theorem checked17 : Row 17 := by decide +kernel
private theorem checked18 : Row 18 := by decide +kernel
private theorem checked19 : Row 19 := by decide +kernel
private theorem checked20 : Row 20 := by decide +kernel
private theorem checked21 : Row 21 := by decide +kernel
private theorem checked22 : Row 22 := by decide +kernel
private theorem checked23 : Row 23 := by decide +kernel

theorem rows : ∀ i, Row i := by
  intro i
  fin_cases i
  · exact checked0
  · exact checked1
  · exact checked2
  · exact checked3
  · exact checked4
  · exact checked5
  · exact checked6
  · exact checked7
  · exact checked8
  · exact checked9
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23

end FP.Five.Test.Triple.Packed
