import TwoOrbits
import TwoTest
import Mathlib.Tactic.FinCases
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two
def D : Table := ![R0, R1, R2, R3, R4, R5, R6, R7, R8, R9, R10, R11, R12]

theorem valid : ∀ i, (D i).ok P Q := by
  intro i
  fin_cases i
  · exact ok0
  · exact ok1
  · exact ok2
  · exact ok3
  · exact ok4
  · exact ok5
  · exact ok6
  · exact ok7
  · exact ok8
  · exact ok9
  · exact ok10
  · exact ok11
  · exact ok12

theorem radii : ∀ i, 6 ≤ (D i).r ∧ (D i).r ≤ 33 := by decide +kernel

end FP.Two
