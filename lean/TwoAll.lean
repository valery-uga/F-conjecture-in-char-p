import TwoCase00
import TwoCase01
import TwoCase02
import TwoCase03
import TwoCase04
import TwoCase05
import TwoCase06
import TwoCase07
import TwoCase08
import TwoCase09
import TwoCase10
import TwoCase11
import TwoCase12
set_option maxRecDepth 50000
set_option maxHeartbeats 600000000
set_option Elab.async false
namespace FP.Two

theorem certificates (i j : I) (h : i ≤ j) : ∃ c, check D i j c = true := by
  fin_cases i
  · exact row0 j h
  · exact row1 j h
  · exact row2 j h
  · exact row3 j h
  · exact row4 j h
  · exact row5 j h
  · exact row6 j h
  · exact row7 j h
  · exact row8 j h
  · exact row9 j h
  · exact row10 j h
  · exact row11 j h
  · exact row12 j h

end FP.Two
