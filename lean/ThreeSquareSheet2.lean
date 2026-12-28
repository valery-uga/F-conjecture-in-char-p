import ThreeSquareDouble
import ThreeSquareFirst
import ThreeSquareGroup1
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def trial1 : Wires := doubleHints 1
theorem square1 : finiteCheck 0 2 hint0 hint2 trial1 := by decide +kernel
def trial2 : Wires := doubleHints 2
theorem square2 : finiteCheck 1 2 hint1 hint2 trial2 := by decide +kernel
def trial3 : Wires := doubleHints 3
theorem square3 : finiteCheck 0 3 hint0 hint3 trial3 := by decide +kernel
def trial4 : Wires := doubleHints 4
theorem square4 : finiteCheck 1 3 hint1 hint3 trial4 := by decide +kernel
def trial5 : Wires := doubleHints 5
theorem square5 : finiteCheck 2 3 hint2 hint3 trial5 := by decide +kernel
end FP.Three.Net
