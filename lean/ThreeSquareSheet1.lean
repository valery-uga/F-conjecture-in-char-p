import ThreeSquareDouble
import ThreeSquareFirst
import ThreeSquareGroup1
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def trial0 : Wires := doubleHints 0
theorem square0 : finiteCheck 0 1 hint0 hint1 trial0 := by decide +kernel
end FP.Three.Net
