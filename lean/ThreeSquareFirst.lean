import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
theorem complement_checked : routeOK 27 reverseHints := by decide +kernel
def hint0 : Wires := routeHints 0
theorem lane0 : mixedCheck 0 hint0 := by decide +kernel
end FP.Three.Net
