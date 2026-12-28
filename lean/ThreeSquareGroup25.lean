import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def hint25 : Wires := routeHints 25
theorem lane25 : mixedCheck 25 hint25 := by decide +kernel
def hint26 : Wires := routeHints 26
theorem lane26 : mixedCheck 26 hint26 := by decide +kernel
end FP.Three.Net
