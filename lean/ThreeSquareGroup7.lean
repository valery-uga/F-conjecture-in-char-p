import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def hint7 : Wires := routeHints 7
theorem lane7 : mixedCheck 7 hint7 := by decide +kernel
def hint8 : Wires := routeHints 8
theorem lane8 : mixedCheck 8 hint8 := by decide +kernel
def hint9 : Wires := routeHints 9
theorem lane9 : mixedCheck 9 hint9 := by decide +kernel
def hint10 : Wires := routeHints 10
theorem lane10 : mixedCheck 10 hint10 := by decide +kernel
def hint11 : Wires := routeHints 11
theorem lane11 : mixedCheck 11 hint11 := by decide +kernel
def hint12 : Wires := routeHints 12
theorem lane12 : mixedCheck 12 hint12 := by decide +kernel
end FP.Three.Net
