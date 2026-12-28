import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def hint13 : Wires := routeHints 13
theorem lane13 : mixedCheck 13 hint13 := by decide +kernel
def hint14 : Wires := routeHints 14
theorem lane14 : mixedCheck 14 hint14 := by decide +kernel
def hint15 : Wires := routeHints 15
theorem lane15 : mixedCheck 15 hint15 := by decide +kernel
def hint16 : Wires := routeHints 16
theorem lane16 : mixedCheck 16 hint16 := by decide +kernel
def hint17 : Wires := routeHints 17
theorem lane17 : mixedCheck 17 hint17 := by decide +kernel
def hint18 : Wires := routeHints 18
theorem lane18 : mixedCheck 18 hint18 := by decide +kernel
end FP.Three.Net
