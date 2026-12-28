import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def hint19 : Wires := routeHints 19
theorem lane19 : mixedCheck 19 hint19 := by decide +kernel
def hint20 : Wires := routeHints 20
theorem lane20 : mixedCheck 20 hint20 := by decide +kernel
def hint21 : Wires := routeHints 21
theorem lane21 : mixedCheck 21 hint21 := by decide +kernel
def hint22 : Wires := routeHints 22
theorem lane22 : mixedCheck 22 hint22 := by decide +kernel
def hint23 : Wires := routeHints 23
theorem lane23 : mixedCheck 23 hint23 := by decide +kernel
def hint24 : Wires := routeHints 24
theorem lane24 : mixedCheck 24 hint24 := by decide +kernel
end FP.Three.Net
