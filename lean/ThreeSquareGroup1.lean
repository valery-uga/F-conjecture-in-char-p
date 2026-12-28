import ThreeSquareNet
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def hint1 : Wires := routeHints 1
theorem lane1 : mixedCheck 1 hint1 := by decide +kernel
def hint2 : Wires := routeHints 2
theorem lane2 : mixedCheck 2 hint2 := by decide +kernel
def hint3 : Wires := routeHints 3
theorem lane3 : mixedCheck 3 hint3 := by decide +kernel
def hint4 : Wires := routeHints 4
theorem lane4 : mixedCheck 4 hint4 := by decide +kernel
def hint5 : Wires := routeHints 5
theorem lane5 : mixedCheck 5 hint5 := by decide +kernel
def hint6 : Wires := routeHints 6
theorem lane6 : mixedCheck 6 hint6 := by decide +kernel
end FP.Three.Net
