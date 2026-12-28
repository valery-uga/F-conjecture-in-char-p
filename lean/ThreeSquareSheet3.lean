import ThreeSquareEdges
namespace FP.Three.Net
set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
def trial6 : Wires := doubleHints 6
theorem square6 : packed 0 4 cache0 cache4 trial6 := by decide +kernel
def trial7 : Wires := doubleHints 7
theorem square7 : packed 1 4 cache1 cache4 trial7 := by decide +kernel
def trial8 : Wires := doubleHints 8
theorem square8 : packed 2 4 cache2 cache4 trial8 := by decide +kernel
def trial9 : Wires := doubleHints 9
theorem square9 : packed 3 4 cache3 cache4 trial9 := by decide +kernel
def trial10 : Wires := doubleHints 10
theorem square10 : packed 0 5 cache0 cache5 trial10 := by decide +kernel
def trial11 : Wires := doubleHints 11
theorem square11 : packed 1 5 cache1 cache5 trial11 := by decide +kernel
def trial12 : Wires := doubleHints 12
theorem square12 : packed 2 5 cache2 cache5 trial12 := by decide +kernel
def trial13 : Wires := doubleHints 13
theorem square13 : packed 3 5 cache3 cache5 trial13 := by decide +kernel
def trial14 : Wires := doubleHints 14
theorem square14 : packed 4 5 cache4 cache5 trial14 := by decide +kernel
end FP.Three.Net
