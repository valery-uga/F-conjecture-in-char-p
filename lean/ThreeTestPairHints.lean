import Mathlib.Tactic.IntervalCases
import ThreeTestPairRead

/-!
Seven simultaneous sets of price lookups for the selected list of 7,820
pairs. Each list is padded by empty masks. No assumption on completeness
of the list enters these lookup results.
-/
namespace FP.Three.Net

def pairX : Wires := readPairSide 0
def pairY : Wires := readPairSide 1

def pairHints : ℕ → Wires
| 0 => pairNetwork 0
| 1 => pairNetwork 1
| 2 => pairNetwork 2
| 3 => pairNetwork 3
| 4 => pairNetwork 4
| 5 => pairNetwork 5
| 6 => pairNetwork 6
| _ => []

def pairTargets : ℕ → Wires
| 0 => pairX
| 1 => pairY
| 2 => (List.range 27).map fun j => get pairX j ^^^ get pairY j
| 3 => (List.range 27).map fun j => get pairX j &&& get pairY j
| 4 => (List.range 27).map fun j => get pairX j ^^^ (get pairX j &&& get pairY j)
| 5 => (List.range 27).map fun j => get pairY j ^^^ (get pairX j &&& get pairY j)
| 6 => (List.range 27).map fun j => get pairX j ||| get pairY j
| _ => []

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000
theorem route0 : routeOKGeneric (pairTargets 0) (pairHints 0) := by decide +kernel
theorem route1 : routeOKGeneric (pairTargets 1) (pairHints 1) := by decide +kernel
theorem route2 : routeOKGeneric (pairTargets 2) (pairHints 2) := by decide +kernel
theorem route3 : routeOKGeneric (pairTargets 3) (pairHints 3) := by decide +kernel
theorem route4 : routeOKGeneric (pairTargets 4) (pairHints 4) := by decide +kernel
theorem route5 : routeOKGeneric (pairTargets 5) (pairHints 5) := by decide +kernel
theorem route6 : routeOKGeneric (pairTargets 6) (pairHints 6) := by decide +kernel

theorem pair_routes (n : ℕ) (h : n < 7) :
    routeOKGeneric (pairTargets n) (pairHints n) := by
  interval_cases n
  · exact route0
  · exact route1
  · exact route2
  · exact route3
  · exact route4
  · exact route5
  · exact route6

theorem pair_cost (n : ℕ) (h : n < 7) (i : ℕ) (hi : i < 64200) :
    (bitsAt i (edgeValues (pairHints n)) : ℤ) = table.h (picture (pairTargets n) i) :=
  lookup_cost _ _ i hi (pair_routes n h)

end FP.Three.Net
