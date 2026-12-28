import ThreePairReduceCache
import ThreePairReducePacked

/-! Seven independent sets of prices, then two packed comparisons.
The second comparison tests that decreasing the bound to 136 would fail. -/
namespace FP.Three.PairCheck
open Net

set_option maxRecDepth 16384
set_option maxHeartbeats 20000000

def costs : ℕ → Wires
| 0 => pairColumns 0
| 1 => pairColumns 1
| 2 => pairColumns 2
| 3 => pairColumns 3
| 4 => pairColumns 4
| 5 => pairColumns 5
| 6 => pairColumns 6
| _ => []

theorem costs0 : edgeValues (pairHints 0) = costs 0 := by decide +kernel
theorem costs1 : edgeValues (pairHints 1) = costs 1 := by decide +kernel
theorem costs2 : edgeValues (pairHints 2) = costs 2 := by decide +kernel
theorem costs3 : edgeValues (pairHints 3) = costs 3 := by decide +kernel
theorem costs4 : edgeValues (pairHints 4) = costs 4 := by decide +kernel
theorem costs5 : edgeValues (pairHints 5) = costs 5 := by decide +kernel
theorem costs6 : edgeValues (pairHints 6) = costs 6 := by decide +kernel

theorem price_at (n : ℕ) (h : n < 7) (i : ℕ) (hi : i < 64200) :
    (bitsAt i (costs n) : ℤ) = table.h (picture (pairTargets n) i) := by
  have e : edgeValues (pairHints n) = costs n := by
    interval_cases n
    · exact costs0
    · exact costs1
    · exact costs2
    · exact costs3
    · exact costs4
    · exact costs5
    · exact costs6
  rw [← e,pair_cost n h i hi]

theorem tested : violations costs Net.valid 7820 = 0 := by decide +kernel
theorem sharp : violations costs 0 7820 ≠ 0 := by decide +kernel

end FP.Three.PairCheck

