import RankCore
namespace FP.Rank

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000

def initial (w : ℕ) := denominators w ++ sections w

def bounded (A : ℕ → List Vec) : Bool :=
  (List.range 26).all fun w => (A w).all fun v => decide (v.length ≤ 27)

theorem checked_bounds : bounded initial ∧ bounded rows ∧ bounded augmented := by decide +kernel
theorem initial_rank : total initial = 488 := by decide +kernel
theorem unaugmented_rank : total rows = 499 := by decide +kernel
theorem augmented_rank : total augmented = 500 := by decide +kernel

end FP.Rank
