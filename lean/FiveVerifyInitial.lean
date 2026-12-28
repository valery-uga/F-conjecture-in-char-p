import FiveVerifyCase0
import FiveVerifyCase1
import FiveVerifyCase2

namespace FP.Five.Verify.Batch

theorem initial (i j : I) (h : i ≤ j) (hj : j.val < 72) (q : G) (e : Bool) : Pair i j q e := by
  have a : i.val ≤ j.val := h
  by_cases l : i.val < 36
  · by_cases m : j.val < 36
    · exact batch0 i j (by omega) l (by omega) m q e
    · exact batch1 i j (by omega) l (by omega) hj q e
  · exact batch2 i j (by omega) (by omega) (by omega) hj q e

end FP.Five.Verify.Batch
