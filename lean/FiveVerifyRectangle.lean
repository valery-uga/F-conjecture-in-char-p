import FiveVerifyInitial
import FiveVerifyCase3
import FiveVerifyCase4
import FiveVerifyCase5
import FiveVerifyCase6
import FiveVerifyCase7
import FiveVerifyCase8
import FiveVerifyCase9
import FiveVerifyCase10

namespace FP.Five.Verify.Batch

theorem early (i j : I) (h : i ≤ j) (hi : i.val < 72) (hj : j.val < 216) (q : G) (e : Bool) :
    Pair i j q e := by
  by_cases v : j.val < 72
  · exact initial i j h v q e
  by_cases r : j.val < 108
  · by_cases l : i.val < 36
    · exact batch3 i j (by omega) l (by omega) r q e
    · exact batch4 i j (by omega) hi (by omega) r q e
  by_cases s : j.val < 144
  · by_cases l : i.val < 36
    · exact batch5 i j (by omega) l (by omega) s q e
    · exact batch6 i j (by omega) hi (by omega) s q e
  by_cases t : j.val < 180
  · by_cases l : i.val < 36
    · exact batch7 i j (by omega) l (by omega) t q e
    · exact batch8 i j (by omega) hi (by omega) t q e
  by_cases l : i.val < 36
  · exact batch9 i j (by omega) l (by omega) hj q e
  · exact batch10 i j (by omega) hi (by omega) hj q e

end FP.Five.Verify.Batch
