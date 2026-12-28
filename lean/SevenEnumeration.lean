import SevenBatch00
import SevenBatch01
import SevenBatch03
import SevenBatch04
import SevenBatch05
import SevenBatch06
import SevenBatch07
import SevenBatch12
import SevenBatch13
import SevenBatch15
import SevenBatch48
import SevenBatch49
import SevenBatch51
import SevenBatch60
import SevenBatch63

/-!
The index of a chunk is a three-digit base-four prefix in the recursion
of SevenDriver.lean. Its three binary masks fix the cells of the three
highest labels. Fifteen prefixes satisfy a ≥ b ≥ c. Each such case
occupies a separate file to bound the kernel memory of a sequential build.
The other prefixes violate this ordering regardless of the four remaining
digits, and the same kernel check below dismisses them immediately.
-/
namespace FP.Seven.Packed
set_option maxRecDepth 4096
set_option maxHeartbeats 50000000
private theorem chunk2 : run 4 6 0 1 = true := by decide +kernel
private theorem chunk8 : run 4 5 0 2 = true := by decide +kernel
private theorem chunk9 : run 4 4 1 2 = true := by decide +kernel
private theorem chunk10 : run 4 4 0 3 = true := by decide +kernel
private theorem chunk11 : run 4 4 0 2 = true := by decide +kernel
private theorem chunk14 : run 4 4 0 1 = true := by decide +kernel
private theorem chunk16 : run 4 3 4 0 = true := by decide +kernel
private theorem chunk17 : run 4 2 5 0 = true := by decide +kernel
private theorem chunk18 : run 4 2 4 1 = true := by decide +kernel
private theorem chunk19 : run 4 2 4 0 = true := by decide +kernel
private theorem chunk20 : run 4 1 6 0 = true := by decide +kernel
private theorem chunk21 : run 4 0 7 0 = true := by decide +kernel
private theorem chunk22 : run 4 0 6 1 = true := by decide +kernel
private theorem chunk23 : run 4 0 6 0 = true := by decide +kernel
private theorem chunk24 : run 4 1 4 2 = true := by decide +kernel
private theorem chunk25 : run 4 0 5 2 = true := by decide +kernel
private theorem chunk26 : run 4 0 4 3 = true := by decide +kernel
private theorem chunk27 : run 4 0 4 2 = true := by decide +kernel
private theorem chunk28 : run 4 1 4 0 = true := by decide +kernel
private theorem chunk29 : run 4 0 5 0 = true := by decide +kernel
private theorem chunk30 : run 4 0 4 1 = true := by decide +kernel
private theorem chunk31 : run 4 0 4 0 = true := by decide +kernel
private theorem chunk32 : run 4 3 0 4 = true := by decide +kernel
private theorem chunk33 : run 4 2 1 4 = true := by decide +kernel
private theorem chunk34 : run 4 2 0 5 = true := by decide +kernel
private theorem chunk35 : run 4 2 0 4 = true := by decide +kernel
private theorem chunk36 : run 4 1 2 4 = true := by decide +kernel
private theorem chunk37 : run 4 0 3 4 = true := by decide +kernel
private theorem chunk38 : run 4 0 2 5 = true := by decide +kernel
private theorem chunk39 : run 4 0 2 4 = true := by decide +kernel
private theorem chunk40 : run 4 1 0 6 = true := by decide +kernel
private theorem chunk41 : run 4 0 1 6 = true := by decide +kernel
private theorem chunk42 : run 4 0 0 7 = true := by decide +kernel
private theorem chunk43 : run 4 0 0 6 = true := by decide +kernel
private theorem chunk44 : run 4 1 0 4 = true := by decide +kernel
private theorem chunk45 : run 4 0 1 4 = true := by decide +kernel
private theorem chunk46 : run 4 0 0 5 = true := by decide +kernel
private theorem chunk47 : run 4 0 0 4 = true := by decide +kernel
private theorem chunk50 : run 4 2 0 1 = true := by decide +kernel
private theorem chunk52 : run 4 1 2 0 = true := by decide +kernel
private theorem chunk53 : run 4 0 3 0 = true := by decide +kernel
private theorem chunk54 : run 4 0 2 1 = true := by decide +kernel
private theorem chunk55 : run 4 0 2 0 = true := by decide +kernel
private theorem chunk56 : run 4 1 0 2 = true := by decide +kernel
private theorem chunk57 : run 4 0 1 2 = true := by decide +kernel
private theorem chunk58 : run 4 0 0 3 = true := by decide +kernel
private theorem chunk59 : run 4 0 0 2 = true := by decide +kernel
private theorem chunk61 : run 4 0 1 0 = true := by decide +kernel
private theorem chunk62 : run 4 0 0 1 = true := by decide +kernel

theorem enumeration : run 7 0 0 0 = true := by
  have glue (t a b c : ℕ) (ha : run t (2*a+1) (2*b) (2*c) = true)
      (hb : run t (2*a) (2*b+1) (2*c) = true) (hc : run t (2*a) (2*b) (2*c+1) = true)
      (hd : run t (2*a) (2*b) (2*c) = true) : run (t+1) a b c = true := by
    simp only [run,ha,hb,hc,hd,Bool.and_true]
  exact glue 6 0 0 0
    (glue 5 1 0 0
      (glue 4 3 0 0 chunk0 chunk1 chunk2 chunk3)
      (glue 4 2 1 0 chunk4 chunk5 chunk6 chunk7)
      (glue 4 2 0 1 chunk8 chunk9 chunk10 chunk11)
      (glue 4 2 0 0 chunk12 chunk13 chunk14 chunk15))
    (glue 5 0 1 0
      (glue 4 1 2 0 chunk16 chunk17 chunk18 chunk19)
      (glue 4 0 3 0 chunk20 chunk21 chunk22 chunk23)
      (glue 4 0 2 1 chunk24 chunk25 chunk26 chunk27)
      (glue 4 0 2 0 chunk28 chunk29 chunk30 chunk31))
    (glue 5 0 0 1
      (glue 4 1 0 2 chunk32 chunk33 chunk34 chunk35)
      (glue 4 0 1 2 chunk36 chunk37 chunk38 chunk39)
      (glue 4 0 0 3 chunk40 chunk41 chunk42 chunk43)
      (glue 4 0 0 2 chunk44 chunk45 chunk46 chunk47))
    (glue 5 0 0 0
      (glue 4 1 0 0 chunk48 chunk49 chunk50 chunk51)
      (glue 4 0 1 0 chunk52 chunk53 chunk54 chunk55)
      (glue 4 0 0 1 chunk56 chunk57 chunk58 chunk59)
      (glue 4 0 0 0 chunk60 chunk61 chunk62 chunk63))
end FP.Seven.Packed
