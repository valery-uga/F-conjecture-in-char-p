import TableRepAccess13
import TableSquares13

namespace FP.Table.RepHeight.Access13
open FP.Table.Count FP.Table.Squares13
set_option maxRecDepth 24000
set_option maxHeartbeats 50000000

def slice (lo size : ℕ) (l : List ℕ) := l.map (fun m => (m >>> lo) % 2^size)

theorem bit_slice (l : List ℕ) {lo size x : ℕ} (h : lo ≤ x) (b : x < lo + size) :
    readBits (x-lo) (slice lo size l) = readBits x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [show slice lo size (a::l) = ((a >>> lo) % 2^size)::slice lo size l from rfl,
        readBits, readBits, ih, Nat.testBit_mod_two_pow,
        decide_eq_true (show x-lo < size by omega), Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le h]

theorem firstEq : firstPart = slice 0 2097152 planes := by decide +kernel
theorem secondEq : secondPart = slice 0 8388608 planes := by decide +kernel
theorem thirdEq : thirdPart = slice 22020096 1048576 planes := by decide +kernel
theorem fourthEq : fourthPart = slice 89456640 65536 planes := by decide +kernel

theorem correct {x y : ℕ} (h : acceptAt x y = true) : readBits x planes = y := by
  unfold acceptAt at h
  split at h
  · rename_i hlt
    rw [values_eq,firstEq,beq_iff_eq] at h
    exact (bit_slice planes (lo:=0) (size:=2097152) (x:=x) (by omega) (by omega)).symm.trans h
  · split at h
    · rename_i hlt
      rw [values_eq,secondEq,beq_iff_eq] at h
      exact (bit_slice planes (lo:=0) (size:=8388608) (x:=x) (by omega) (by omega)).symm.trans h
    · split at h
      · rename_i hlt
        rw [values_eq,thirdEq,beq_iff_eq] at h
        exact (bit_slice planes (lo:=22020096) (size:=1048576) (x:=x) (by omega) (by omega)).symm.trans h
      · split at h
        · rename_i hlt
          rw [values_eq,fourthEq,beq_iff_eq] at h
          exact (bit_slice planes (lo:=89456640) (size:=65536) (x:=x) (by omega) (by omega)).symm.trans h
        · contradiction

end FP.Table.RepHeight.Access13
