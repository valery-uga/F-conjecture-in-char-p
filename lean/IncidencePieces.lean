import Incidence
namespace FP.Uniform.Incidence
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
def candidates := chooseBits 4 (bits z17)
def valid := good (E17.filter fun t => t &&& z17 == t)
def pieceChunk (n : ℕ) := (((candidates.drop n).take 238).filter valid).length
def remCount (n : ℕ) := ((candidates.drop n).filter valid).length
theorem step (n : ℕ) : remCount n = pieceChunk n + remCount (238+n) := by
  unfold remCount pieceChunk
  rw [Nat.add_comm 238 n,← List.drop_drop,← List.length_append,← List.filter_append,
    List.take_append_drop]
theorem chunk0 : pieceChunk 0 = 15 := by decide +kernel
theorem chunk238 : pieceChunk 238 = 12 := by decide +kernel
theorem chunk476 : pieceChunk 476 = 14 := by decide +kernel
theorem chunk714 : pieceChunk 714 = 12 := by decide +kernel
theorem chunk952 : pieceChunk 952 = 13 := by decide +kernel
theorem chunk1190 : pieceChunk 1190 = 13 := by decide +kernel
theorem chunk1428 : pieceChunk 1428 = 17 := by decide +kernel
theorem chunk1666 : pieceChunk 1666 = 15 := by decide +kernel
theorem chunk1904 : pieceChunk 1904 = 13 := by decide +kernel
theorem chunk2142 : pieceChunk 2142 = 12 := by decide +kernel
theorem rem_zero : remCount 2380 = 0 := by decide +kernel
theorem pieces_count : firstPieces.length = 136 := by
  change remCount 0 = 136
  rw [step 0,chunk0,show 238+0 = 238 by rfl]
  rw [step 238,chunk238,show 238+238 = 476 by rfl]
  rw [step 476,chunk476,show 238+476 = 714 by rfl]
  rw [step 714,chunk714,show 238+714 = 952 by rfl]
  rw [step 952,chunk952,show 238+952 = 1190 by rfl]
  rw [step 1190,chunk1190,show 238+1190 = 1428 by rfl]
  rw [step 1428,chunk1428,show 238+1428 = 1666 by rfl]
  rw [step 1666,chunk1666,show 238+1666 = 1904 by rfl]
  rw [step 1904,chunk1904,show 238+1904 = 2142 by rfl]
  rw [step 2142,chunk2142,show 238+2142 = 2380 by rfl]
  rw [rem_zero]
#print axioms pieces_count
end FP.Uniform.Incidence
