import TableRepLookup
import TableRepHeight13
import TableWindowRead

/-! Four short windows suffice for all representative addresses. Their
equality with slices of the full table is proved in TableRepSlice13. -/
namespace FP.Table.RepHeight.Access13
open FP.Table.Count FP.Table.Count.P13
set_option maxRecDepth 24000
set_option maxHeartbeats 50000000

def firstPart : List ℕ := denseWindow 0 2097152
def secondPart : List ℕ := denseWindow 0 8388608
def thirdPart : List ℕ := denseWindow 22020096 1048576
def fourthPart : List ℕ := denseWindow 89456640 65536

def acceptAt (x y : ℕ) : Bool :=
  if x < 2097152 then
    values x (firstPart.map (splitWord 8192 8)) == y else
  if x < 8388608 then
    values x (secondPart.map (splitWord 32768 8)) == y else
  if 22020096 ≤ x ∧ x < 23068672 then
    values (x - 22020096) (thirdPart.map (splitWord 8192 7)) == y else
  if 89456640 ≤ x ∧ x < 89522176 then
    values (x - 89456640) (fourthPart.map (splitWord 8192 3)) == y else
  false

def accept (i : ℕ) := acceptAt (code d.plane i d.n) (readBits i repr13)

end FP.Table.RepHeight.Access13
